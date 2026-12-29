// Run in a single JVM to separate checking time from JVM startup and native linking.
import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Random;

class WarningCost {
    private record Check(String variant, String mode, Path file) {}

    public static void main(String[] args) throws Exception {
        var csv = System.out;
        var errors = System.err;
        var rng = new Random(119);
        var dir = Files.createTempDirectory("warning-cost-");
        try (var quiet = new PrintStream(OutputStream.nullOutputStream())) {
            System.setOut(quiet);
            System.setErr(quiet);
            csv.println("input,check,mode,round,elapsed_ns");
            for (String file : args) {
                Path input = Path.of(file);
                String name = input.getParent().getFileName() + "/" + input.getFileName();
                String source = Files.readString(Path.of(file));
                var warm = dir.resolve("warm.fixed");
                Files.writeString(warm, source);
                for (int i = -4; i < 11; i++) {
                    var changed = dir.resolve("changed.fixed");
                    Files.writeString(changed, source + "\n// revision " + i + "\n");
                    var checks = new ArrayList<Check>();
                    for (String mode : List.of("off", "default")) {
                        checks.add(new Check("unchanged", mode, warm));
                        checks.add(new Check("changed", mode, changed));
                    }
                    Collections.shuffle(checks, rng);
                    for (Check check : checks) {
                        String[] command = {"--warn-parameter-specificity=" + check.mode, check.file.toString()};
                        long start = System.nanoTime();
                        int status = fixed.Main$.MODULE$.run(command);
                        long elapsed = System.nanoTime() - start;
                        if (status != 0) throw new IllegalStateException("Check failed: " + check);
                        if (i >= 0) csv.printf("%s,%s,%s,%d,%d%n", name, check.variant, check.mode, i, elapsed);
                    }
                }
            }
        } finally {
            System.setOut(csv);
            System.setErr(errors);
            try (var files = Files.list(dir)) {
                for (Path file : files.toList()) Files.delete(file);
            }
            Files.delete(dir);
        }
    }
}
