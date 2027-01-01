import java.io.OutputStream;
import java.io.PrintStream;
import java.util.Scanner;

/** Runs the compiler once for each line of its input, whose words are between tabs, and prints the milliseconds and the exit code. */
class Serve {
    public static void main(String[] none) {
        PrintStream out = System.out;
        System.setOut(new PrintStream(OutputStream.nullOutputStream()));
        System.setErr(System.out);
        Scanner in = new Scanner(System.in);
        while (in.hasNextLine()) {
            String[] words = in.nextLine().split("\t");
            System.gc();
            long start = System.nanoTime();
            int code = fixed.cli.Commands.run(words);
            out.println((System.nanoTime() - start) / 1e6 + " " + code);
            out.flush();
        }
    }
}
