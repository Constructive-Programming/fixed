import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.lang.management.ManagementFactory;

/** Runs one `fixed` command for each line of standard input, all in this JVM (gate.py). For each it prints
 *  `SHIPPED <exit status> <nanoseconds> <bytes allocated>`. */
public class Ship {
    public static void main(String[] args) throws Exception {
        var run = Class.forName("fixed.cli.Commands").getMethod("run", String[].class);
        var threads = (com.sun.management.ThreadMXBean) ManagementFactory.getThreadMXBean();
        var lines = new BufferedReader(new InputStreamReader(System.in));
        for (String line; (line = lines.readLine()) != null; ) {
            long bytes = threads.getTotalThreadAllocatedBytes(), start = System.nanoTime();
            int status = (int) run.invoke(null, (Object) line.split("\t"));
            long time = System.nanoTime() - start;
            System.out.println("SHIPPED " + status + " " + time + " " + (threads.getTotalThreadAllocatedBytes() - bytes));
        }
    }
}
