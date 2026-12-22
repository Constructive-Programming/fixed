import java.util.ArrayList;
import org.junit.runner.Description;
import org.junit.runner.JUnitCore;
import org.junit.runner.notification.Failure;
import org.junit.runner.notification.RunListener;

/** Runs the suites named and prints the seconds of each test, slowest first; exit 1 if one failed. */
public class SuiteTimes {
  record Timed(double seconds, String test) {}

  public static void main(String[] suites) throws Exception {
    var times = new ArrayList<Timed>();
    var core = new JUnitCore();
    core.addListener(new RunListener() {
      long start;
      @Override public void testStarted(Description d) { start = System.nanoTime(); }
      @Override public void testFinished(Description d) {
        times.add(new Timed((System.nanoTime() - start) / 1e9, d.getDisplayName()));
      }
      @Override public void testFailure(Failure f) { System.out.println("FAILED " + f); }
    });
    var classes = new ArrayList<Class<?>>();
    for (var s : suites) classes.add(Class.forName(s));
    var result = core.run(classes.toArray(Class<?>[]::new));
    times.sort((a, b) -> Double.compare(b.seconds, a.seconds));
    times.forEach(t -> System.out.printf("%7.2f  %s%n", t.seconds, t.test));
    System.out.printf("%d tests, %d failed, %.1f s%n", result.getRunCount(), result.getFailureCount(),
        times.stream().mapToDouble(Timed::seconds).sum());
    System.exit(result.wasSuccessful() ? 0 : 1);
  }
}
