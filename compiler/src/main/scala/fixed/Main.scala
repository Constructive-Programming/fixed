package fixed

import fixed.cli.Commands

/** The entry point of the command line ([[Commands]]). */
object Main:
  def main(args: Array[String]): Unit = sys.exit(Commands.run(args))
