import Base

def compute(parsed: Maybe<&2, U32>) -> String:
  match parsed:
    case Some{n}:
      "Result: " ++ U32.show(((n * 2 : U32) / 3 : U32))
    case None{}:
      "Error: invalid integer"

def main() -> IO(Unit):
  IO.print(compute(U32.read("42")))
