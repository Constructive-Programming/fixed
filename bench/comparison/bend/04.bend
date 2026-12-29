import Base

type Json is Data:
  JNull{}
  JBoolean{b: Bool}
  JNumber{n: U32}
  JText{s: String}
  JArray{items: Json}
  JObject{fields: Json}
  JField{key: String, value: Json}
  JMore{head: Json, tail: Json}
  JEnd{}
def quote(s: String) -> String:
  "\"" ++ s ++ "\""

def wrapped(l: String, body: String, r: String, depth: Nat, empty: Bool) -> String:
  match empty:
    case True{}:
      l ++ r
    case False{}:
      l ++ "\n" ++ body ++ "\n" ++ String.repeat(" ", depth) ++ r

def block(l: String, +body: String, r: String, depth: Nat) -> String:
  wrapped(l, body, r, depth, String.is_empty(body))

def suffix_if(s: String, empty: Bool) -> String:
  match empty:
    case True{}:
      ""
    case False{}:
      ",\n" ++ s

def suffix(+s: String) -> String:
  suffix_if(s, String.is_empty(s))

def boolean(b: Bool) -> String:
  match b:
    case True{}:
      "true"
    case False{}:
      "false"

def pretty(j: Json, +d: Nat) -> String:
  match j:
    case JNull{}:
      "null"
    case JBoolean{b}:
      boolean(b)
    case JNumber{n}:
      U32.show(n)
    case JText{s}:
      quote(s)
    case JArray{xs}:
      block("[", pretty(xs, 1n+1n+d), "]", d)
    case JObject{xs}:
      block("{", pretty(xs, 1n+1n+d), "}", d)
    case JField{k, v}:
      quote(k) ++ ": " ++ pretty(v, d)
    case JMore{h, t}:
      rest = pretty(t, d)
      String.repeat(" ", d) ++ pretty(h, d) ++ suffix(rest)
    case JEnd{}:
      ""

def choose(hit: Bool, v: Json, rest: Maybe<&2, Json>) -> Maybe<&2, Json>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      rest

def find(j: Json, +key: String) -> Maybe<&2, Json>:
  match j:
    case JObject{xs}:
      find(xs, key)
    case JMore{JField{k, v}, t}:
      choose(String.eq(k, key), v, find(t, key))
    case _:
      None{}

def render(tags: Maybe<&2, Json>) -> String:
  match tags:
    case Some{v}:
      "Tags: " ++ pretty(v, 0n)
    case None{}:
      "No tags found"

def main() -> IO(Unit):
  tags : Json = JArray{JMore{JText{"admin"}, JMore{JText{"user"}, JEnd{}}}}
  +user : Json = JObject{
    JMore{JField{"name", JText{"Alice"}},
    JMore{JField{"age", JNumber{30}},
    JMore{JField{"active", JBoolean{True{}}},
    JMore{JField{"tags", tags},
    JMore{JField{"address", JNull{}}, JEnd{}}}}}}}
  do IO<Unit>:
    IO.print(pretty(user, 0n))
    IO.print(render(find(user, "tags")))
