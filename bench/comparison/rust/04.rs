use Json::*;
enum Json {
    Null,
    Bool(bool),
    Number(i64),
    Text(&'static str),
    Array(Vec<Json>),
    Object(Vec<(&'static str, Json)>),
}

impl Json {
    fn navigate(&self, path: &[&str]) -> Option<&Self> {
        path.iter().try_fold(self, |node, key| match node {
            Object(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        })
    }

    fn pretty(&self, depth: usize) -> String {
        let pad = " ".repeat(depth);
        let block = |left, items: Vec<String>, right| {
            if items.is_empty() {
                return format!("{left}{right}");
            }
            let body = items.join(&format!(",\n{pad}  "));
            format!("{left}\n{pad}  {body}\n{pad}{right}")
        };
        match self {
            Null => "null".into(),
            Bool(b) => b.to_string(),
            Number(n) => n.to_string(),
            Text(s) => format!("\"{s}\""),
            Array(xs) => block('[', xs.iter().map(|x| x.pretty(depth + 2)).collect(), ']'),
            Object(xs) => block(
                '{',
                xs.iter()
                    .map(|(k, v)| format!("\"{k}\": {}", v.pretty(depth + 2)))
                    .collect(),
                '}',
            ),
        }
    }
}

fn main() {
    let user = Object(vec![
        ("name", Text("Alice")),
        ("age", Number(30)),
        ("active", Bool(true)),
        ("tags", Array(vec![Text("admin"), Text("user")])),
        ("address", Null),
    ]);
    println!("{}", user.pretty(0));
    match user.navigate(&["tags"]) {
        Some(tags) => println!("Tags: {}", tags.pretty(0)),
        None => println!("No tags found"),
    }
}
