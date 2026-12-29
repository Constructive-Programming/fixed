import json;

fn main() {
    var doc:     json::Node[>..] = [];
    var decoded: u8[>..]         = [];
    let root, err = json::parse("{\"name\":\"Alice\",\"age\":30,\"active\":true,\"tags\":[\"admin\",\"user\"],\"address\":null}", doc, decoded);
    guard root else { abort(err); }
    var out: u8[>..] = [];
    json::format_node(out, root, 2);
    print(out);
    let tags = json::member(root, "tags");
    guard tags else { print("No tags found"); return; }
    var values: u8[>..] = [];
    json::format_node(values, tags, 2);
    print("Tags: ", values);
}
