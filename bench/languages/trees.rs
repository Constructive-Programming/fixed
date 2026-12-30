// A leaf is None, so every version makes the same number of nodes.
struct Branch {
    left: Tree,
    right: Tree,
}
type Tree = Option<Box<Branch>>;

fn make(depth: u64) -> Tree {
    if depth == 0 {
        return None;
    }
    Some(Box::new(Branch { left: make(depth - 1), right: make(depth - 1) }))
}

fn check(tree: &Tree) -> u64 {
    match tree {
        None => 1,
        Some(b) => 1 + check(&b.left) + check(&b.right),
    }
}

fn height(tree: &Tree) -> u64 {
    match tree {
        None => 0,
        Some(b) => 1 + height(&b.left).max(height(&b.right)),
    }
}

fn measure(tree: &Tree) -> u64 {
    check(tree) + height(tree)
}

fn main() {
    println!("{}", measure(&make(18)));
    let retained = make(17);
    let mut n = 131072;
    for depth in (4..=16).step_by(2) {
        let total: u64 = (0..n).map(|_| measure(&make(depth))).sum();
        println!("{n}\n{depth}\n{total}");
        n /= 4;
    }
    println!("{}", measure(&retained));
}
