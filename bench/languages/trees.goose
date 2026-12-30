// A leaf is null, so every version makes the same number of nodes. Each tree
// is a local pool of nodes linked by relative references, freed as a whole.
struct Branch { left: Branch&<u32>?, right: Branch&<u32>? }

recursive fn make(pool: Branch[>..]&, depth: i64) -> Branch& {
    if depth == 1 { return pool.push(Branch {}); }
    let l: Branch& = make(pool, depth - 1);
    let r: Branch& = make(pool, depth - 1);
    return pool.push(Branch { left: l, right: r });
}

recursive fn check(n: Branch&) -> i64 {
    let l = n.left;
    let r = n.right;
    var total = 1;
    if l { total += check(l); } else { total += 1; }
    if r { total += check(r); } else { total += 1; }
    return total;
}

recursive fn height(n: Branch&) -> i64 {
    let l = n.left;
    let r = n.right;
    var a = 0;
    var b = 0;
    if l { a = height(l); }
    if r { b = height(r); }
    return 1 + (if a > b { a } else { b });
}

fn measure(n: Branch&) -> i64 { return check(n) + height(n); }

fn once(depth: i64) -> i64 {
    var pool: Branch[>..] = [];
    let root: Branch& = make(pool, depth);
    return measure(root);
}

fn main() {
    print(once(18));
    var pool: Branch[>..] = [];
    let retained: Branch& = make(pool, 17);
    var n = 131072;
    var depth = 4;
    while depth <= 16 {
        var total = 0;
        for i in n { total += once(depth); }
        print(n);
        print(depth);
        print(total);
        depth += 2;
        n /= 4;
    }
    print(measure(retained));
}
