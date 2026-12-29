import json;

struct Locked { name: const u8[:] }
struct Unlocked { name: const u8[:] }
struct Open { name: const u8[:] }
fn unlock(d: Locked) -> Unlocked { Unlocked { name: d.name } }
fn open(d: Unlocked) -> Open { Open { name: d.name } }
fn close(d: Open) -> Unlocked { Unlocked { name: d.name } }
fn lock(d: Unlocked) -> Locked { Locked { name: d.name } }

struct Closed { port: u16 }
struct Listening { port: u16 }
struct Connected { port: u16 }
fn bind(s: Closed) -> Listening { Listening { port: s.port } }
fn accept(s: Listening) -> Connected { Connected { port: s.port } }
fn send(s: Connected, msg: u8[:]) { print("Sending on port ", s.port, ": ", msg); }
fn disconnect(s: Connected) -> Closed { Closed { port: s.port } }

struct Meters { v: f64 }
struct Seconds { v: f64 }
struct Speed { v: f64 }
struct Accel { v: f64 }
struct Mass { v: f64 }
struct Force { v: f64 }
fn speed(d: Meters, t: Seconds) -> Speed { Speed { v: d.v / t.v } }
fn add(a: Meters, b: Meters) -> Meters { Meters { v: a.v + b.v } }
fn weight(m: Mass, a: Accel) -> Force { Force { v: m.v * a.v } }
fn distance(v: Speed, a: Accel, t: Seconds) -> Meters {
    Meters { v: v.v * t.v + 0.5 * a.v * t.v * t.v }
}

fn show(label: u8[:], x: f64, unit: u8[:]) {
    var text: u8[>..] = [];
    json::format_number(text, x);
    print(label, ": ", text, " ", unit);
}

fn main() {
    let door = Locked { name: "front" }.unlock().open().close().lock();
    print("Door: ", door.name);
    let conn = Closed { port: 8080 }.bind().accept();
    conn.send("Hello, client!");
    print("Connection on port ", conn.disconnect().port, " closed");
    show("Speed", speed(Meters { v: 100.0 }, Seconds { v: 9.58 }).v, "m/s");
    show("Total distance", add(Meters { v: 50.0 }, Meters { v: 30.0 }).v, "m");
    show("Weight", weight(Mass { v: 70.0 }, Accel { v: 9.81 }).v, "N");
    show("Distance traveled", distance(Speed { v: 10.0 }, Accel { v: 2.0 }, Seconds { v: 5.0 }).v, "m");
}
