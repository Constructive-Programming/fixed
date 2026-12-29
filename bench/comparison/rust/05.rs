use std::marker::PhantomData;

struct Locked;
struct Unlocked;
struct Open;
struct Closed;
struct Listening;
struct Connected;
struct Door<S>(&'static str, PhantomData<S>);
struct Socket<S>(u16, PhantomData<S>);

impl Door<Locked> {
    fn unlock(self) -> Door<Unlocked> {
        Door(self.0, PhantomData)
    }
}
impl Door<Unlocked> {
    fn open(self) -> Door<Open> {
        Door(self.0, PhantomData)
    }
    fn lock(self) -> Door<Locked> {
        Door(self.0, PhantomData)
    }
}
impl Door<Open> {
    fn close(self) -> Door<Unlocked> {
        Door(self.0, PhantomData)
    }
}
impl Socket<Closed> {
    fn bind(self) -> Socket<Listening> {
        Socket(self.0, PhantomData)
    }
}
impl Socket<Listening> {
    fn accept(self) -> Socket<Connected> {
        Socket(self.0, PhantomData)
    }
}
impl Socket<Connected> {
    fn send(&self, message: &str) {
        println!("Sending on port {}: {message}", self.0)
    }
    fn disconnect(self) -> Socket<Closed> {
        Socket(self.0, PhantomData)
    }
}

struct Meters(f64);
struct Seconds(f64);
struct Speed(f64);
struct Acceleration(f64);
struct Mass(f64);
struct Force(f64);

impl std::ops::Add for Meters {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self(self.0 + other.0)
    }
}
fn speed(d: Meters, t: Seconds) -> Speed {
    Speed(d.0 / t.0)
}
fn weight(m: Mass, a: Acceleration) -> Force {
    Force(m.0 * a.0)
}
fn distance(v: Speed, a: Acceleration, t: Seconds) -> Meters {
    Meters(v.0 * t.0 + 0.5 * a.0 * t.0 * t.0)
}

fn main() {
    let door = Door("front", PhantomData).unlock().open().close().lock();
    println!("Door: {}", door.0);
    let conn = Socket(8080, PhantomData).bind().accept();
    conn.send("Hello, client!");
    println!("Connection on port {} closed", conn.disconnect().0);
    println!("Speed: {:?} m/s", speed(Meters(100.0), Seconds(9.58)).0);
    println!("Total distance: {:?} m", (Meters(50.0) + Meters(30.0)).0);
    println!("Weight: {:?} N", weight(Mass(70.0), Acceleration(9.81)).0);
    println!(
        "Distance traveled: {:?} m",
        distance(Speed(10.0), Acceleration(2.0), Seconds(5.0)).0
    );
}
