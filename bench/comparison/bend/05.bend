import Base

type State is Data:
  Locked{}
  Unlocked{}
  Opened{}
  Closed{}
  Listening{}
  Connected{}

type Door<-S: State> is Data:
  Door{name: String}

type PortState<-S: State> is Data:
  PortState{port: U32}

def unlock(d: Door<Locked{}>) -> Door<Unlocked{}>:
  match d:
    case Door{name}:
      Door{name}

def open_door(d: Door<Unlocked{}>) -> Door<Opened{}>:
  match d:
    case Door{name}:
      Door{name}

def close_door(d: Door<Opened{}>) -> Door<Unlocked{}>:
  match d:
    case Door{name}:
      Door{name}

def lock(d: Door<Unlocked{}>) -> Door<Locked{}>:
  match d:
    case Door{name}:
      Door{name}

def bind(s: PortState<Closed{}>) -> PortState<Listening{}>:
  match s:
    case PortState{p}:
      PortState{p}

def accept(s: PortState<Listening{}>) -> PortState<Connected{}>:
  match s:
    case PortState{p}:
      PortState{p}

def send(s: PortState<Connected{}>, msg: String) -> IO(Unit):
  match s:
    case PortState{p}:
      IO.print("Sending on port " ++ U32.show(p) ++ ": " ++ msg)

def disconnect(s: PortState<Connected{}>) -> PortState<Closed{}>:
  match s:
    case PortState{p}:
      PortState{p}

type Measure is Data:
  Meter{}
  Second{}
  Speed{}
  Accel{}
  Mass{}
  Force{}

type Qty<-U: Measure> is Data:
  Q{v: F32}

def add(-U: Measure, a: Qty<U>, b: Qty<U>) -> Qty<U>:
  match a b:
    case Q{x} Q{y}:
      Q{(x + y : F32)}

def speed(d: Qty<Meter{}>, t: Qty<Second{}>) -> Qty<Speed{}>:
  match d t:
    case Q{x} Q{y}:
      Q{(x / y : F32)}

def weight(m: Qty<Mass{}>, a: Qty<Accel{}>) -> Qty<Force{}>:
  match m a:
    case Q{x} Q{y}:
      Q{(x * y : F32)}

def distance(v: Qty<Speed{}>, a: Qty<Accel{}>, t: Qty<Second{}>) -> Qty<Meter{}>:
  match v a t:
    case Q{x} Q{y} Q{z}:
      +time = z
      Q{F32.add(F32.mul(x, time), F32.mul(F32.mul(0.5, y), F32.mul(time, time)))}

def show(-U: Measure, q: Qty<U>) -> String:
  match q:
    case Q{x}:
      F32.show(x)

def closed(s: PortState<Closed{}>) -> IO(Unit):
  match s:
    case PortState{p}:
      IO.print("Connection on port " ++ U32.show(p) ++ " closed")

def report(d: Door<Locked{}>, s: PortState<Closed{}>) -> IO(Unit):
  match d s:
    case Door{name} PortState{p}:
      +conn = accept(bind(PortState{p}))
      do IO<Unit>:
        IO.print("Door: " ++ name)
        send(conn, "Hello, client!")
        closed(disconnect(conn))
        IO.print("Speed: " ++ show(Speed{}, speed(Q{100.0}, Q{9.58})) ++ " m/s")
        IO.print("Total distance: " ++ show(Meter{}, add(Meter{}, Q{50.0}, Q{30.0})) ++ " m")
        IO.print("Weight: " ++ show(Force{}, weight(Q{70.0}, Q{9.81})) ++ " N")
        IO.print("Distance traveled: " ++ show(Meter{}, distance(Q{10.0}, Q{2.0}, Q{5.0})) ++ " m")

def main() -> IO(Unit):
  report(lock(close_door(open_door(unlock(Door{"front"})))), PortState{8080})
