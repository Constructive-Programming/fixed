# Fixed: Memory Layouts, Structures, and Value Flow

This document is a set of Mermaid diagrams of how runtime values are represented, allocated, passed and reclaimed in **Fixed**.

The diagrams show the design specified in:
- [`spec/memory_management.md`](../../spec/memory_management.md) (lifetime classes, regions, data stacks, the Perceus heap, destinations, FBIP reuse)
- [`spec/quantities.md`](../../spec/quantities.md) (quantities, demands, exclusive ownership, borrowing)
- [`spec/compilation_model.md`](../../spec/compilation_model.md) (immediates, Rule CM3.5)
- [`spec/effects.md`](../../spec/effects.md) (handler evidence cells and yield-bubbling continuations)

Each diagram also says what the compiler builds today. The statements were checked against the compiler at `7a6e07b`. In the flowcharts, a solid box is built, and a dashed grey box is specified and not built; a box that is built in part says what is missing. Decisions cited as F1 to F6 are in [`docs/decisions/P6-resolution-round-2026-11-20.md`](../decisions/P6-resolution-round-2026-11-20.md), "Frame allocation: design points (2026-11-23)"; "round of 2026-11-24" refers to the last section of the same file. What each phase builds is tracked in [`docs/plans/implementation-plan.md`](../plans/implementation-plan.md), Phase 4.2.

---

## 1. The Two-Axis Placement & Management Matrix

In Fixed, **ownership** (which decides reference-counting traffic and reuse in place) is independent of the **lifetime class** (which decides where a value is stored; Rule MM3.2).

Ownership is governed by three interaction modes, in increasing order of commitment: **Lend $\to$ Give $\to$ Hold**. With the erased case they make the matrix "none, one, many": **none** is a value that does not exist at run time, **one** a value that is exclusively owned, **many** a value that is shared. "One" is exclusive ownership, not quantity 1: a binding used once may still hold a shared value (`spec/quantities.md` Rule Q4.1.d).

```mermaid
flowchart TD
    %% =========================================================================
    %% Legend: solid boxes are built (compiler at 7a6e07b); dashed grey boxes are
    %% specified and not built. A box that is built in part says what is missing.
    %% =========================================================================

    %% =========================================================================
    %% PART 1: FRONT-END ANALYSES (HOW & WHY DECISIONS ARE MADE)
    %% =========================================================================
    subgraph FrontEnd["Analyses (built)"]
        direction TB
        Source["Capability source code\ne.g. 'fn sum(numbers: is Folding of u64) -> u64 with Overflow'"]

        QTT["1. Quantities and demands (M10)\nQuantity 0 / 1 / ω on the typed tree: erasure, linearity\nDemand 0 / read / own / exclusive on Core (spec/quantities.md §4.1):\n• none: quantity 0, demand 0 — erased\n• read: LEND (caller lends, callee borrows)\n• one: GIVE (exclusively owned: demand exclusive)\n• many: HOLD (shared: demand own while others hold it)\nQuantity 1 alone does not make a value exclusive (Rule Q4.1.d)"]

        Escape["2. Escape and churn analysis (M10, backend/Memory.scala)\nRule MM5.2: unbounded escape, or a carried value whose step is not garbage-free\n• escape only into the result\n• cohesive group, searched within one function (OQ-MM4)\n• long-lived: unbounded escape or churn"]

        Source --> QTT
        Source --> Escape
    end

    %% =========================================================================
    %% PART 2: CLASS DECISION (RULE MM5.3 ORDER) AND PLACEMENT AS BUILT
    %% =========================================================================
    subgraph DecisionTree["Class decision (Rule MM5.3 order; M10 classes printed by --explain-memory)"]
        direction TB

        CheckImm{"Immediate?\nno reference, fits 64 bits\n(Rule MM3.3, CM3.5)"}
        ActImm["Immediate: not an allocation\nIn its 64-bit slot, no cell, no header, no count\nAt known arguments in every version; in a baseline version\nlaid out by the arguments' witnesses (Rule CM3.7)"]

        CheckNone{"Quantity 0 / demand 0?"}
        ActErased["Class: Erased\nType-level only\nNo runtime bytes (demand-0 parameters erased)"]

        CheckConst{"Compile-time constant?"}
        ActStatic["Class: Static\nBuilt for string literals, variants without fields and closures without captures:\na constant cell whose count word is the immortal sentinel -1, never counted or freed"]

        CheckLong{"Long-lived?\n(Rule MM5.2)"}
        CheckDest{"Escapes only into the function's\nresult, or into one hole of a caller?"}
        ActDest["Class: Dest(result), or Dest(p) where it is filled into a hole p of a caller's cell\nHidden destination parameter (Rule MM7.1, F1): the caller's scratch stack or the heap;\na cell in the result on some paths only,\nor built by reuse, is a Heap cell"]
        ActFrame["Class: Frame(f)\nBuilt: bumped on the function's data stack where every use is local\n(field read, match, field of another frame cell, argument not kept\nor to the callee a cell of the area it is given);\nreset at return, at a self tail call, or as soon as\nnothing that follows uses them (§5.1).\nCount word holds the sentinel, or no count word (bare)\nwhere only code compiled for it reaches it (cbbdebb)"]

        CheckCohesive{"Member of a cohesive group?\n(Rule MM5.4)"}
        ActRegion["Class: Region(r)\nClassified by M10; counted regions not built:\nthe cell is placed on the heap"]

        ActHeap["Class: Heap\nCell with a 16-byte header (count, tag, block size, reference map)\nfrom a free list per size; Perceus dup / drop and FBIP reuse"]

        CheckImm -- Yes --> ActImm
        CheckImm -- No --> CheckNone
        CheckNone -- Yes --> ActErased
        CheckNone -- No --> CheckConst
        CheckConst -- Yes --> ActStatic
        CheckConst -- No --> CheckLong
        CheckLong -- No --> CheckDest
        CheckDest -- Yes --> ActDest
        CheckDest -- No --> ActFrame
        CheckLong -- Yes --> CheckCohesive
        CheckCohesive -- Yes --> ActRegion
        CheckCohesive -- No --> ActHeap
    end

    QTT -.->|"none vs read / one / many"| CheckNone
    Escape -.->|"long-lived: escape and churn"| CheckLong
    Escape -.->|"escape into the result"| CheckDest
    Escape -.->|"cohesive groups"| CheckCohesive

    %% =========================================================================
    %% PART 3: THE 2-AXIS INTERACTION MATRIX (ORDERED: LEND -> GIVE -> HOLD)
    %% =========================================================================
    subgraph MatrixGrid["Ownership × lifetime class (Rule MM3.2); none = erased, above"]
        direction TB

        subgraph ColLend["read: LEND\nCaller lends | callee borrows"]
            direction TB
            L_Universal["Borrowed parameter (Rules MM7.2, PR8.2):\n• Caller keeps ownership, callee only reads\n• RC operations: 0 at the call, in every class\n• Built for direct calls where some caller keeps the argument;\na loop borrows what it passes back borrowed;\na field read from a borrowed value is borrowed too (0c2815a)\n• Closure code and table entries take ownership (Rules PR5.5, CM4.6),\nexcept the direct copies of a loop's known step (0ec464f)\n• Drop lists (Rule MM13.3): not built"]
        end

        subgraph ColGive["one: GIVE\nExclusively owned | callee takes"]
            direction TB
            G_Frame["Frame(f) / Dest on a stack:\n• No RC operations (built)\n• Freed by the reset of the scope (built)\n• Reuse in place without a test, for an argument\nthat the callee only rebuilds (F3, Rule PR6.3.b; built)"]
            G_Region["Region(r): not built\n• One region reference released when consumed\n• Reuse in place within the region"]
            G_Heap["Heap:\n• No dup\n• Reuse in place without a test (fx_reuse_excl)\nfrom the exclusive version or clone (built)\n• Freed at its last use"]
        end

        subgraph ColHold["many: HOLD\nShared | callee holds"]
            direction TB
            H_Frame["Frame(f) / Dest on a stack:\n• No RC operations: the count word is absent or the sentinel (built)\n• No reuse\n• Freed by the reset of the scope (built)"]
            H_Region["Region(r): not built\n• Region-level dup / drop\n• No reuse\n• Freed when the region count reaches 0"]
            H_Heap["Heap (built):\n• Perceus dup / drop per cell\n• Reuse after a run-time rc == 1 test (fx_reuse)\n• Freed when the count reaches 0, in bounded native stack (b746e8d)"]
        end
    end

    ActFrame -.-> L_Universal
    ActFrame -.-> G_Frame
    ActFrame -.-> H_Frame
    ActDest -.-> L_Universal
    ActDest -.-> G_Frame
    ActDest -.-> H_Frame
    ActRegion -.-> L_Universal
    ActRegion -.-> G_Region
    ActRegion -.-> H_Region
    ActHeap -.-> L_Universal
    ActHeap -.-> G_Heap
    ActHeap -.-> H_Heap

    classDef notBuilt fill:#f4f4f4,stroke:#999,stroke-dasharray:5 5,color:#555
    class G_Region,H_Region notBuilt
```

---

### Caller vs. Callee Ownership Naming

When a value crosses a call, the contract looks different from the two sides:

| Ownership mode | Demand | Caller (action $\to$ state) | Callee (action $\to$ state) | Consequence |
| :--- | :--- | :--- | :--- | :--- |
| **none** | `0` | — | — | The value is erased: no runtime bytes. Built for demand-0 parameters. |
| **1. Lend** | `read` | **Lend** $\implies$ value is **Lent**<br>*(the caller keeps ownership)* | **Borrow** $\implies$ value is **Borrowed**<br>*(the callee reads it, does not keep it)* | **0 RC operations** at the call, in every class. Built for direct calls where some caller keeps the argument alive (`spec/memory_management.md` §13.4). |
| **2. Give** (one) | `exclusive` | **Give** $\implies$ value is **Given**<br>*(the caller hands over its exclusive ownership)* | **Take** $\implies$ value is **Taken**<br>*(the callee owns it alone and may rebuild it in place)* | **No `dup`**; a heap cell is reused in place without a run-time test (built). A frame cell too, where the callee only rebuilds it and does not return it (F3, Rule PR6.3.b). |
| **3. Hold** (many) | `own`, shared | **Share** $\implies$ value is **Shared**<br>*(the caller, or others, still hold it)* | **Hold** $\implies$ value is **Held**<br>*(the callee keeps a counted reference)* | **Perceus RC traffic** (`dup` / `drop`) on heap cells; reuse after a run-time `rc == 1` test (built). A frame cell has no count. |

---

### How the Analyses Guide Placement

The programmer writes code against **capabilities** (`is Folding of u64`). The compiler chooses the data representation and the placement, from two analyses.

#### 1. Quantities and demands (`spec/quantities.md`)

Quantities (`0`, `1`, `ω`) count occurrences on the typed tree; they give erasure and linearity. Demands (`0 < read < own < exclusive`) are inferred on Core, the backend's IR, after lowering (`backend/Demands.scala`), and decide ownership:
- **Demand `0` (erased):** the value exists only at the type level. It has no runtime bytes.
- **Demand `read` (Lend $\to$ Borrow):** the callee reads the value and does not keep it, so no count changes at the call. The compiler passes a parameter borrowed where some caller keeps the argument alive after the call, or borrows it itself; where every call is the argument's last use, the parameter stays owned so that the callee frees as it reads. A closure's code and a capability table entry take ownership by their fixed conventions, except the direct copies of a loop's known step (`backend/Steps.scala`).
- **Demand `exclusive` (Give $\to$ Take):** the callee is the only owner. A heap cell is rebuilt in place with no `rc == 1` test, in the exclusive version of the function or an exclusive clone (`backend/Versions.scala`).
- **Demand `own` on a shared value (Share $\to$ Hold):** others may hold the value too. Heap cells get `dup` and `drop`, and reuse happens only after a run-time `rc == 1` test.

#### 2. Escape and extent analysis (`spec/memory_management.md` §5)

M10 (`backend/Memory.scala`) gives each allocation a class by Rule MM5.3, and `--explain-memory` prints it with the place the generated code actually uses:
- **Not long-lived, used only in its scope $\implies$ `Frame(f)`:** the cell is bumped on the function's data stack and freed by one reset when the activation ends, at return, at a self tail call, or as soon as nothing that follows uses the cells (§5.1). Code generation places it there only when every use is local: a field read, a `match`, a field of another cell on the same frame, or an argument of a direct call that does not keep it, or to which it is a cell of the area it is given (`backend/Frames.scala`). Such a cell keeps its descriptor (tag and reference map); its count word holds the immortal sentinel, or is left out where only code compiled for the cell's layout reaches it (`cbbdebb`). A fold step is its own function, so its temporaries are `Frame` of the step.
- **Escapes only into the result $\implies$ `Dest(result)`:** a hidden destination parameter, through any depth of direct calls (Rule MM7.1, "As built"): the caller gives its own scratch stack, its own destination, or null for the heap. A call through a closure, a table or a `handle` builds on the heap. A value that goes only into a hole of a caller's cell is `Dest(p)`, `p` the hole; it goes to the destination where the cell with the hole is there at every call, and is a heap cell otherwise.
- **Long-lived and a cohesive group $\implies$ `Region(r)`:** one count per region instead of one per cell (Rule MM5.4). M10 finds such groups within one function; counted regions are not built, so these cells are heap cells.
- **Long-lived otherwise $\implies$ `Heap`:** a value with unbounded escape, or a carried value whose step is not garbage-free (Rule MM5.2(b)). Putting such a carried value on a data stack would keep every dead version alive until the loop ends, the leak MLKit's regions showed in tail-recursive loops; on the heap Perceus frees each version as it dies.

A small value without references is an **immediate** (Rule MM3.3, `spec/compilation_model.md` Rule CM3.5): it travels in its 64-bit slot and has no cell at all, so it never reaches the class decision. Built for every data type whose fields do not take their layout from a type argument, and for instances at known arguments (`Maybe of u8`) in a program that reaches no baseline version; the owner kept that limit until the width witnesses and accessors exist (round of 2026-11-24, item 13).

---

## 2. Runtime Memory Topography: Stacks and Regions

The specified runtime (Rules MM6.1 to MM6.4) has four kinds of storage, all built from chunks that start small and double, with no large address-space reservation:
- **Scratch data stacks**: two, with bump allocation and one reset at scope exit. A function builds its result on one and keeps its own cells on the other, so a reset never waits for a result that lies on top (Rule MM6.2). Both are built, for the activation of a function: chunks of 4 KiB and up, each twice the last, not aligned to their size; a mark is the top pointer.
- **Growable stacks**: for a contiguous value under construction. Not built.
- **Counted regions**: one descriptor and one count per cohesive group. Not built.
- **Perceus heap**: a 16-byte header per cell (count, 16-bit tag, 16-bit block size, reference map), allocated from free lists per size; reuse in place. Built.

Static constants carry a count word holding the immortal sentinel. The runtime (`fixed_rt.c`) is compiled to bitcode and linked into the program before optimisation, so its fast paths inline; its counters are compiled in only by `fixed ship --stats` and test builds.

```mermaid
flowchart TB
    %% Legend: solid boxes are built (compiler and runtime at 7a6e07b); dashed grey boxes are
    %% specified and not built.
    subgraph ExecutionLane["One thread (lanes built; yield state and fx_kframe thread-local)"]
        direction TB

        subgraph Slots["0. Registers and 64-bit slots"]
            Imm["Immediates (Rule MM3.3, CM3.5)\nNo cell: tag in the low byte, fields packed\nin the slot itself (built)"]
        end

        subgraph ScratchStack["1. Scratch data stack (Rules MM6.1, MM6.2; built in part)"]
            OuterFrame["Frame(f) of the caller's activation\nCells with a descriptor (tag, reference map);\ncount word = sentinel -1, or none (bare cell, cbbdebb)\nNo RC operations"]
            ScopeMark["Mark = the top pointer, taken on entry\n(a reset walks back to the mark's chunk)"]
            InnerFrame["Frame(g) of the callee's activation\nA fold step is its own function, so its\ntemporaries are Frame of the step"]
            ScopeExit["Return, self tail call, or nothing that follows\nuses the cells: reset to the mark\nNo per-cell free; a frame cell points only to frame cells\nof its activation, to static cells, or to heap cells\nthat it borrows, so no drop list"]
            Chunks["Chunks: 4 KiB, each new one twice the last;\nnot aligned to their size (Rule MM6.1 asks for it)"]
            OuterFrame --- ScopeMark
            ScopeMark --- InnerFrame
            InnerFrame -.->|"reset"| ScopeExit
            ScopeExit -.-> ScopeMark
        end

        subgraph GrowableStack["2. Growable stacks (Rule MM6.3): not built"]
            GrowableVal["Contiguous value under construction\n(contiguous array or packed blob)"]
            NoteGrow["Separate from the scratch stack, so step scratch\ndoes not block growth; relocates by doubling"]
        end

        subgraph CountedRegion["3. Counted regions Region(r) (Rule MM6.4): not built"]
            RegHeader["Region descriptor\n[ count | outset edges {q1, q2} ]"]
            C1["Chunk 0 (4 KiB)"]
            C2["Chunk 1 (8 KiB)"]
            C3["Chunk 2 (16 KiB)"]
            RegHeader --> C1
            C1 --> C2
            C2 --> C3
            NoteCR["No count per cell; an interior pointer is masked\nto find the descriptor; freed whole at count 0.\nToday M10's Region values are heap cells"]
        end

        subgraph PerceusHeap["4. Perceus heap (Rule PR3.1; built)"]
            HeapCell1["Heap cell: header 16 bytes\n[ rc i64 | tag u16 | block words u16 | refs u32 ]\nthen one 8-byte slot per field"]
            FreeLists["Free list per block size, up to 16 words,\nfed by 256 KiB chunks, which lanes share once free; larger cells from malloc"]
            ReusePool["Reused in place (FBIP): without a test when\nexclusively owned, after rc == 1 otherwise"]
            FreeCell["free_cell: children whose count reaches 0 wait on\na work list, so any shape is freed in bounded native stack (b746e8d)"]
            HeapCell1 --- FreeLists
            HeapCell1 --- ReusePool
            HeapCell1 --- FreeCell
        end

        subgraph StaticData["5. Static data (built)"]
            StaticCell["Constant cells: strings, variants without fields,\nclosures without captures; count word = sentinel -1"]
        end
    end

    Runtime["fixed_rt.c compiled to bitcode and linked into the program before\noptimisation (07d2a7f): fx_dup, fx_drop's fast path, the reuses and\nallocation are inlined; counters only with ship --stats (32b1a32)"]
    Runtime -.-> PerceusHeap
    Runtime -.-> ScratchStack

    classDef notBuilt fill:#f4f4f4,stroke:#999,stroke-dasharray:5 5,color:#555
    class GrowableVal,NoteGrow,RegHeader,C1,C2,C3,NoteCR notBuilt
```

---

## 3. Destination-Passing Style (`Dest(result)`)

Specified (Rule MM7.1): the caller supplies a destination and passes it down as a hidden parameter; a constructor in tail position fills a hole in it (tail modulo constructor), so no intermediate cell is built and nothing is copied back. Built: the hidden parameter (F1), a pointer to the area to build in, null for the heap, for direct calls; the callee's own cells go on the other scratch stack (Rule MM6.2). Built in the destination, on the function's own frame or on the heap: holes, that is lists that the derived `map` and `unfold` build in order (F6), and a tree's node allocated before its children (round of 2026-11-24, item 15). A frame cell may have a hole where what fills it is static or in the same frame or an outer one (Rule MM7.1, "Frames").

```mermaid
sequenceDiagram
    autonumber
    participant Caller as Caller g
    participant Callee as Callee f (e.g. map / unfold)
    participant Dest as Destination (caller's Frame, Region or Heap)

    Note over Caller,Dest: Specified (Rule MM7.1), decided 2026-11-23 (F1)
    Caller->>Caller: Reserves the destination in its own region
    Caller->>Callee: Passes the destination as a hidden parameter
    Note over Callee,Dest: Tail modulo constructor: a cell allocated with its tail open (F6, round of 2026-11-24 item 15)
    Callee->>Dest: Writes the constructor's tag and fields in place
    opt Recursive step
        Callee->>Callee: Passes the open slot on as the next destination
    end
    Callee-->>Caller: Returns, and nothing is copied

    Note over Caller,Dest: Built today (backend/Frames.scala)
    Caller->>Callee: Passes the area to build in: its own frame, its own destination, or null
    Callee->>Dest: Builds the result there, its own cells on the other stack
    Callee-->>Caller: Returns a pointer to the result
    Note over Caller,Callee: A cell built by reuse is a heap cell. A list's derived map and unfold build in order in one loop, each cell filling the hole of the one before (spec/memory_management.md §7.1)
```

---

## 4. Functional But In-Place (FBIP) & Perceus Reuse

A cell that dies where a constructor of the same size is built is rebuilt in place, with no allocation and no free (`spec/memory_management.md` §11). Built for heap cells, and the first for frame cells too:
- **Exclusively owned (Give / Take):** reuse with no run-time test.
- **Shared (Share / Hold):** reuse after a run-time `rc == 1` test; when the cell is shared, its count is decremented and a fresh cell is allocated.

A frame cell has no count to test, so it is reused only where it is exclusively owned, and where the callee neither keeps nor returns it (F3, Rule PR6.3.b). An immediate has no cell to reuse.

```mermaid
flowchart TD
    %% Built.
    Op["A cell dies where a constructor of the same size is built:\nList.Cons(x, xs) rebuilt as List.Cons(f(x), ys)"]
    ClassCheck{"Where does the dying cell live?"}
    FrameCell["Frame cell: only given to code that reuses it\nwithout a test (Frames.inPlace, Rule PR6.3.b)"]
    ImmCheck["Immediate: no cell, nothing to reuse"]
    DemandCheck{"Exclusively owned?\n(demand inference and ownership versions,\nat compile time)"}

    Unconditional["Reuse without a test (fx_reuse_excl)\nin the exclusive version or clone"]
    RuntimeTest{"Run-time test:\nrc == 1? (fx_reuse)"}

    InPlace["Cell rebuilt in place (FBIP):\nits children are dropped, the block keeps its size;\nno allocation, no free"]
    FreshAlloc["Count decremented (Perceus drop);\na fresh cell from the free list of its size"]

    Op --> ClassCheck
    ClassCheck -- "Frame" --> FrameCell
    ClassCheck -- "immediate" --> ImmCheck
    ClassCheck -- "Heap" --> DemandCheck
    FrameCell --> Unconditional
    DemandCheck -- "Yes (demand exclusive)" --> Unconditional
    DemandCheck -- "No (shared)" --> RuntimeTest

    Unconditional --> InPlace
    RuntimeTest -- "Yes (rc == 1)" --> InPlace
    RuntimeTest -- "No (rc > 1)" --> FreshAlloc
```

---

## 5. Region-Containment Invariant & Evacuation

Rule MM4.1: a value of region A may point to a value of region B only if $\text{lifetime}(B) \supseteq \text{lifetime}(A)$. Where a value placed in a short-lived class turns out to leave it, the specified answer is **evacuation**, a copy into the longer-lived class (Rule MM5.5). Evacuation is not built; F4 decided that it will first be done only for flat cells. Today a cell is placed on a frame only where nothing can make it leave, and a frame cell points only to frame cells of its own activation or to static cells, so no frame needs a drop list. A frame cell that borrows a heap value is decided (F2) and not built.

```mermaid
flowchart TD
    %% An arrow A --> B: a value of A may point to a value of B (Rule MM4.1).
    %% Solid arrows: built; dotted arrows: specified, not built.
    subgraph Hierarchy["Lifetime hierarchy (durable -> transient), Rule MM4.1"]
        direction TB
        Static["Static data (unbounded lifetime)"]
        Heap["Perceus heap (unbounded lifetime)"]
        Region["Counted Region(r) (not built)"]
        FrameOuter["Frame of the caller's activation"]
        FrameInner["Frame of the callee's activation"]
    end

    Heap -->|"built: a heap cell points to heap and static cells"| Static
    Heap -.->|"counted edge into a region: not built"| Region
    Region -.->|"not built"| Heap
    Region -.->|"not built"| Static
    FrameOuter -.->|"not built"| Region
    FrameInner -->|"borrowed heap reference: built for a program\ncompiled whole (Rule MM4.2, case 1)"| Heap
    FrameOuter -->|"built"| Static
    FrameInner -.->|"to an outer frame: not built"| FrameOuter
    FrameInner -->|"built: frame cells of the same activation"| FrameInner

    subgraph Evacuation["Evacuation (Rule MM5.5): not built"]
        InnerVal["Value placed in a frame"]
        EscapeAttempt["A path lets it leave the scope"]
        CopiedVal["Copied to the longer-lived class on that path.\nDecided (F4): only a flat cell, until profile data (Phase 6).\nPotentially replaced by flat values"]
        InnerVal --> EscapeAttempt
        EscapeAttempt --> CopiedVal
    end

    AsBuilt["Built today: a cell is placed on a frame only where every use is local;\nany cell that could leave stays on the heap, so nothing is evacuated.\nclone (Rule MM5.5.a) keeps its receiver on the heap and shares it"]
    EscapeAttempt -.-> AsBuilt

    classDef notBuilt fill:#f4f4f4,stroke:#999,stroke-dasharray:5 5,color:#555
    class Region,InnerVal,EscapeAttempt,CopiedVal notBuilt
```

---

## 6. Algebraic Effects: Evidence Cells and Yield-Bubbling Continuations

Built (`spec/effects.md` §7, `spec/memory_management.md` §14, `backend/Handlers.scala`, `backend/Yields.scala`, `backend/DirectEvidence.scala`, `fixed_rt_continuation.h`): effects dispatch through persistent linked-list handler evidence cells (`fx_header`, 6 slots: `effect`, `op`, `clause`, `next`, `rest`, `seq`) held in the thread-local current-handlers register; a snapshot is one counted reference to the head (`fx_ev_snapshot`/`fx_ev_restore`, O(1)), and evidence brackets are statically gated and stripped when unused (`DirectEvidence`, `stripUnusedEvidence`). A handler whose clause may resume under other handlers is a border: the register starts anew inside it, and what is outside is looked up in a level cell that each `resume` sets (`backend/HandlerBorders.scala`). A verified direct tail resume (or linear clause) runs in place direct-style. A capturing or multi-shot clause yields through thread-local yield state (`fx_yield_start_op` for a 0/1-argument scalar operation, zero heap allocation, or `fx_yield_start` for a general payload); each crossed frame builds a continuation cell (`fx_header` with `refs` bitmask: slot 0 the inner continuation, other slots the live references of the yield point) in the Perceus heap, dispatched by a per-site monomorphic `fx.resume.<site>` (whole-program) or a link-tagged closure (`ClosureLink`, package mode). When the capturing handler is local (`HandlerKind.CapturingLocal`), whole-program, its subject's escaping yields are contained (`escaping(subject) ⊆ {S}`) and its live values are scalars only, the frames live in the thread-local LIFO `fx_kframe` bump area, marked on entry and reset at every return (including abort paths) and on lane abort (`lane_try`). Parallel lanes are built and each has its own yield state and `fx_kframe` area, so a lane may install and handle its own local capturing or multi-shot handlers (`tabulate`, `par`); only an unhandled resuming effect escaping a lane is `E113`.

```mermaid
flowchart LR
    subgraph Call["Function with 'with Console + State'"]
        HiddenArg["Hidden argument: evidence vector"]
    end

    subgraph EvVec["Current handlers (built): persistent 6-slot fx_header cells"]
        E0["slots 0-2: effect, op, clause"]
        E1["slots 3-5: next, rest, seq"]
        Snap["fx_ev_snapshot: dup head (O(1))"]
    end

    subgraph Dispatch["Dispatch (built)"]
        TailRes["Direct tail / linear resume:\nruns in place, no continuation cell"]
        Continuation["Capturing / multishot:\nfx_yield_start_op or fx_yield_start;\nyield-bubbling continuation frames\n(Perceus cells or local fx_kframe);\nfx.resume.<site> or ClosureLink"]
    end

    Call --> HiddenArg --> EvVec
    EvVec --> TailRes
    EvVec --> Continuation
    EvVec --> Snap

    subgraph Built["Also built (backend/Handlers.scala, backend/Aborts.scala)"]
        RtEff["Runtime effect (Console):\na direct call into the runtime"]
        Abortive["Abortive operation:\nfx_abort makes one cell of effect and payload;\nevery caller tests fx_aborting after the call\nand returns, so drops still run"]
        Catch["handle: the subject runs as its own function;\neach clause tests which effect aborted it"]
        Arith["Checked arithmetic (Overflow, DivideByZero):\nfx_panic_arith, status 101 with the position;\nfx_abort_arith where the program handles the effect"]
        Abortive --> Catch
        Arith --> Catch
    end
```

---

## 7. End-to-End Value Lifecycle in Fixed

The journey of one small program. With `upto(n)` a `List.unfold` that counts from 0 to `n - 1`, and `sum` a function that folds its parameter:

```
fn sum(numbers: is Folding of u64) -> u64 with Overflow =
    numbers.fold(0, (acc, x) -> acc + x)
```

`sum(upto(10))` compiles to one loop that allocates nothing but the string it prints. With `--no-fusion` and `--stats`, the same program allocates the list's cells (checked at `7a6e07b`: 12 heap allocations and 10 frame allocations, against 1 and 0 when fused).

```mermaid
flowchart TD
    %% Dashed grey boxes: specified, not built (compiler at 7a6e07b).
    S1["1. The program\nsum(upto(10)) where sum folds its parameter:\nnumbers.fold(0, (acc, x) -> acc + x)"]
    S2["2. Representation selection (M11): not built\nA stand-in gives one default per capability classification;\nimmediates are built: acc and x are u64 in slots, no cell"]
    S3["3. Fusion (Rule 7.4.b.1, backend/Fusion.scala)\nsum is inlined at the call with the fresh upto(10),\nthe unfold and the fold become one loop: no list is built.\nUnfused (--no-fusion): list cells, step called directly (Steps)"]
    S4["4. Quantities and demands (M10)\nThe step lambda is inlined into the loop;\nwhere a cell remains, demands decide borrow, own or exclusive"]
    S5["5. Lifetime classes (Rule MM5.3)\nStep temporaries: Frame of the step (its own function)\nCarried cell, exclusively owned: reused in place without a test\nResult: Dest(caller), by the hidden parameter"]
    S6["6. Execution\nFrame cells bumped on the data stack; heap cells from free lists.\nGrowable stacks: not built"]
    S7["7. End of the activation\nReset to the mark: O(1), no drop list"]
    S8["8. Result returned\nAn immediate in its slot; a cell built in the destination\nsits in the caller's frame; any other cell on the heap"]

    S1 --> S2 --> S3 --> S4 --> S5 --> S6 --> S7 --> S8

    classDef notBuilt fill:#f4f4f4,stroke:#999,stroke-dasharray:5 5,color:#555
    class S2 notBuilt
```
