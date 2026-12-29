/- Bit-manipulation laws and lowering proofs (`docs/plans/bit-manipulation.md`, `spec/stdlib.md` §4.9.m).

   Every theorem is proved directly over Lean 4's `BitVec w` with no external libraries, no `sorry`,
   and no new axioms. The theorems justify:
   1. Safe-count LLVM lowering of total `u64`-distance shifts (`shl`, `lshr`, `ashr`) without shift poison,
      including exact narrowing of the guarded shift amount to width `w ∈ {8, 16, 32, 64}`.
   2. Compiler range facts for built-in unsigned integers (`x.and(y) ≤ x`, `x.and(y) ≤ y`,
      `x.and(255) ≤ 255`, `x.shiftRightLogical(d) ≤ x`, constant-shift bounds, and count bounds `≤ w`).
   3. Lowest-set-bit extraction (`bit = x &&& (-x)`), clearing (`x ^^^ bit = x &&& (x - 1)`),
      disjoint partition (`bit &&& clear = 0`, `bit ||| clear = x`), one-hot population (`popcount bit = 1`),
      strict population descent (`popcount clear + 1 = popcount x`), strictly increasing bit positions,
      and exact termination of `foldSetBits` within `w` steps with OR reconstruction and callback count `popcount x`.
   4. `bitIndex` agreement with safe logical right shift (`false` at or above `w`) and zero-defined count bounds.
   5. Rotation properties: modulo-`w` reduction, exact `u64`-to-`iW` truncation for LLVM funnel shifts
      (`w ∈ {8, 16, 32, 64}`), shift-and-OR constant-evaluation equivalence, round-trip inverses, and
      population-count preservation. -/

namespace Fixed.BitOps

private theorem bitvec_ext_lsb {w : Nat} {a b : BitVec w}
    (h : ∀ i, i < w → a.getLsbD i = b.getLsbD i) : a = b := by
  ext i hi
  simpa [BitVec.getLsbD_eq_getElem hi] using h i hi

/-! ## 1. Total shifts and safe-count LLVM lowering -/

/-- Mathematical total left shift on width `w` with an unsigned 64-bit distance. -/
def totalShl {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  if d.toNat < w then x <<< d.toNat else 0#w

/-- Mathematical total logical right shift on width `w` with an unsigned 64-bit distance. -/
def totalLShr {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  if d.toNat < w then x >>> d.toNat else 0#w

/-- Mathematical total arithmetic right shift on width `w` with an unsigned 64-bit distance. -/
def totalAShr {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  if d.toNat < w then x.sshiftRight d.toNat
  else if x.msb then BitVec.allOnes w else 0#w

/-- Guarded shift amount used by LLVM lowering for `shl` and `lshr`. -/
def safeZeroDist (w : Nat) (d : BitVec 64) : Nat :=
  if d.toNat < w then d.toNat else 0

/-- Clamped shift amount used by LLVM lowering for `ashr`. -/
def safeClampDist (w : Nat) (d : BitVec 64) : Nat :=
  if d.toNat < w then d.toNat else w - 1

/-- Lowered `shl`: select safe distance 0 when out of range, shift, then select 0. -/
def safeShl {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  if d.toNat < w then x <<< safeZeroDist w d else 0#w

/-- Lowered `lshr`: select safe distance 0 when out of range, shift, then select 0. -/
def safeLShr {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  if d.toNat < w then x >>> safeZeroDist w d else 0#w

/-- Lowered `ashr`: clamp unsigned distance to `w - 1`, then emit one `ashr`. -/
def safeAShr {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  x.sshiftRight (safeClampDist w d)

theorem safeZeroDist_lt {w : Nat} (hw : 0 < w) (d : BitVec 64) : safeZeroDist w d < w := by
  unfold safeZeroDist
  split
  · assumption
  · exact hw

theorem safeClampDist_lt {w : Nat} (hw : 0 < w) (d : BitVec 64) : safeClampDist w d < w := by
  unfold safeClampDist
  split
  · assumption
  · omega

/-- Every natural `w` is strictly below `2^w`. -/
theorem nat_lt_two_pow (w : Nat) : w < 2 ^ w := by
  induction w with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

/-- Narrowing a guarded distance `< w` from `i64` to `iW` preserves its exact value. -/
theorem safeDist_trunc_exact {w : Nat} (s : Nat) (hs : s < w) (h64 : w ≤ 64) :
    (BitVec.setWidth w (BitVec.ofNat 64 s)).toNat = s := by
  have hlt2w : s < 2 ^ w := Nat.lt_trans hs (nat_lt_two_pow w)
  have hlt264 : s < 2 ^ 64 := Nat.lt_of_lt_of_le hs (Nat.le_trans h64 (by decide))
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt264, Nat.mod_eq_of_lt hlt2w]

theorem safeShl_eq_total {w : Nat} (x : BitVec w) (d : BitVec 64) :
    safeShl x d = totalShl x d := by
  unfold safeShl totalShl safeZeroDist
  by_cases h : d.toNat < w <;> simp [h]

theorem safeLShr_eq_total {w : Nat} (x : BitVec w) (d : BitVec 64) :
    safeLShr x d = totalLShr x d := by
  unfold safeLShr totalLShr safeZeroDist
  by_cases h : d.toNat < w <;> simp [h]

theorem sshiftRight_pred_width {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.sshiftRight (w - 1) = if x.msb then BitVec.allOnes w else 0#w := by
  apply bitvec_ext_lsb
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hmsbEq : x.getLsbD (w - 1) = x.msb := (BitVec.msb_eq_getLsbD_last (x := x)).symm
  cases hmsb : x.msb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
    by_cases hlt : w - 1 + i < w
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [Nat.add_zero]
      simp [hmsbEq, hmsb]
    · simp [hlt]
  | true =>
    simp only [↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]
    by_cases hlt : w - 1 + i < w
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [Nat.add_zero]
      simp [hmsbEq, hmsb, Nat.ne_of_gt hw]
    · simp [hlt, hi]

theorem safeAShr_eq_total {w : Nat} (hw : 0 < w) (x : BitVec w) (d : BitVec 64) :
    safeAShr x d = totalAShr x d := by
  unfold safeAShr totalAShr safeClampDist
  split
  · rfl
  · exact sshiftRight_pred_width hw x

/-! ## 2. Mask bounds and unsigned range facts -/

theorem and_le_left {w : Nat} (x y : BitVec w) : (x &&& y).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

theorem and_le_right {w : Nat} (x y : BitVec w) : (x &&& y).toNat ≤ y.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

/-- Range fact used by `RangeGoal.scala`: masking an unsigned word by a literal `m < 2^w` stays in `0..m`. -/
theorem and_mask_bound {w : Nat} (x : BitVec w) (m : Nat) (hm : m < 2 ^ w) :
    (x &&& BitVec.ofNat w m).toNat ≤ m := by
  have h := and_le_right x (BitVec.ofNat w m)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at h
  exact h

/-- Corollary highlighted in the plan: `x.and(255)` on any unsigned word of width `≥ 8` lies in `0..255`. -/
theorem and_255_bound {w : Nat} (hw : 8 ≤ w) (x : BitVec w) :
    (x &&& BitVec.ofNat w 255).toNat ≤ 255 := by
  have h255 : 255 < 2 ^ w := by
    have h8 : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  exact and_mask_bound x 255 h255

theorem totalLShr_le_self {w : Nat} (x : BitVec w) (d : BitVec 64) :
    (totalLShr x d).toNat ≤ x.toNat := by
  unfold totalLShr
  split
  · rw [BitVec.toNat_ushiftRight]
    exact Nat.shiftRight_le x.toNat d.toNat
  · simp

theorem totalLShr_const_bound {w : Nat} (x : BitVec w) (d : BitVec 64) :
    (totalLShr x d).toNat ≤ if d.toNat < w then (2 ^ w - 1) >>> d.toNat else 0 := by
  unfold totalLShr
  split
  · rw [BitVec.toNat_ushiftRight]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (Nat.le_sub_one_of_lt x.isLt)
  · simp

/-! ## 3. Bit inspection, population count, leading and trailing zeros -/

/-- Exact `bitIndex` specification: `false` at or above width `w`. -/
def bitIndexSpec {w : Nat} (x : BitVec w) (i : BitVec 64) : Bool :=
  if i.toNat < w then x.getLsbD i.toNat else false

/-- Compiler lowering of `bitIndex`: `(x.shiftRightLogical(i) &&& 1) != 0`. -/
def bitIndexLowered {w : Nat} (x : BitVec w) (i : BitVec 64) : Bool :=
  (totalLShr x i &&& BitVec.ofNat w 1) != 0#w

theorem bitIndexLowered_eq_spec {w : Nat} (hw : 0 < w) (x : BitVec w) (i : BitVec 64) :
    bitIndexLowered x i = bitIndexSpec x i := by
  unfold bitIndexLowered bitIndexSpec totalLShr
  by_cases hi : i.toNat < w
  · simp only [hi, ↓reduceIte]
    have h1 : (BitVec.ofNat w 1).toNat = 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    have hbit : ((x >>> i.toNat) &&& BitVec.ofNat w 1).toNat = if x.getLsbD i.toNat then 1 else 0 := by
      rw [BitVec.toNat_and, h1, BitVec.toNat_ushiftRight, Nat.and_one_is_mod]
      change (x.toNat >>> i.toNat) % 2 = if x.toNat.testBit i.toNat then 1 else 0
      rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
      cases h : (x.toNat >>> i.toNat) % 2 with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simp
    cases hlsb : x.getLsbD i.toNat with
    | false =>
      rw [hlsb] at hbit
      simp only [Bool.false_eq_true, ↓reduceIte] at hbit
      have hz : ((x >>> i.toNat) &&& BitVec.ofNat w 1) = 0#w :=
        BitVec.eq_of_toNat_eq (by simpa using hbit)
      simp [hz]
    | true =>
      rw [hlsb] at hbit
      simp only [↓reduceIte] at hbit
      have hne : ((x >>> i.toNat) &&& BitVec.ofNat w 1) ≠ 0#w := by
        intro heq
        have := congrArg BitVec.toNat heq
        simp [hbit] at this
      simp [bne_iff_ne, hne]
  · simp [hi]

/-- Count of set bits in positions `0..n-1`. -/
def popcountPrefix {w : Nat} (x : BitVec w) : Nat → Nat
  | 0 => 0
  | n + 1 => popcountPrefix x n + if x.getLsbD n then 1 else 0

/-- Population count of a `w`-bit word. -/
def popcount {w : Nat} (x : BitVec w) : Nat :=
  popcountPrefix x w

theorem popcountPrefix_le {w : Nat} (x : BitVec w) (n : Nat) : popcountPrefix x n ≤ n := by
  induction n with
  | zero => simp [popcountPrefix]
  | succ k ih =>
    simp only [popcountPrefix]
    split <;> omega

theorem popcount_le_width {w : Nat} (x : BitVec w) : popcount x ≤ w :=
  popcountPrefix_le x w

theorem popcountPrefix_zero {w : Nat} (n : Nat) : popcountPrefix 0#w n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [popcountPrefix, ih]

theorem popcount_zero {w : Nat} : popcount 0#w = 0 :=
  popcountPrefix_zero w

theorem popcountPrefix_allOnes {w : Nat} (n : Nat) (hn : n ≤ w) :
    popcountPrefix (BitVec.allOnes w) n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < w := by omega
    simp [popcountPrefix, hk, ih (by omega)]

theorem popcount_allOnes {w : Nat} : popcount (BitVec.allOnes w) = w :=
  popcountPrefix_allOnes w (Nat.le_refl w)

theorem popcountPrefix_not_add {w : Nat} (x : BitVec w) (n : Nat) (hn : n ≤ w) :
    popcountPrefix (~~~x) n + popcountPrefix x n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < w := by omega
    have hprev := ih (by omega)
    simp only [popcountPrefix, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
    cases x.getLsbD k <;> simp <;> omega

theorem popcount_not_add {w : Nat} (x : BitVec w) : popcount (~~~x) + popcount x = w :=
  popcountPrefix_not_add x w (Nat.le_refl w)

theorem popcountPrefix_disjoint_or {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) (n : Nat) :
    popcountPrefix (x ||| y) n = popcountPrefix x n + popcountPrefix y n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hbit : (x &&& y).getLsbD k = false := by rw [h]; simp
    rw [BitVec.getLsbD_and] at hbit
    simp only [popcountPrefix, BitVec.getLsbD_or, ih]
    cases hx : x.getLsbD k <;> cases hy : y.getLsbD k <;> simp_all <;> omega

theorem popcount_disjoint_or {w : Nat} (x y : BitVec w) (h : x &&& y = 0#w) :
    popcount (x ||| y) = popcount x + popcount y :=
  popcountPrefix_disjoint_or x y h w

theorem popcountPrefix_eq_zero_iff {w : Nat} (x : BitVec w) (n : Nat) :
    popcountPrefix x n = 0 ↔ ∀ i, i < n → x.getLsbD i = false := by
  induction n with
  | zero => simp [popcountPrefix]
  | succ k ih =>
    simp only [popcountPrefix]
    constructor
    · intro h i hi
      have h1 : popcountPrefix x k = 0 := by split at h <;> omega
      have h2 : x.getLsbD k = false := by
        cases hk : x.getLsbD k
        · rfl
        · simp [hk] at h
      by_cases hik : i < k
      · exact (ih.mp h1) i hik
      · have : i = k := by omega
        subst this
        exact h2
    · intro h
      have h1 : popcountPrefix x k = 0 := ih.mpr (fun i hi => h i (by omega))
      have h2 : x.getLsbD k = false := h k (by omega)
      simp [h1, h2]

theorem popcount_eq_zero_iff {w : Nat} (x : BitVec w) : popcount x = 0 ↔ x = 0#w := by
  rw [popcount, popcountPrefix_eq_zero_iff]
  constructor
  · intro h
    apply bitvec_ext_lsb
    intro i hi
    simpa using h i hi
  · intro h i _
    subst h
    simp

/-- Trailing zeros starting from bit index `k`, bounded by `w`. -/
def trailingZerosFrom {w : Nat} (x : BitVec w) (k : Nat) : Nat :=
  if hk : k < w then
    if x.getLsbD k then 0 else 1 + trailingZerosFrom x (k + 1)
  else 0
termination_by w - k

/-- Trailing zeros of `x`, returning `w` when `x = 0`. -/
def trailingZeros {w : Nat} (x : BitVec w) : Nat :=
  trailingZerosFrom x 0

/-- Leading zeros scanning downward from `k` bits remaining. -/
def leadingZerosPrefix {w : Nat} (x : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => if x.getLsbD k then 0 else 1 + leadingZerosPrefix x k

/-- Leading zeros of `x`, returning `w` when `x = 0`. -/
def leadingZeros {w : Nat} (x : BitVec w) : Nat :=
  leadingZerosPrefix x w

theorem trailingZerosFrom_le {w : Nat} (x : BitVec w) (k : Nat) :
    trailingZerosFrom x k ≤ w - k := by
  unfold trailingZerosFrom
  split
  · split
    · omega
    · have ih := trailingZerosFrom_le x (k + 1)
      omega
  · omega
termination_by w - k

theorem trailingZeros_le_width {w : Nat} (x : BitVec w) : trailingZeros x ≤ w := by
  simpa [trailingZeros] using trailingZerosFrom_le x 0

theorem trailingZerosFrom_zero {w : Nat} (k : Nat) :
    trailingZerosFrom 0#w k = w - k := by
  unfold trailingZerosFrom
  split
  · have ih := trailingZerosFrom_zero (w := w) (k + 1)
    simp only [BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte]
    omega
  · omega
termination_by w - k

theorem trailingZeros_zero {w : Nat} : trailingZeros 0#w = w := by
  simpa [trailingZeros] using trailingZerosFrom_zero (w := w) 0

theorem leadingZerosPrefix_le {w : Nat} (x : BitVec w) (k : Nat) :
    leadingZerosPrefix x k ≤ k := by
  induction k with
  | zero => simp [leadingZerosPrefix]
  | succ n ih =>
    simp only [leadingZerosPrefix]
    split <;> omega

theorem leadingZeros_le_width {w : Nat} (x : BitVec w) : leadingZeros x ≤ w :=
  leadingZerosPrefix_le x w

theorem leadingZerosPrefix_zero {w : Nat} (k : Nat) :
    leadingZerosPrefix 0#w k = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp [leadingZerosPrefix, ih]
    omega

theorem leadingZeros_zero {w : Nat} : leadingZeros 0#w = w :=
  leadingZerosPrefix_zero w

/-- Every bit below `k + trailingZerosFrom x k` (and `≥ k`) is false. -/
theorem trailingZerosFrom_false_below {w : Nat} (x : BitVec w) (k : Nat) :
    ∀ i, k ≤ i → i < k + trailingZerosFrom x k → x.getLsbD i = false := by
  unfold trailingZerosFrom
  split
  · split
    · intro i hik hilt
      omega
    · rename_i hk hfalse
      intro i hik hilt
      by_cases heq : i = k
      · subst heq
        exact Bool.eq_false_iff.mpr hfalse
      · exact trailingZerosFrom_false_below x (k + 1) i (by omega) (by omega)
  · intro i hik hilt
    omega
termination_by w - k

/-- If some bit at index `≥ k` is true, then `k + trailingZerosFrom x k < w` and that bit is true. -/
theorem trailingZerosFrom_true_at {w : Nat} (x : BitVec w) (k : Nat)
    (hex : ∃ j, k ≤ j ∧ j < w ∧ x.getLsbD j = true) :
    k + trailingZerosFrom x k < w ∧ x.getLsbD (k + trailingZerosFrom x k) = true := by
  unfold trailingZerosFrom
  split
  · rename_i hk
    split
    · rename_i ht
      exact ⟨by omega, ht⟩
    · rename_i hf
      have hex' : ∃ j, k + 1 ≤ j ∧ j < w ∧ x.getLsbD j = true := by
        obtain ⟨j, hkj, hjw, hjt⟩ := hex
        refine ⟨j, ?_, hjw, hjt⟩
        by_cases heq : j = k
        · subst heq; exact absurd hjt hf
        · omega
      have ⟨hlt, htr⟩ := trailingZerosFrom_true_at x (k + 1) hex'
      refine ⟨by omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htr
  · rename_i hnk
    obtain ⟨j, hkj, hjw, _⟩ := hex
    omega
termination_by w - k

private theorem exists_set_bit_prefix {w : Nat} (x : BitVec w) (n : Nat) (h : 0 < popcountPrefix x n) :
    ∃ j, j < n ∧ x.getLsbD j = true := by
  induction n with
  | zero => simp [popcountPrefix] at h
  | succ k ih =>
    simp only [popcountPrefix] at h
    cases hk : x.getLsbD k with
    | true => exact ⟨k, Nat.lt_succ_self k, hk⟩
    | false =>
      simp [hk] at h
      obtain ⟨j, hj, hjt⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hjt⟩

theorem trailingZeros_spec {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    trailingZeros x < w ∧ x.getLsbD (trailingZeros x) = true ∧
      ∀ i, i < trailingZeros x → x.getLsbD i = false := by
  have hpop : 0 < popcount x := by
    cases h : popcount x with
    | zero => exact absurd ((popcount_eq_zero_iff x).mp h) hx
    | succ m => exact Nat.succ_pos m
  obtain ⟨j, hjw, hjt⟩ := exists_set_bit_prefix x w hpop
  have ⟨hlt, htr⟩ := trailingZerosFrom_true_at x 0 ⟨j, Nat.zero_le j, hjw, hjt⟩
  have hbelow := trailingZerosFrom_false_below x 0
  refine ⟨by simpa [trailingZeros] using hlt, by simpa [trailingZeros] using htr, ?_⟩
  intro i hi
  exact hbelow i (Nat.zero_le i) (by simpa [trailingZeros] using hi)

theorem leadingZerosPrefix_lt_of_set {w : Nat} (x : BitVec w) (k j : Nat) (hj : j < k) (hset : x.getLsbD j = true) :
    leadingZerosPrefix x k < k - j := by
  induction k with
  | zero => omega
  | succ n ih =>
    simp only [leadingZerosPrefix]
    by_cases hjn : j = n
    · subst hjn
      simp [hset]
    · split
      · omega
      · have hprev := ih (by omega)
        omega

/-- For any nonzero word `x`, `leadingZeros x + trailingZeros x < w`. -/
theorem leading_add_trailing_lt {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    leadingZeros x + trailingZeros x < w := by
  have ⟨hlt, htr, _⟩ := trailingZeros_spec hx
  have hlead := leadingZerosPrefix_lt_of_set x w (trailingZeros x) hlt htr
  unfold leadingZeros
  omega

/-! ## 4. Lowest-set-bit extraction, partition, strict ordering and `foldSetBits` termination -/

/-- Lowest set bit mask: `x.and(x.wrappingNegate())`. -/
def lowestBit {w : Nat} (x : BitVec w) : BitVec w :=
  x &&& (-x)

/-- Clear lowest set bit: `x.xor(lowestBit x)`. -/
def clearLowest {w : Nat} (x : BitVec w) : BitVec w :=
  x ^^^ lowestBit x

/-- One-hot mask at position `k`. -/
def oneHot (w k : Nat) : BitVec w :=
  BitVec.ofNat w (2 ^ k)

theorem getLsbD_oneHot {w k i : Nat} (hk : k < w) :
    (oneHot w k).getLsbD i = decide (i = k) := by
  unfold oneHot
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow]
    by_cases heq : i = k
    · subst heq; simp
    · have hne : k ≠ i := fun h => heq h.symm
      simp [heq, hne]
  · have hne : i ≠ k := by omega
    simp [hi, hne]

theorem popcountPrefix_oneHot {w k n : Nat} (hk : k < w) :
    popcountPrefix (oneHot w k) n = if k < n then 1 else 0 := by
  induction n with
  | zero => simp [popcountPrefix]
  | succ m ih =>
    simp only [popcountPrefix, getLsbD_oneHot hk, ih]
    by_cases hkm : k < m
    · have hne : m ≠ k := by omega
      have hkm1 : k < m + 1 := by omega
      simp [hkm, hne, hkm1]
    · by_cases heq : m = k
      · subst heq
        simp
      · have hnot : ¬ k < m + 1 := by omega
        simp [hkm, heq, hnot]

theorem popcount_oneHot {w k : Nat} (hk : k < w) : popcount (oneHot w k) = 1 := by
  simp [popcount, popcountPrefix_oneHot hk, hk]

private theorem two_pow_even (n : Nat) (h : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => simp [Nat.pow_succ']

private theorem toNat_pos_of_ne_zero {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) : 0 < x.toNat := by
  cases h : x.toNat with
  | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hx
  | succ m => exact Nat.succ_pos m

/-- Key arithmetic lemma: for `x ≠ 0` with lowest set bit at `k = trailingZeros x`,
    `(-x)` has bit `k` set, every bit below `k` clear, and every bit above `k` complemented. -/
theorem getLsbD_neg_of_tz {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) (i : Nat) (hi : i < w) :
    (-x).getLsbD i =
      if i < trailingZeros x then false
      else if i = trailingZeros x then true
      else !x.getLsbD i := by
  have ⟨htz, hset, hbelow⟩ := trailingZeros_spec hx
  let k := trailingZeros x
  have hk_eq : k = trailingZeros x := rfl
  have htz' : k < w := htz
  have hset' : x.getLsbD k = true := hset
  have hbelow' : ∀ j, j < k → x.getLsbD j = false := hbelow
  have hxpos : 0 < x.toNat := toNat_pos_of_ne_zero hx
  have hdiv : 2 ^ k ∣ x.toNat := by
    rw [Nat.dvd_iff_mod_eq_zero]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases hjk : j < k
    · simp only [hjk, decide_true, Bool.true_and]
      simpa [BitVec.getLsbD] using hbelow' j hjk
    · simp [hjk]
  obtain ⟨m, hm⟩ := hdiv
  have hm_odd : m % 2 = 1 := by
    have hbit : x.toNat.testBit k = true := by simpa [BitVec.getLsbD] using hset'
    rw [hm, Nat.mul_comm, Nat.testBit_mul_two_pow] at hbit
    simpa [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod] using hbit
  have hneg : (-x).toNat = 2 ^ w - x.toNat := by
    rw [BitVec.toNat_neg]
    have hxlt : x.toNat < 2 ^ w := x.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have h2pow : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt htz')]
  have hneg_mul : (-x).toNat = 2 ^ k * (2 ^ (w - k) - m) := by
    rw [hneg, hm, h2pow, ← Nat.mul_sub]
  change (-x).getLsbD i = if i < k then false else if i = k then true else !x.getLsbD i
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    change (-x).toNat.testBit i = false
    rw [hneg_mul, Nat.mul_comm, Nat.testBit_mul_two_pow]
    have : ¬ (k ≤ i) := by omega
    simp [this]
  · by_cases hieq : i = k
    · subst hieq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      change (-x).toNat.testBit k = true
      rw [hneg_mul, Nat.mul_comm, Nat.testBit_mul_two_pow]
      simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and]
      have hge1 : 1 ≤ w - k := by omega
      have heven : 2 ^ (w - k) % 2 = 0 := by
        have := two_pow_even (w - k) hge1
        omega
      have hmlt : m < 2 ^ (w - k) := by
        have hxlt : 2 ^ k * m < 2 ^ k * 2 ^ (w - k) := by
          rw [← hm, ← h2pow]; exact x.isLt
        exact Nat.lt_of_mul_lt_mul_left hxlt
      have hsub_odd : (2 ^ (w - k) - m) % 2 = 1 := by omega
      simp [Nat.testBit, Nat.shiftRight_zero, hsub_odd]
    · have hki : k < i := by omega
      simp only [hik, hieq, ↓reduceIte]
      have hle : k ≤ i := Nat.le_of_lt hki
      have hsub : 1 ≤ i - k := by omega
      have hmlt : m < 2 ^ (w - k) := by
        have hxlt : 2 ^ k * m < 2 ^ k * 2 ^ (w - k) := by
          rw [← hm, ← h2pow]; exact x.isLt
        exact Nat.lt_of_mul_lt_mul_left hxlt
      have hxi : x.getLsbD i = m.testBit (i - k) := by
        change x.toNat.testBit i = m.testBit (i - k)
        rw [hm, Nat.mul_comm, Nat.testBit_mul_two_pow]
        simp [hle]
      have hnegi : (-x).getLsbD i = (2 ^ (w - k) - m).testBit (i - k) := by
        change (-x).toNat.testBit i = (2 ^ (w - k) - m).testBit (i - k)
        rw [hneg_mul, Nat.mul_comm, Nat.testBit_mul_two_pow]
        simp [hle]
      rw [hxi, hnegi]
      let j := i - k
      have hjw : j < w - k := by omega
      have hdiv_sum : (2 ^ (w - k) - m) / 2 ^ j + m / 2 ^ j = 2 ^ (w - k - j) - 1 := by
        have hrem_pos : 0 < m % 2 ^ j := by
          have h2j_even : 2 ∣ 2 ^ j := ⟨2 ^ (j - 1), two_pow_even j hsub⟩
          have hmmod : (m % 2 ^ j) % 2 = 1 := by
            rw [Nat.mod_mod_of_dvd m h2j_even]
            exact hm_odd
          omega
        have hrem_lt : m % 2 ^ j < 2 ^ j := Nat.mod_lt m (Nat.two_pow_pos j)
        have hpow_split : 2 ^ (w - k) = 2 ^ j * 2 ^ (w - k - j) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hjw)]
        have hdm : m = 2 ^ j * (m / 2 ^ j) + m % 2 ^ j := (Nat.div_add_mod m (2 ^ j)).symm
        have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
        have hqlt : m / 2 ^ j < 2 ^ (w - k - j) := by
          rw [Nat.div_lt_iff_lt_mul h2j_pos, Nat.mul_comm, ← hpow_split]
          exact hmlt
        have hmul_expand :
            2 ^ j * (2 ^ (w - k - j) - 1 - m / 2 ^ j) =
              2 ^ (w - k) - 2 ^ j - 2 ^ j * (m / 2 ^ j) := by
          rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, ← hpow_split]
        have hle_mul : 2 ^ j * (m / 2 ^ j) + 2 ^ j ≤ 2 ^ (w - k) := by
          have : m / 2 ^ j + 1 ≤ 2 ^ (w - k - j) := by omega
          calc
            2 ^ j * (m / 2 ^ j) + 2 ^ j = 2 ^ j * (m / 2 ^ j + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            _ ≤ 2 ^ j * 2 ^ (w - k - j) := Nat.mul_le_mul_left _ this
            _ = 2 ^ (w - k) := hpow_split.symm
        have hsub_eq : 2 ^ (w - k) - m =
            2 ^ j * (2 ^ (w - k - j) - 1 - m / 2 ^ j) + (2 ^ j - m % 2 ^ j) := by
          rw [hmul_expand]
          omega
        have hdiv_neg : (2 ^ (w - k) - m) / 2 ^ j = 2 ^ (w - k - j) - 1 - m / 2 ^ j := by
          rw [hsub_eq, Nat.mul_add_div h2j_pos]
          have hsmall : (2 ^ j - m % 2 ^ j) / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
          rw [hsmall, Nat.add_zero]
        rw [hdiv_neg]
        exact Nat.sub_add_cancel (Nat.le_sub_one_of_lt hqlt)
      have hodd_sum : (2 ^ (w - k - j) - 1) % 2 = 1 := by
        have hge : 1 ≤ w - k - j := by omega
        have := two_pow_even (w - k - j) hge
        have hpos : 0 < 2 ^ (w - k - j - 1) := Nat.two_pow_pos _
        omega
      change (2 ^ (w - k) - m).testBit j = !m.testBit j
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
      have hmod1 : ((2 ^ (w - k) - m) / 2 ^ j) % 2 + (m / 2 ^ j) % 2 = 1 := by omega
      cases h1 : ((2 ^ (w - k) - m) / 2 ^ j) % 2 with
      | zero =>
        have h2 : (m / 2 ^ j) % 2 = 1 := by omega
        simp [h2]
      | succ a =>
        have ha : a = 0 := by omega
        have h2 : (m / 2 ^ j) % 2 = 0 := by omega
        subst ha
        simp [h2]

/-- **Lowest-bit identity:** for `x ≠ 0`, `x &&& (-x)` is the one-hot mask at `trailingZeros x`. -/
theorem lowestBit_eq_oneHot {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    lowestBit x = oneHot w (trailingZeros x) := by
  have ⟨htz, hset, _⟩ := trailingZeros_spec hx
  apply bitvec_ext_lsb
  intro i hi
  rw [lowestBit, BitVec.getLsbD_and, getLsbD_neg_of_tz hx i hi, getLsbD_oneHot htz]
  by_cases hik : i < trailingZeros x
  · have hne : i ≠ trailingZeros x := by omega
    simp [hik, hne]
  · by_cases hieq : i = trailingZeros x
    · subst hieq
      simp [hset]
    · simp only [hik, hieq, ↓reduceIte, decide_false]
      cases x.getLsbD i <;> rfl

theorem lowestBit_ne_zero {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) : lowestBit x ≠ 0#w := by
  have ⟨htz, _, _⟩ := trailingZeros_spec hx
  rw [lowestBit_eq_oneHot hx]
  intro h
  have := congrArg (fun v => v.getLsbD (trailingZeros x)) h
  simp [getLsbD_oneHot htz] at this

theorem popcount_lowestBit {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) : popcount (lowestBit x) = 1 := by
  have ⟨htz, _, _⟩ := trailingZeros_spec hx
  rw [lowestBit_eq_oneHot hx]
  exact popcount_oneHot htz

/-- **Disjoint partition:** `lowestBit x` and `clearLowest x` share no set bits. -/
theorem lowestBit_disjoint_clear {w : Nat} (x : BitVec w) :
    lowestBit x &&& clearLowest x = 0#w := by
  apply bitvec_ext_lsb
  intro i _
  unfold clearLowest lowestBit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  cases x.getLsbD i <;> cases (-x).getLsbD i <;> rfl

/-- **Exact partition:** `lowestBit x ||| clearLowest x = x`. -/
theorem lowestBit_or_clear {w : Nat} (x : BitVec w) :
    lowestBit x ||| clearLowest x = x := by
  apply bitvec_ext_lsb
  intro i _
  unfold clearLowest lowestBit
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases (-x).getLsbD i <;> rfl

/-- Equivalence with the classic bit-hack `x &&& (x - 1)`. -/
theorem clearLowest_eq_and_sub {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    clearLowest x = x &&& (x - 1#w) := by
  have hxpos : 0 < x.toNat := toNat_pos_of_ne_zero hx
  have hxlt : x.toNat < 2 ^ w := x.isLt
  have hwpos : 0 < w := by
    cases w with
    | zero => omega
    | succ _ => exact Nat.succ_pos _
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hsub_eq_not_neg : x - 1#w = ~~~(-x) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_neg]
    have h1 : (1#w).toNat = 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt]
    rw [h1]
    have hneg : (2 ^ w - x.toNat) % 2 ^ w = 2 ^ w - x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hneg]
    have hlhs : (2 ^ w - 1 + x.toNat) % 2 ^ w = x.toNat - 1 := by
      have hsplit : 2 ^ w - 1 + x.toNat = (x.toNat - 1) + 2 ^ w := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hlhs]
    omega
  rw [hsub_eq_not_neg]
  apply bitvec_ext_lsb
  intro i hi
  unfold clearLowest lowestBit
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases (-x).getLsbD i <;> rfl

/-- **Strict population descent:** removing the lowest set bit decreases `popcount` by exactly 1. -/
theorem popcount_clearLowest {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) :
    popcount (clearLowest x) + 1 = popcount x := by
  have hpart := popcount_disjoint_or (lowestBit x) (clearLowest x) (lowestBit_disjoint_clear x)
  rw [lowestBit_or_clear, popcount_lowestBit hx] at hpart
  omega

/-- **Strictly increasing bit positions:** every remaining set bit lies strictly above `trailingZeros x`. -/
theorem clearLowest_false_le_tz {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) (i : Nat) (hi : i ≤ trailingZeros x) :
    (clearLowest x).getLsbD i = false := by
  have ⟨htz, hset, hbelow⟩ := trailingZeros_spec hx
  rw [clearLowest, BitVec.getLsbD_xor, lowestBit_eq_oneHot hx, getLsbD_oneHot htz]
  by_cases heq : i = trailingZeros x
  · subst heq; simp [hset]
  · have hlt : i < trailingZeros x := by omega
    simp [heq, hbelow i hlt]

theorem trailingZeros_clearLowest_gt {w : Nat} {x : BitVec w} (hx : x ≠ 0#w) (hc : clearLowest x ≠ 0#w) :
    trailingZeros x < trailingZeros (clearLowest x) := by
  have ⟨_, hset, _⟩ := trailingZeros_spec hc
  cases Nat.lt_or_ge (trailingZeros x) (trailingZeros (clearLowest x)) with
  | inl hlt => exact hlt
  | inr hge =>
    have hfalse := clearLowest_false_le_tz hx (trailingZeros (clearLowest x)) hge
    rw [hset] at hfalse
    cases hfalse

/-- Bounded lowest-to-highest fold matching the prelude's `List.$unfoldN(W, self, ...).fold(init, f)`. -/
def foldSetBitsBounded {w : Nat} {R : Type} (limit : Nat) (rem : BitVec w) (acc : R)
    (f : R → BitVec w → R) : R :=
  match limit with
  | 0 => acc
  | k + 1 =>
    if rem = 0#w then acc
    else
      let bit := lowestBit rem
      foldSetBitsBounded k (rem ^^^ bit) (f acc bit) f

/-- **Termination bound:** whenever `popcount rem ≤ limit`, `foldSetBitsBounded` exhausts all bits
    before hitting the bound; adding extra fuel changes nothing. -/
theorem foldSetBitsBounded_fuel_indep {w : Nat} {R : Type} (f : R → BitVec w → R)
    (limit : Nat) (rem : BitVec w) (acc : R) (h : popcount rem ≤ limit) :
    foldSetBitsBounded (limit + 1) rem acc f = foldSetBitsBounded limit rem acc f := by
  induction limit generalizing rem acc with
  | zero =>
    have hz : rem = 0#w := (popcount_eq_zero_iff rem).mp (by omega)
    simp [foldSetBitsBounded, hz]
  | succ k ih =>
    by_cases hz : rem = 0#w
    · simp [foldSetBitsBounded, hz]
    · simp only [foldSetBitsBounded, hz, ↓reduceIte]
      have hdesc : popcount (clearLowest rem) ≤ k := by
        have := popcount_clearLowest hz
        omega
      exact ih (clearLowest rem) (f acc (lowestBit rem)) hdesc

/-- **OR reconstruction:** folding `|||` from `0` over `foldSetBitsBounded w x` reconstructs `x`. -/
theorem foldSetBitsBounded_or {w : Nat} (limit : Nat) (rem acc : BitVec w) (h : popcount rem ≤ limit) :
    foldSetBitsBounded limit rem acc (· ||| ·) = acc ||| rem := by
  induction limit generalizing rem acc with
  | zero =>
    have hz : rem = 0#w := (popcount_eq_zero_iff rem).mp (by omega)
    simp [foldSetBitsBounded, hz]
  | succ k ih =>
    by_cases hz : rem = 0#w
    · simp [foldSetBitsBounded, hz]
    · simp only [foldSetBitsBounded, hz, ↓reduceIte]
      have hdesc : popcount (clearLowest rem) ≤ k := by
        have := popcount_clearLowest hz
        omega
      change foldSetBitsBounded k (clearLowest rem) (acc ||| lowestBit rem) (· ||| ·) = acc ||| rem
      rw [ih (clearLowest rem) (acc ||| lowestBit rem) hdesc, BitVec.or_assoc, lowestBit_or_clear]

theorem foldSetBits_reconstructs {w : Nat} (x : BitVec w) :
    foldSetBitsBounded w x 0#w (· ||| ·) = x := by
  rw [foldSetBitsBounded_or w x 0#w (popcount_le_width x), BitVec.zero_or]

/-- **Callback count:** a pure fold visits each set bit once, invoking `f` exactly `popcount x` times. -/
theorem foldSetBitsBounded_count {w : Nat} (limit : Nat) (rem : BitVec w) (acc : Nat)
    (h : popcount rem ≤ limit) :
    foldSetBitsBounded limit rem acc (fun n _ => n + 1) = acc + popcount rem := by
  induction limit generalizing rem acc with
  | zero =>
    have hz : rem = 0#w := (popcount_eq_zero_iff rem).mp (by omega)
    subst hz
    simp [foldSetBitsBounded, popcount_zero]
  | succ k ih =>
    by_cases hz : rem = 0#w
    · subst hz
      simp [foldSetBitsBounded, popcount_zero]
    · simp only [foldSetBitsBounded, hz, ↓reduceIte]
      have hdesc := popcount_clearLowest hz
      change foldSetBitsBounded k (clearLowest rem) (acc + 1) (fun n _ => n + 1) = acc + popcount rem
      rw [ih (clearLowest rem) (acc + 1) (by omega)]
      omega

theorem foldSetBits_visits_countOnes {w : Nat} (x : BitVec w) :
    foldSetBitsBounded w x 0 (fun n _ => n + 1) = popcount x := by
  rw [foldSetBitsBounded_count w x 0 (popcount_le_width x), Nat.zero_add]

/-! ## 5. Rotations: modulo `w`, LLVM funnel-shift truncation, shift-OR equivalence, inverses and popcount -/

/-- Total left rotation on width `w` with an unsigned 64-bit distance. -/
def rotl {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  x.rotateLeft d.toNat

/-- Total right rotation on width `w` with an unsigned 64-bit distance. -/
def rotr {w : Nat} (x : BitVec w) (d : BitVec 64) : BitVec w :=
  x.rotateRight d.toNat

theorem rotl_mod_width {w : Nat} (x : BitVec w) (d : BitVec 64) :
    rotl x d = x.rotateLeft (d.toNat % w) := by
  unfold rotl
  apply bitvec_ext_lsb
  intro i hi
  simp [hi]

theorem rotr_mod_width {w : Nat} (x : BitVec w) (d : BitVec 64) :
    rotr x d = x.rotateRight (d.toNat % w) := by
  unfold rotr
  apply bitvec_ext_lsb
  intro i hi
  simp [hi]

theorem rotl_zero {w : Nat} (x : BitVec w) : rotl x 0#64 = x := by
  unfold rotl
  apply bitvec_ext_lsb
  intro i hi
  simp [hi]

theorem rotr_zero {w : Nat} (x : BitVec w) : rotr x 0#64 = x := by
  unfold rotr
  apply bitvec_ext_lsb
  intro i hi
  simp [hi]

/-- Truncating a `u64` rotation distance to `iW` preserves `d % w` whenever `w ∣ 2^w`
    (in particular for all built-in widths `w ∈ {8, 16, 32, 64}`). -/
theorem rot_trunc_mod_exact {w : Nat} (hdvd : w ∣ 2 ^ w) (d : BitVec 64) :
    (BitVec.setWidth w d).toNat % w = d.toNat % w := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_mod_of_dvd d.toNat hdvd

theorem builtin_widths_dvd :
    (8 ∣ 2 ^ 8) ∧ (16 ∣ 2 ^ 16) ∧ (32 ∣ 2 ^ 32) ∧ (64 ∣ 2 ^ 64) := by
  decide

/-- Constant-evaluator shift-and-OR equivalence for left rotation when `0 < r < w`. -/
theorem rotateLeft_eq_shift_or {w : Nat} (x : BitVec w) (r : Nat) (hrw : r < w) :
    x.rotateLeft r = (x <<< r) ||| (x >>> (w - r)) := by
  apply bitvec_ext_lsb
  intro i hi
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have hrmod : r % w = r := Nat.mod_eq_of_lt hrw
  rw [hrmod]
  by_cases hir : i < r
  · simp [hi, hir]
  · have hmsb_false : x.getLsbD (w - r + i) = false := BitVec.getLsbD_of_ge x (w - r + i) (by omega)
    simp [hi, hir, hmsb_false]

/-- Constant-evaluator shift-and-OR equivalence for right rotation when `0 < r < w`. -/
theorem rotateRight_eq_shift_or {w : Nat} (x : BitVec w) (r : Nat) (hrw : r < w) :
    x.rotateRight r = (x >>> r) ||| (x <<< (w - r)) := by
  apply bitvec_ext_lsb
  intro i hi
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hrmod : r % w = r := Nat.mod_eq_of_lt hrw
  rw [hrmod]
  by_cases hlow : i < w - r
  · simp [hi, hlow]
  · have hhigh : x.getLsbD (r + i) = false := BitVec.getLsbD_of_ge x (r + i) (by omega)
    simp [hi, hlow, hhigh]

/-- **Round-trip inverse:** `rotr (rotl x d) d = x`. -/
theorem rotr_rotl {w : Nat} (x : BitVec w) (d : BitVec 64) :
    rotr (rotl x d) d = x := by
  unfold rotr rotl
  apply bitvec_ext_lsb
  intro i hi
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hr : d.toNat % w < w := Nat.mod_lt _ hw
  rw [BitVec.getLsbD_rotateRight]
  by_cases hlow : i < w - d.toNat % w
  · simp only [hlow, ↓reduceIte]
    rw [BitVec.getLsbD_rotateLeft]
    have hnot : ¬ (d.toNat % w + i < d.toNat % w) := by omega
    have hidx : d.toNat % w + i - d.toNat % w = i := by omega
    simp [hi, show d.toNat % w + i < w by omega, hnot, hidx]
  · simp only [hlow, ↓reduceIte]
    have hlt : i - (w - d.toNat % w) < d.toNat % w := by omega
    rw [BitVec.getLsbD_rotateLeft]
    have hidx : w - d.toNat % w + (i - (w - d.toNat % w)) = i := by omega
    simp [hi, hlt, hidx]

/-- **Round-trip inverse:** `rotl (rotr x d) d = x`. -/
theorem rotl_rotr {w : Nat} (x : BitVec w) (d : BitVec 64) :
    rotl (rotr x d) d = x := by
  unfold rotl rotr
  apply bitvec_ext_lsb
  intro i hi
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hr : d.toNat % w < w := Nat.mod_lt _ hw
  rw [BitVec.getLsbD_rotateLeft]
  by_cases hir : i < d.toNat % w
  · simp only [hir, ↓reduceIte]
    rw [BitVec.getLsbD_rotateRight]
    have hnot : ¬ (w - d.toNat % w + i < w - d.toNat % w) := by omega
    have hidx : w - d.toNat % w + i - (w - d.toNat % w) = i := by omega
    simp [hi, show w - d.toNat % w + i < w by omega, hnot, hidx]
  · simp only [hir, ↓reduceIte]
    have hlow : i - d.toNat % w < w - d.toNat % w := by omega
    rw [BitVec.getLsbD_rotateRight]
    have hidx : d.toNat % w + (i - d.toNat % w) = i := by omega
    simp [hi, hlow, hidx]

/-- Helper: `popcountPrefix` over a shifted window `[start, start + n)`. -/
private def popcountRange {w : Nat} (x : BitVec w) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => popcountRange x start n + if x.getLsbD (start + n) then 1 else 0

private theorem popcountRange_zero {w : Nat} (x : BitVec w) (n : Nat) :
    popcountRange x 0 n = popcountPrefix x n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [popcountRange, popcountPrefix, ih]

private theorem popcountRange_add {w : Nat} (x : BitVec w) (start a b : Nat) :
    popcountRange x start (a + b) = popcountRange x start a + popcountRange x (start + a) b := by
  induction b with
  | zero => simp [popcountRange]
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [popcountRange, ih]
    rw [Nat.add_assoc start a k]
    omega

private theorem popcount_rotateLeft_of_lt {w : Nat} (x : BitVec w) (r : Nat) (hr : r < w) :
    popcount (x.rotateLeft r) = popcount x := by
  have hrmod : r % w = r := Nat.mod_eq_of_lt hr
  have h1 : ∀ n, n ≤ r → popcountPrefix (x.rotateLeft r) n = popcountRange x (w - r) n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk : k < w := by omega
      have hkr : k < r := by omega
      simp [popcountPrefix, popcountRange, hk, hrmod, hkr,
        BitVec.getLsbD_eq_getElem (by omega : w - r + k < w), ih (by omega)]
  have h2 : ∀ n, n ≤ w - r → popcountRange (x.rotateLeft r) r n = popcountRange x 0 n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk : r + k < w := by omega
      have hnot : ¬ (r + k < r) := by omega
      have hsub : r + k - r = k := by omega
      simp [popcountRange, hk, hrmod, hnot, hsub,
        BitVec.getLsbD_eq_getElem (by omega : k < w), ih (by omega)]
  have hlhs : popcount (x.rotateLeft r) = popcountRange x (w - r) r + popcountRange x 0 (w - r) := by
    unfold popcount
    have hsplit := popcountRange_add (x.rotateLeft r) 0 r (w - r)
    rw [show r + (w - r) = w by omega, popcountRange_zero, popcountRange_zero,
      h1 r (Nat.le_refl r), Nat.zero_add, h2 (w - r) (Nat.le_refl _)] at hsplit
    exact hsplit
  have hrhs : popcount x = popcountRange x 0 (w - r) + popcountRange x (w - r) r := by
    unfold popcount
    have hsplit := popcountRange_add x 0 (w - r) r
    rw [show w - r + r = w by omega, popcountRange_zero, Nat.zero_add] at hsplit
    exact hsplit
  omega

/-- **Population preservation:** `rotl` preserves `countOnes`. -/
theorem popcount_rotl {w : Nat} (x : BitVec w) (d : BitVec 64) :
    popcount (rotl x d) = popcount x := by
  cases w with
  | zero => rfl
  | succ m =>
    rw [rotl_mod_width]
    exact popcount_rotateLeft_of_lt x (d.toNat % (m + 1)) (Nat.mod_lt _ (Nat.succ_pos m))

/-- **Population preservation:** `rotr` preserves `countOnes`. -/
theorem popcount_rotr {w : Nat} (x : BitVec w) (d : BitVec 64) :
    popcount (rotr x d) = popcount x := by
  have h := popcount_rotl (rotr x d) d
  rw [rotl_rotr] at h
  exact h.symm

end Fixed.BitOps
