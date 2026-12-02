/-!
# Zero-Dependency Lean 4 Formalization of Exponential Lower Bounds for DAG-Like `Res(⊕)`
# and Bounded-Top-Fan-In Bipolar Depth-3 Systems on Explicit Constant-Width `Mod_3`-Tseitin Expanders

* Author: Brian Daley (Egra)
* Toolchain: Lean 4.35.0 (`leanprover/lean4:v4.35.0`), ZERO external imports / ZERO Mathlib.
* Axioms: Standard Lean core axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`).

## Main Verified Results

For every `k : Nat`, let `N_k := rvwSize k = (2^40)^(k + 1)` and `dExp := 2^20 = 1,048,576`.
We construct an explicit infinite family of loop-free directed `Mod_3`-Tseitin expanders
`rvwMod3Graph k` via Reingold--Vadhan--Wigderson (2002) squaring and zig-zag composition
seeded with the explicit Cayley base expander `LD(32, 8)` over `𝔽_{32} = 𝔽_2[t]/(t^5 + t^2 + 1)`,
entirely in pure `Int`/`Nat` arithmetic (no real numbers, no complex numbers, no trigonometry,
no Spectral Theorem).

Its 1-hot Boolean CNF encoding `rvwMod3CNF k` (with `n_k = 2 * mE_k` variables, where
`262140 * N_k ≤ mE_k ≤ 524288 * N_k`) satisfies:
1. Semantically unsatisfiable (`rvwMod3CNF_unsat k`),
2. Constant clause width `≤ 2 * dExp = 2^21 = 2,097,152` (`rvwMod3CNF_const_width k`),
3. Linear clause count `≤ mE_k + N_k * 3^dExp` (`rvwMod3CNF_linear_size k`),
4. Semantic completeness / non-vacuity: `Nonempty (DagResXor (rvwMod3LinCNF k))`
   (`rvwMod3LinCNF_nonempty_refutation k`) and existence of a `Π_3^⊕(1)` semantic
   proof DAG (`rvwMod3CNF_nonempty_bipolar_refutation k`),
5. Unrestricted DAG-like `Res(⊕)` exponential lower bound
   (`unconditional_general_dag_res_xor_exponential_lower_bound_all_k`):
     `2 ^ (rvwSize k / 26215) ≤ pf.size`  (`= 2 ^ Ω(n_k)`, roughly `2 ^ (n_k / 2^35)`),
6. Bounded top-fan-in (`1 ≤ t ≤ 1000`) mixed bipolar depth-3 semantic lower bound
   (`Π_3^⊕(t) ∪ Σ_3^⊕(t)`, arbitrary bottom fan-in,
   `explicit_constant_width_linear_cnf_bipolar_depth3_base2_exponential_all_k`):
     `2 ^ (rvwSize k / 26215) ≤ pf.size * t`.

## Prior Art & Honest Scope

This artifact formalizes an explicit constant-width instance within the Sept--Nov 2026
common-multiplier / annihilating-polynomial proof-complexity paradigm:
* K. Braun (arXiv:2609.23015, Sept 2026): first unrestricted DAG-like `Res(⊕)` exponential
  lower bound (on `bitPHP`), introducing the common-multiplier method and its first Lean 4
  formalization.
* S. Pang (arXiv:2610.00837, Oct 2026): extension-variable-free common-multiplier rank
  framework showing linear PC degree implies `2^{Ω(n)}` size in `Res(PC_r/𝔽_p)` and `Res(⊕_p)`
  on constant-width CNFs (including Grigoriev 1998 / Buss--Grigoriev--Impagliazzo--Pitassi 2001
  `Mod_3`-Tseitin expanders).
* Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret (ECCC TR26-316,
  Nov 2026): exponential lower bounds for unbounded-fan-in semantic `ΣΠΣ-PC` (which subsumes
  constant-top-fan-in `Π_3^⊕(t) ∪ Σ_3^⊕(t)` up to a `2^t` factor) and depth-`d` `AC^0[2]`-Frege.
* J. Conneryd (arXiv:2610.40397, Oct 2026): PC degree lower bound `n/2 - O(n/√k)` and upper
  bound `n/2 - (n ln k)/(2k) + O(n/k)` on random `k`-CNFs, yielding `exp(Ω(√k log n))` lower
  bounds for depth-2 `AC^0[p]`-Frege (superpolynomial up to `k = O(log n)`).

Unbounded top-fan-in (`t = poly(n)`) Depth-3 `AC^0[2]`-Frege on CNFs and `P vs NP` remain open.
-/

namespace ResXorRVWMod3Tseitin

abbrev BitVecN (n : Nat) := Fin n → Bool

def beqBitVecN {n : Nat} (a b : BitVecN n) : Bool :=
  (List.finRange n).all (fun i => a i == b i)

theorem beqBitVecN_eq_true_iff {n : Nat} (a b : BitVecN n) :
    beqBitVecN a b = true ↔ a = b := by
  simp only [beqBitVecN, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h; funext i; exact h i (List.mem_finRange i)
  · intro h i _; rw [h]

instance {n : Nat} : BEq (BitVecN n) where
  beq := beqBitVecN

instance {n : Nat} : LawfulBEq (BitVecN n) where
  eq_of_beq := fun {a b} h => (beqBitVecN_eq_true_iff a b).mp h
  rfl := fun {a} => (beqBitVecN_eq_true_iff a a).mpr rfl

def zeroVec (n : Nat) : BitVecN n := fun _ => false

def xorVec {n : Nat} (a b : BitVecN n) : BitVecN n := fun i => xor (a i) (b i)

def setBit {n : Nat} (v : BitVecN n) (i : Fin n) (val : Bool) : BitVecN n :=
  fun j => if j == i then val else v j

def consBit {n : Nat} (b : Bool) (v : BitVecN n) : BitVecN (n + 1) :=
  fun i => Fin.cases b v i

def allBitVecs : (n : Nat) → List (BitVecN n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allBitVecs n).map (consBit false) ++ (allBitVecs n).map (consBit true)

def countBool {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countBool p xs

def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

def listSumInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSumInt f xs

def signInt (b : Bool) : Int := if b then -1 else 1

def dotF2 : ∀ {n : Nat}, BitVecN n → BitVecN n → Bool
  | 0, _, _ => false
  | _ + 1, a, b => xor (a 0 && b 0) (dotF2 (fun j => a j.succ) (fun j => b j.succ))

def maskWeight : ∀ {m : Nat}, BitVecN m → Nat
  | 0, _ => 0
  | _ + 1, K => (if K 0 then 1 else 0) + maskWeight (fun j => K j.succ)

theorem setBit_self {n : Nat} (v : BitVecN n) (i : Fin n) (val : Bool) :
    setBit v i val i = val := by simp [setBit]

theorem setBit_ne {n : Nat} (v : BitVecN n) (i j : Fin n) (val : Bool) (hne : j ≠ i) :
    setBit v i val j = v j := by
  simp only [setBit]
  have hb : (j == i) = false := by
    cases h : (j == i) with | false => rfl | true => exact absurd (eq_of_beq h) hne
  simp [hb]

theorem xorVec_comm {n : Nat} (a b : BitVecN n) : xorVec a b = xorVec b a := by
  funext i; simp only [xorVec]; cases a i <;> cases b i <;> rfl

theorem xorVec_assoc {n : Nat} (a b c : BitVecN n) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext i; simp only [xorVec]; cases a i <;> cases b i <;> cases c i <;> rfl

theorem xorVec_self {n : Nat} (a : BitVecN n) : xorVec a a = zeroVec n := by
  funext i; simp only [xorVec, zeroVec]; cases a i <;> rfl

theorem xorVec_zero_left {n : Nat} (a : BitVecN n) : xorVec (zeroVec n) a = a := by
  funext i; simp only [xorVec, zeroVec]; cases a i <;> rfl

theorem xorVec_zero_right {n : Nat} (a : BitVecN n) : xorVec a (zeroVec n) = a := by
  rw [xorVec_comm, xorVec_zero_left]

theorem signInt_xor (a b : Bool) : signInt (xor a b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

theorem allBitVecs_length : ∀ n : Nat, (allBitVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBitVecs, List.length_append, List.length_map, allBitVecs_length n, Nat.pow_succ]
    omega

theorem mem_allBitVecs : ∀ {n : Nat} (v : BitVecN n), v ∈ allBitVecs n
  | 0, v => by
    have hv : v = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    subst hv; exact List.Mem.head _
  | n + 1, v => by
    have hsplit : v = consBit (v 0) (fun j => v j.succ) := by
      funext i; refine Fin.cases ?_ ?_ i
      · simp [consBit]
      · intro j; simp [consBit]
    rw [hsplit]; simp only [allBitVecs, List.mem_append, List.mem_map]
    cases v 0 with
    | false => left; exact ⟨fun j => v j.succ, mem_allBitVecs _, rfl⟩
    | true => right; exact ⟨fun j => v j.succ, mem_allBitVecs _, rfl⟩

theorem countBool_append {α : Type} (p : α → Bool) (xs ys : List α) :
    countBool p (xs ++ ys) = countBool p xs + countBool p ys := by
  induction xs with
  | nil => simp [countBool]
  | cons _ _ ih => simp only [List.cons_append, countBool, ih]; omega

theorem countBool_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    countBool p (xs.map f) = countBool (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, countBool, ih]

theorem countBool_le_of_imp {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    countBool p xs ≤ countBool q xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [countBool]
    have htl := ih (fun y hy => h y (List.Mem.tail _ hy))
    have hhd : (if p x = true then 1 else 0) ≤ (if q x = true then 1 else 0) := by
      have hp := h x (List.Mem.head _)
      have hpt : ∀ a b : Bool, (a = true → b = true) →
          (if a = true then 1 else 0) ≤ (if b = true then 1 else 0) := by decide
      exact hpt (p x) (q x) hp
    omega

theorem countBool_eq_of_iff {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) :
    countBool p xs = countBool q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countBool, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem countBool_pos_of_mem {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (hx : x ∈ xs) (hp : p x = true) : 0 < countBool p xs := by
  induction xs with
  | nil => nomatch hx
  | cons hd tl ih =>
    simp only [countBool]
    cases hx with
    | head => simp [hp]; omega
    | tail _ hTail => have := ih hTail; omega

theorem countBool_eq_zero_iff {α : Type} (p : α → Bool) (xs : List α) :
    countBool p xs = 0 ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp [countBool]
  | cons hd tl ih =>
    constructor
    · intro h0 x hx
      simp only [countBool] at h0
      cases hphd : p hd with
      | true => simp [hphd] at h0
      | false =>
        simp only [hphd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h0
        cases hx with
        | head => exact hphd
        | tail _ hTail => exact ih.mp h0 x hTail
    · intro hall
      simp only [countBool, hall hd (List.Mem.head _), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih.mpr (fun x hx => hall x (List.Mem.tail _ hx))

theorem countBool_add_compl {α : Type} (p q : α → Bool) (xs : List α) :
    countBool (fun x => p x && q x) xs + countBool (fun x => p x && !(q x)) xs =
    countBool p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [countBool]
    have hpt : ∀ a b : Bool,
        (if (a && b) = true then 1 else 0) + (if (a && !b) = true then 1 else 0) =
        (if a = true then 1 else 0) := by decide
    have := hpt (p x) (q x); omega

theorem countBool_xor_shift :
    ∀ {n : Nat} (p : BitVecN n → Bool) (v : BitVecN n),
      countBool (fun x => p (xorVec x v)) (allBitVecs n) = countBool p (allBitVecs n)
  | 0, p, v => by
    simp only [allBitVecs, countBool]
    have heq : xorVec (fun i => Fin.elim0 i) v = (fun i => Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    rw [heq]
  | n + 1, p, v => by
    simp only [allBitVecs, countBool_append, countBool_map]
    let vt : BitVecN n := fun j => v j.succ
    have hcons : ∀ (b : Bool) (x : BitVecN n),
        xorVec (consBit b x) v = consBit (xor b (v 0)) (xorVec x vt) := by
      intro b x; funext i; refine Fin.cases ?_ ?_ i
      · simp [xorVec, consBit]
      · intro j; simp [xorVec, consBit, vt]
    have h0 : (fun x => p (xorVec (consBit false x) v)) =
              (fun x => p (consBit (xor false (v 0)) (xorVec x vt))) := by funext x; rw [hcons]
    have h1 : (fun x => p (xorVec (consBit true x) v)) =
              (fun x => p (consBit (xor true (v 0)) (xorVec x vt))) := by funext x; rw [hcons]
    rw [h0, h1,
        countBool_xor_shift (fun x => p (consBit (xor false (v 0)) x)) vt,
        countBool_xor_shift (fun x => p (consBit (xor true (v 0)) x)) vt]
    cases v 0 with
    | false => rfl
    | true => simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]; omega

theorem listSum_add {α : Type} (f g : α → Nat) (xs : List α) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [listSum, ih]; omega

theorem listSum_swap {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    listSum (fun x => listSum (fun y => f x y) ys) xs =
    listSum (fun y => listSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp only [listSum, Nat.zero_add]; exact ih
  | cons _ _ ih => simp only [listSum, ih]; rw [← listSum_add]

theorem listSum_ite_const {α : Type} (p : α → Bool) (c : Nat) (xs : List α) :
    listSum (fun x => if p x then c else 0) xs = countBool p xs * c := by
  induction xs with
  | nil => simp [listSum, countBool]
  | cons x xs ih =>
    simp only [listSum, countBool, ih]
    cases p x <;> simp [Nat.add_mul] <;> omega

theorem countBool_eq_listSum {α : Type} (p : α → Bool) (xs : List α) :
    countBool p xs = listSum (fun x => if p x then 1 else 0) xs := by
  rw [listSum_ite_const, Nat.mul_one]

theorem listSum_le_of_pointwise {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum f xs ≤ listSum g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem listSumInt_add {α : Type} (f g : α → Int) (xs : List α) :
    listSumInt (fun x => f x + g x) xs = listSumInt f xs + listSumInt g xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [listSumInt, ih]; omega

theorem listSumInt_swap {α β : Type} (f : α → β → Int) (xs : List α) (ys : List β) :
    listSumInt (fun x => listSumInt (fun y => f x y) ys) xs =
    listSumInt (fun y => listSumInt (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp only [listSumInt, Int.zero_add]; exact ih
  | cons _ _ ih => simp only [listSumInt, ih]; rw [← listSumInt_add]

theorem listSumInt_append {α : Type} (f : α → Int) (xs ys : List α) :
    listSumInt f (xs ++ ys) = listSumInt f xs + listSumInt f ys := by
  induction xs with
  | nil => simp [listSumInt]
  | cons _ _ ih => simp only [List.cons_append, listSumInt, ih]; omega

theorem listSumInt_map {α β : Type} (f : β → Int) (g : α → β) (xs : List α) :
    listSumInt f (xs.map g) = listSumInt (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listSumInt, ih]

theorem listSumInt_mul_left {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    listSumInt (fun x => c * f x) xs = c * listSumInt f xs := by
  induction xs with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [listSumInt, ih, Int.mul_add]

theorem listSumInt_eq_of_pointwise {α : Type} (f g : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    listSumInt f xs = listSumInt g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSumInt, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSumInt_xor_shift :
    ∀ {n : Nat} (f : BitVecN n → Int) (v : BitVecN n),
      listSumInt (fun x => f (xorVec x v)) (allBitVecs n) = listSumInt f (allBitVecs n)
  | 0, f, v => by
    simp only [allBitVecs, listSumInt]
    have heq : xorVec (fun i => Fin.elim0 i) v = (fun i => Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    rw [heq]
  | n + 1, f, v => by
    simp only [allBitVecs, listSumInt_append, listSumInt_map]
    let vt : BitVecN n := fun j => v j.succ
    have hcons : ∀ (b : Bool) (x : BitVecN n),
        xorVec (consBit b x) v = consBit (xor b (v 0)) (xorVec x vt) := by
      intro b x; funext i; refine Fin.cases ?_ ?_ i
      · simp [xorVec, consBit]
      · intro j; simp [xorVec, consBit, vt]
    have h0 : (fun x => f (xorVec (consBit false x) v)) =
              (fun x => f (consBit (xor false (v 0)) (xorVec x vt))) := by funext x; rw [hcons]
    have h1 : (fun x => f (xorVec (consBit true x) v)) =
              (fun x => f (consBit (xor true (v 0)) (xorVec x vt))) := by funext x; rw [hcons]
    rw [h0, h1,
        listSumInt_xor_shift (fun x => f (consBit (xor false (v 0)) x)) vt,
        listSumInt_xor_shift (fun x => f (consBit (xor true (v 0)) x)) vt]
    cases v 0 with
    | false => rfl
    | true => simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]; omega

theorem dotF2_xor_left :
    ∀ {n : Nat} (a b c : BitVecN n), dotF2 (xorVec a b) c = xor (dotF2 a c) (dotF2 b c)
  | 0, _, _, _ => rfl
  | _ + 1, a, b, c => by
    simp only [dotF2, xorVec]
    have ih := dotF2_xor_left (fun j => a j.succ) (fun j => b j.succ) (fun j => c j.succ)
    change xor ((xor (a 0) (b 0)) && c 0) (dotF2 (xorVec (fun j => a j.succ) (fun j => b j.succ)) (fun j => c j.succ)) = _
    rw [ih]
    cases a 0 <;> cases b 0 <;> cases c 0 <;>
      cases dotF2 (fun j => a j.succ) (fun j => c j.succ) <;>
      cases dotF2 (fun j => b j.succ) (fun j => c j.succ) <;> rfl

theorem dotF2_comm :
    ∀ {n : Nat} (a b : BitVecN n), dotF2 a b = dotF2 b a
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    simp only [dotF2, dotF2_comm (fun j => a j.succ) (fun j => b j.succ)]
    cases a 0 <;> cases b 0 <;> rfl

theorem dotF2_xor_right {n : Nat} (a b c : BitVecN n) :
    dotF2 a (xorVec b c) = xor (dotF2 a b) (dotF2 a c) := by
  rw [dotF2_comm, dotF2_xor_left, dotF2_comm b a, dotF2_comm c a]

theorem dotF2_zero_left :
    ∀ {n : Nat} (a b : BitVecN n), (∀ i, a i = false) → dotF2 a b = false
  | 0, _, _, _ => rfl
  | _ + 1, a, b, h => by
    simp only [dotF2, h 0, Bool.false_and, Bool.false_xor]
    exact dotF2_zero_left (fun j => a j.succ) (fun j => b j.succ) (fun j => h j.succ)

theorem dotF2_zero_right {n : Nat} (a b : BitVecN n) (h : ∀ i, b i = false) :
    dotF2 a b = false := by
  rw [dotF2_comm]; exact dotF2_zero_left b a h

theorem dotF2_eq_of_pointwise :
    ∀ {n : Nat} (a b c : BitVecN n), (∀ i, a i = true → b i = c i) → dotF2 a b = dotF2 a c
  | 0, _, _, _, _ => rfl
  | _ + 1, a, b, c, h => by
    simp only [dotF2]
    have ih := dotF2_eq_of_pointwise (fun j => a j.succ) (fun j => b j.succ) (fun j => c j.succ)
      (fun j hj => h j.succ hj)
    rw [ih]
    cases ha0 : a 0 with
    | false => simp
    | true => rw [h 0 ha0]

theorem dotF2_clearBit_left :
    ∀ {n : Nat} (a b : BitVecN n) (i : Fin n),
      a i = true → dotF2 a b = xor (b i) (dotF2 (setBit a i false) b)
  | 0, _, _, i, _ => Fin.elim0 i
  | _ + 1, a, b, i, hai => by
    refine Fin.cases (motive := fun i => a i = true → dotF2 a b = xor (b i) (dotF2 (setBit a i false) b))
      ?_ ?_ i hai
    · intro ha0
      simp only [dotF2, ha0, Bool.true_and, setBit_self, Bool.false_and, Bool.false_xor]
      have htl : (fun j : Fin _ => setBit a 0 false j.succ) = (fun j : Fin _ => a j.succ) := by
        funext j; exact setBit_ne a 0 j.succ false (Fin.succ_ne_zero j)
      rw [htl]
    · intro j haj
      simp only [dotF2]
      have h0 : setBit a j.succ false 0 = a 0 := setBit_ne a j.succ 0 false (Fin.succ_ne_zero j).symm
      have htl : (fun k => setBit a j.succ false k.succ) = setBit (fun k => a k.succ) j false := by
        funext k; by_cases hkj : k = j
        · subst hkj; simp [setBit]
        · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          rw [setBit_ne _ _ _ _ hne, setBit_ne _ _ _ _ hkj]
      rw [h0, htl, dotF2_clearBit_left (fun k => a k.succ) (fun k => b k.succ) j haj]
      cases a 0 && b 0 <;> cases b j.succ <;> cases dotF2 (setBit (fun k => a k.succ) j false) (fun k => b k.succ) <;> rfl

theorem pow_pos_of_pos {a k : Nat} (ha : 0 < a) : 0 < a ^ k := Nat.pow_pos ha

theorem pow_le_pow_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

theorem maskWeight_zero : ∀ {m : Nat}, maskWeight (zeroVec m) = 0
  | 0 => rfl
  | _ + 1 => by simp [maskWeight, zeroVec]; exact maskWeight_zero

structure F2Subspace (n : Nat) where
  mem : BitVecN n → Bool
  zero_mem : mem (zeroVec n) = true
  xor_mem : ∀ a b, mem a = true → mem b = true → mem (xorVec a b) = true

def F2Subspace.card {n : Nat} (V : F2Subspace n) : Nat :=
  countBool V.mem (allBitVecs n)

def F2Subspace.adjoin {n : Nat} (V : F2Subspace n) (vStar : BitVecN n) : F2Subspace n where
  mem := fun x => V.mem x || V.mem (xorVec x vStar)
  zero_mem := by simp [V.zero_mem]
  xor_mem := fun a b ha hb => by
    simp only [Bool.or_eq_true] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (V.xor_mem a b ha hb)
    · right; rw [xorVec_assoc]; exact V.xor_mem _ _ ha hb
    · right
      have hr : xorVec (xorVec a b) vStar = xorVec (xorVec a vStar) b := by
        rw [xorVec_assoc, xorVec_comm b vStar, ← xorVec_assoc]
      rw [hr]; exact V.xor_mem _ _ ha hb
    · left
      have hr : xorVec a b = xorVec (xorVec a vStar) (xorVec b vStar) := by
        funext i; simp only [xorVec]; cases a i <;> cases b i <;> cases vStar i <;> rfl
      rw [hr]; exact V.xor_mem _ _ ha hb

def F2Subspace.ortho {n : Nat} (V : F2Subspace n) : F2Subspace n where
  mem := fun x => (allBitVecs n).all (fun v => !(V.mem v) || !(dotF2 v x))
  zero_mem := by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    intro v _; right; exact dotF2_zero_right v (zeroVec n) (fun _ => rfl)
  xor_mem := fun a b ha hb => by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
    intro v hv
    cases hVv : V.mem v with
    | false => exact Or.inl rfl
    | true =>
      right; rw [dotF2_xor_right]
      have ha0 : dotF2 v a = false := by
        rcases ha v hv with h1 | h2
        · rw [hVv] at h1; cases h1
        · exact h2
      have hb0 : dotF2 v b = false := by
        rcases hb v hv with h1 | h2
        · rw [hVv] at h1; cases h1
        · exact h2
      rw [ha0, hb0]; rfl

theorem mem_ortho_iff {n : Nat} (V : F2Subspace n) (x : BitVecN n) :
    V.ortho.mem x = true ↔ ∀ v : BitVecN n, V.mem v = true → dotF2 v x = false := by
  simp only [F2Subspace.ortho, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h v hv
    rcases h v (mem_allBitVecs v) with h1 | h2
    · rw [hv] at h1; cases h1
    · exact h2
  · intro h v _
    cases hVv : V.mem v with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h v hVv)

theorem listSumInt_neg {α : Type} (f : α → Int) (xs : List α) :
    listSumInt (fun x => -f x) xs = -(listSumInt f xs) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [listSumInt, ih]; omega

theorem listSumInt_ite_constInt {α : Type} (p : α → Bool) (c : Int) (xs : List α) :
    listSumInt (fun x => if p x then c else 0) xs = Int.ofNat (countBool p xs) * c := by
  induction xs with
  | nil => simp [listSumInt, countBool]
  | cons x xs ih =>
    simp only [listSumInt, countBool, ih]
    cases p x with
    | false => simp
    | true =>
      have ha : Int.ofNat (1 + countBool p xs) = Int.ofNat 1 + Int.ofNat (countBool p xs) := Int.natCast_add _ _
      have h1 : Int.ofNat 1 = 1 := rfl
      simp only [↓reduceIte, ha, h1, Int.add_mul, Int.one_mul]

/-- Exact Orthogonal Complement Cardinality Identity: `|V| * |V^⊥| = 2^n`! -/
theorem ortho_card_mul {n : Nat} (V : F2Subspace n) :
    V.card * V.ortho.card = 2 ^ n := by
  have hFixX : ∀ x : BitVecN n,
      listSumInt (fun v => if V.mem v then signInt (dotF2 v x) else 0) (allBitVecs n) =
      if V.ortho.mem x then Int.ofNat V.card else 0 := by
    intro x
    cases hx : V.ortho.mem x with
    | true =>
      simp only [↓reduceIte]
      have hpt : (fun v : BitVecN n => if V.mem v then signInt (dotF2 v x) else 0) =
                 (fun v : BitVecN n => if V.mem v then (1 : Int) else 0) := by
        funext v
        cases hVv : V.mem v with
        | false => rfl
        | true => rw [(mem_ortho_iff V x).mp hx v hVv]; rfl
      rw [hpt, listSumInt_ite_constInt, Int.mul_one]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hex : ∃ vStar : BitVecN n, V.mem vStar = true ∧ dotF2 vStar x = true := by
        apply Classical.byContradiction; intro hno
        have ht : V.ortho.mem x = true := by
          rw [mem_ortho_iff]; intro v hv
          cases hd : dotF2 v x with | false => rfl | true => exact absurd ⟨v, hv, hd⟩ hno
        rw [ht] at hx; cases hx
      rcases hex with ⟨vStar, hvStar, hdot1⟩
      let S := listSumInt (fun v => if V.mem v then signInt (dotF2 v x) else 0) (allBitVecs n)
      have hneg : S = -S := by
        have hsh := (listSumInt_xor_shift (fun v => if V.mem v then signInt (dotF2 v x) else 0) vStar).symm
        have hpt : (fun v : BitVecN n => if V.mem (xorVec v vStar) then signInt (dotF2 (xorVec v vStar) x) else 0) =
                   (fun v : BitVecN n => -(if V.mem v then signInt (dotF2 v x) else 0)) := by
          funext v
          cases hVv : V.mem v with
          | true =>
            have h2 := V.xor_mem v vStar hVv hvStar
            simp only [h2, ↓reduceIte, dotF2_xor_left, hdot1]
            cases dotF2 v x <;> rfl
          | false =>
            have h2 : V.mem (xorVec v vStar) = false := by
              cases h3 : V.mem (xorVec v vStar) with
              | false => rfl
              | true =>
                have h4 := V.xor_mem _ vStar h3 hvStar
                rw [xorVec_assoc, xorVec_self, xorVec_zero_right, hVv] at h4; cases h4
            simp [h2]
        calc S = listSumInt (fun v => if V.mem (xorVec v vStar) then signInt (dotF2 (xorVec v vStar) x) else 0) (allBitVecs n) := hsh
          _ = listSumInt (fun v => -(if V.mem v then signInt (dotF2 v x) else 0)) (allBitVecs n) := by rw [hpt]
          _ = -S := listSumInt_neg _ _
      omega
  have hFixV : ∀ v : BitVecN n,
      listSumInt (fun x => if V.mem v then signInt (dotF2 v x) else 0) (allBitVecs n) =
      if v == zeroVec n then Int.ofNat (2 ^ n) else 0 := by
    intro v
    cases hVv : V.mem v with
    | false =>
      have hne : (v == zeroVec n) = false := by
        cases h : (v == zeroVec n) with
        | false => rfl
        | true => have hz := eq_of_beq h; subst hz; rw [V.zero_mem] at hVv; cases hVv
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ xs : List (BitVecN n), listSumInt (fun _ => (0 : Int)) xs = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [listSumInt, ih]
      exact h0 (allBitVecs n)
    | true =>
      simp only [↓reduceIte]
      by_cases hv0 : v = zeroVec n
      · subst hv0; simp only [beq_self_eq_true, ↓reduceIte]
        have hpt : (fun x : BitVecN n => signInt (dotF2 (zeroVec n) x)) = (fun _ => (1 : Int)) := by
          funext x; rw [dotF2_zero_left (zeroVec n) x (fun _ => rfl)]; rfl
        rw [hpt]
        have hlen : ∀ xs : List (BitVecN n), listSumInt (fun _ => (1 : Int)) xs = Int.ofNat xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ tl ih =>
            have ha : Int.ofNat (tl.length + 1) = Int.ofNat tl.length + Int.ofNat 1 := Int.natCast_add _ _
            have h1 : Int.ofNat 1 = 1 := rfl
            simp only [listSumInt, List.length_cons, ih, ha, h1]; omega
        rw [hlen, allBitVecs_length]
      · have hne : (v == zeroVec n) = false := by
          cases h : (v == zeroVec n) with | false => rfl | true => exact absurd (eq_of_beq h) hv0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hex : ∃ i : Fin n, v i = true := by
          apply Classical.byContradiction; intro hno
          apply hv0; funext i
          cases hvi : v i with | false => rfl | true => exact absurd ⟨i, hvi⟩ hno
        rcases hex with ⟨i, hvi⟩
        let ei : BitVecN n := setBit (zeroVec n) i true
        have hdot1 : dotF2 v ei = true := by
          rw [dotF2_clearBit_left v ei i hvi]
          have h0 : dotF2 (setBit v i false) ei = false := by
            refine (dotF2_eq_of_pointwise _ ei (zeroVec n) ?_).trans (dotF2_zero_right _ _ (fun _ => rfl))
            intro j hj
            by_cases hji : j = i
            · subst hji; rw [setBit_self] at hj; cases hj
            · simp [ei, setBit_ne _ _ _ _ hji, zeroVec]
          simp only [ei, h0, setBit_self]; rfl
        let S := listSumInt (fun x => signInt (dotF2 v x)) (allBitVecs n)
        have hneg : S = -S := by
          have hsh := (listSumInt_xor_shift (fun x => signInt (dotF2 v x)) ei).symm
          have hpt : (fun x : BitVecN n => signInt (dotF2 v (xorVec x ei))) =
                     (fun x : BitVecN n => -(signInt (dotF2 v x))) := by
            funext x; rw [dotF2_xor_right, hdot1]; cases dotF2 v x <;> rfl
          calc S = listSumInt (fun x => signInt (dotF2 v (xorVec x ei))) (allBitVecs n) := hsh
            _ = listSumInt (fun x => -(signInt (dotF2 v x))) (allBitVecs n) := by rw [hpt]
            _ = -S := listSumInt_neg _ _
        omega
  have hL :
      listSumInt (fun x => listSumInt (fun v => if V.mem v then signInt (dotF2 v x) else 0) (allBitVecs n))
                 (allBitVecs n) = Int.ofNat (V.card * V.ortho.card) := by
    have hpt : (fun x => listSumInt (fun v => if V.mem v then signInt (dotF2 v x) else 0) (allBitVecs n)) =
               (fun x => if V.ortho.mem x then Int.ofNat V.card else 0) := funext hFixX
    rw [hpt, listSumInt_ite_constInt, Int.mul_comm]
    exact (Int.natCast_mul V.card V.ortho.card).symm
  have hR :
      listSumInt (fun v => listSumInt (fun x => if V.mem v then signInt (dotF2 v x) else 0) (allBitVecs n))
                 (allBitVecs n) = Int.ofNat (2 ^ n) := by
    have hpt : (fun v => listSumInt (fun x => if V.mem v then signInt (dotF2 v x) else 0) (allBitVecs n)) =
               (fun v => if v == zeroVec n then Int.ofNat (2 ^ n) else 0) := funext hFixV
    rw [hpt, listSumInt_ite_constInt]
    have hCnt1 : ∀ (k : Nat), countBool (fun x : BitVecN k => x == zeroVec k) (allBitVecs k) = 1 := by
      intro k; induction k with
      | zero =>
        simp only [allBitVecs, countBool]
        have hz : (fun i : Fin 0 => Fin.elim0 i) = zeroVec 0 := by funext i; exact Fin.elim0 i
        simp [hz]
      | succ k ih =>
        simp only [allBitVecs, countBool_append, countBool_map]
        have hT : countBool (fun x : BitVecN k => consBit true x == zeroVec (k + 1)) (allBitVecs k) = 0 := by
          rw [countBool_eq_zero_iff]; intro x _
          cases hb : (consBit true x == zeroVec (k + 1)) with
          | false => rfl
          | true => have h0 := congrFun (eq_of_beq hb) 0; simp [consBit, zeroVec] at h0
        have hF : countBool (fun x : BitVecN k => consBit false x == zeroVec (k + 1)) (allBitVecs k) =
                  countBool (fun x : BitVecN k => x == zeroVec k) (allBitVecs k) := by
          refine countBool_eq_of_iff _ _ (allBitVecs k) ?_
          intro x _
          cases hb : (x == zeroVec k) with
          | true =>
            have hx := eq_of_beq hb; subst hx
            have hz : consBit false (zeroVec k) = zeroVec (k + 1) := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            simp [hz]
          | false =>
            cases hb2 : (consBit false x == zeroVec (k + 1)) with
            | false => rfl
            | true =>
              have hxe : x = zeroVec k := by
                funext j; have := congrFun (eq_of_beq hb2) j.succ; exact this
              subst hxe; simp at hb
        rw [hT, hF, ih]
    rw [hCnt1 n]; have h1 : Int.ofNat 1 = 1 := rfl; rw [h1, Int.one_mul]
  have heq : Int.ofNat (V.card * V.ortho.card) = Int.ofNat (2 ^ n) := by
    rw [← hL, ← hR, listSumInt_swap]
  exact Int.ofNat.inj heq

def zeroSubspace (n : Nat) : F2Subspace n where
  mem := fun x => x == zeroVec n
  zero_mem := by simp
  xor_mem := fun a b ha hb => by rw [eq_of_beq ha, eq_of_beq hb, xorVec_self]; simp

theorem zeroSubspace_card (n : Nat) : (zeroSubspace n).card = 1 := by
  have h := ortho_card_mul (zeroSubspace n)
  have hAll : (zeroSubspace n).ortho.card = 2 ^ n := by
    have ht : ∀ x : BitVecN n, (zeroSubspace n).ortho.mem x = true := by
      intro x; rw [mem_ortho_iff]; intro v hv
      rw [eq_of_beq hv]; exact dotF2_zero_left (zeroVec n) x (fun _ => rfl)
    simp only [F2Subspace.card]
    have hcnt : ∀ xs : List (BitVecN n), countBool (zeroSubspace n).ortho.mem xs = xs.length := by
      intro xs; induction xs with | nil => rfl | cons x xs ih => simp [countBool, ht x, ih]; omega
    rw [hcnt, allBitVecs_length]
  rw [hAll] at h
  have hpos : 0 < 2 ^ n := pow_pos_of_pos (by omega)
  have : (zeroSubspace n).card * 2 ^ n = 1 * 2 ^ n := by rw [Nat.one_mul]; exact h
  exact Nat.eq_of_mul_eq_mul_right hpos this

def spanSubspace {n : Nat} : List (BitVecN n) → F2Subspace n
  | [] => zeroSubspace n
  | v :: vs => (spanSubspace vs).adjoin v

theorem mem_spanSubspace_of_mem {n : Nat} :
    ∀ (L : List (BitVecN n)) (v : BitVecN n), v ∈ L → (spanSubspace L).mem v = true
  | [], _, h => nomatch h
  | _ :: vs, v, hMem => by
    simp only [spanSubspace, F2Subspace.adjoin, Bool.or_eq_true]
    cases hMem with
    | head => right; rw [xorVec_self]; exact (spanSubspace vs).zero_mem
    | tail _ hTail => left; exact mem_spanSubspace_of_mem vs v hTail

structure LinEq (n : Nat) where
  coeff : BitVecN n
  rhs : Bool

def evalLinEq {n : Nat} (e : LinEq n) (x : BitVecN n) : Bool :=
  dotF2 e.coeff x == e.rhs

abbrev LinClause (n : Nat) := List (LinEq n)

def evalLinClause {n : Nat} (C : LinClause n) (x : BitVecN n) : Bool :=
  C.any (fun e => evalLinEq e x)

def clauseSubspace {n : Nat} (C : LinClause n) : F2Subspace n :=
  spanSubspace (C.map LinEq.coeff)

inductive DagStep {n : Nat} (Φ : List (LinClause n)) (lines : List (LinClause n))
    (k : Nat) (C : LinClause n) : Type where
  | axiomStep (hMem : C ∈ Φ) : DagStep Φ lines k C
  | weakenStep (j : Fin lines.length) (hj : j.val < k)
      (hEnt : ∀ x : BitVecN n, evalLinClause (lines.get j) x = true → evalLinClause C x = true) :
      DagStep Φ lines k C
  | resolveStep (ℓ : LinEq n) (i j : Fin lines.length) (hi : i.val < k) (hj : j.val < k)
      (hLeft : ∀ x : BitVecN n, evalLinClause C x = false → evalLinEq ℓ x = false →
        evalLinClause (lines.get i) x = false)
      (hRight : ∀ x : BitVecN n, evalLinClause C x = false → evalLinEq ℓ x = true →
        evalLinClause (lines.get j) x = false) :
      DagStep Φ lines k C

structure DagResXor {n : Nat} (Φ : List (LinClause n)) where
  lines : List (LinClause n)
  nonempty : 0 < lines.length
  valid : ∀ k : Fin lines.length, DagStep Φ lines k.val (lines.get k)
  final_empty : lines.get ⟨lines.length - 1, by omega⟩ = []

def DagResXor.size {n : Nat} {Φ : List (LinClause n)} (pf : DagResXor Φ) : Nat :=
  pf.lines.length

def MaskSub {m : Nat} (A B : BitVecN m) : Prop :=
  ∀ b : Fin m, A b = true → B b = true

def interMask {m : Nat} (A B : BitVecN m) : BitVecN m := fun b => A b && B b

def diffMask  {m : Nat} (A B : BitVecN m) : BitVecN m := fun b => A b && !(B b)

abbrev BoolLit (m : Nat) := Fin m × Bool

abbrev BoolClause (m : Nat) := List (BoolLit m)

def evalBoolClause {m : Nat} (C : BoolClause m) (y : BitVecN m) : Bool :=
  C.any (fun lit => y lit.1 == lit.2)

theorem listSum_eq_of_pointwise {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [listSum, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_mul_left {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    listSum (fun x => c * f x) xs = c * listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum, ih, Nat.mul_add]

theorem listSum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp [listSum]
  | cons _ _ ih => simp only [List.cons_append, listSum, ih]; omega

theorem listSum_const {α : Type} (c : Nat) (xs : List α) :
    listSum (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => simp [listSum]
  | cons _ _ ih => simp only [listSum, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

theorem countBool_finRange_eq_one (r : Nat) (x : Fin r) :
    countBool (fun y : Fin r => x == y) (List.finRange r) = 1 := by
  induction r with
  | zero => exact Fin.elim0 x
  | succ r ih =>
    rw [List.finRange_succ]; simp only [countBool, countBool_map]
    refine Fin.cases ?_ ?_ x
    · simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : countBool (fun y : Fin r => (0 : Fin (r + 1)) == y.succ) (List.finRange r) = 0 := by
        rw [countBool_eq_zero_iff]; intro y _
        cases hb : ((0 : Fin (r + 1)) == y.succ) with
        | false => rfl | true => exact absurd (eq_of_beq hb).symm (Fin.succ_ne_zero y)
      rw [h0]
    · intro j
      have hne : (j.succ == (0 : Fin (r + 1))) = false := by
        cases hb : (j.succ == (0 : Fin (r + 1))) with
        | false => rfl | true => exact absurd (eq_of_beq hb) (Fin.succ_ne_zero j)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hEq : (fun y : Fin r => j.succ == y.succ) = (fun y : Fin r => j == y) := by
        funext y
        cases hb : (j == y) with
        | true => rw [eq_of_beq hb]; simp
        | false =>
          cases hb2 : (j.succ == y.succ) with
          | false => rfl
          | true =>
            have hje := Fin.ext (Nat.succ.inj (congrArg Fin.val (eq_of_beq hb2)))
            subst hje; simp at hb
      rw [hEq]; exact ih j

def listXor : List Bool → Bool
  | [] => false
  | b :: bs => xor b (listXor bs)

theorem countBool_eq_zeroVec (n : Nat) :
    countBool (fun x : BitVecN n => x == zeroVec n) (allBitVecs n) = 1 :=
  zeroSubspace_card n

theorem eq_of_xorVec_eq_zero {n : Nat} (a b : BitVecN n) (h : xorVec a b = zeroVec n) : a = b := by
  funext i; have hi := congrFun h i; simp only [xorVec, zeroVec] at hi
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem listXor_xor_map {α : Type} (xs : List α) (f g : α → Bool) :
    listXor (xs.map (fun x => xor (f x) (g x))) = xor (listXor (xs.map f)) (listXor (xs.map g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listXor, ih]
    cases f x <;> cases g x <;> cases listXor (xs.map f) <;> cases listXor (xs.map g) <;> rfl

theorem listXor_const_false {α : Type} (xs : List α) :
    listXor (xs.map (fun _ => false)) = false := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, listXor, ih]; rfl

theorem listXor_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    listXor (xs.map (fun x => listXor (ys.map (fun y => f x y)))) =
    listXor (ys.map (fun y => listXor (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil => simp only [List.map_nil, listXor]; exact (listXor_const_false ys).symm
  | cons x xs ih =>
    simp only [List.map_cons, listXor, ih]
    exact (listXor_xor_map ys (fun y => f x y) (fun y => listXor (xs.map (fun x' => f x' y)))).symm

theorem dotF2_eq_listXor_finRange :
    ∀ {n : Nat} (a b : BitVecN n),
      dotF2 a b = listXor ((List.finRange n).map (fun i => a i && b i)) := by
  intro n; induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    rw [List.finRange_succ, List.map_cons, List.map_map, listXor, dotF2]
    congr 1
    exact ih (fun j => a j.succ) (fun j => b j.succ)

theorem listXor_ite_unique {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (a : α) (f : α → Bool)
    (h1 : countBool (fun x => x == a) xs = 1) :
    listXor (xs.map (fun x => if x == a then f x else false)) = f a := by
  induction xs with
  | nil => simp [countBool] at h1
  | cons x xs ih =>
    simp only [List.map_cons, listXor]
    cases hb : (x == a) with
    | true =>
      have heq := eq_of_beq hb; subst heq
      simp only [countBool, beq_self_eq_true, ↓reduceIte] at h1
      have h0 : countBool (fun y => y == x) xs = 0 := by omega
      have hAll0 : listXor (xs.map (fun y => if y == x then f y else false)) = false := by
        have hEq : xs.map (fun y => if y == x then f y else false) = xs.map (fun _ => false) := by
          apply List.map_congr_left; intro y hy
          have hF : (y == x) = false := (countBool_eq_zero_iff _ _).mp h0 y hy
          simp [hF]
        rw [hEq]; exact listXor_const_false xs
      rw [hAll0, Bool.xor_false]; simp
    | false =>
      simp only [countBool, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      exact ih h1

/-- Linear-algebra pivot-column bijection (`subspace_pivot_columns`):
    For EVERY `F2Subspace m` `I`, there exists a coordinate pivot mask `P : BitVecN m` such that
    `I.card = 2 ^ maskWeight P` AND `T ↦ interMask T P` is a 100% exact bijection from `I`
    onto `{S : MaskSub S P}`! -/
theorem subspace_pivot_columns :
    ∀ {m : Nat} (I : F2Subspace m),
      ∃ P : BitVecN m,
        I.card = 2 ^ maskWeight P ∧
        (∀ S : BitVecN m, MaskSub S P →
          countBool (fun T => I.mem T && (interMask T P == S)) (allBitVecs m) = 1) := by
  intro m; induction m with
  | zero =>
    intro I
    refine ⟨zeroVec 0, ?_, ?_⟩
    · have hEq : I.mem = (fun x => x == zeroVec 0) := by
        funext x
        have hx0 : x = zeroVec 0 := funext (fun i => Fin.elim0 i)
        subst hx0; rw [I.zero_mem]; simp
      simp only [F2Subspace.card, hEq, maskWeight_zero, Nat.pow_zero]
      exact countBool_eq_zeroVec 0
    · intro S _
      have hEq : (fun T : BitVecN 0 => I.mem T && (interMask T (zeroVec 0) == S)) =
                 (fun T : BitVecN 0 => T == zeroVec 0) := by
        funext T
        have hT0 : T = zeroVec 0 := funext (fun i => Fin.elim0 i)
        have hS0 : S = zeroVec 0 := funext (fun i => Fin.elim0 i)
        have hI0 : interMask (zeroVec 0) (zeroVec 0) = zeroVec 0 := funext (fun i => Fin.elim0 i)
        subst hT0; subst hS0; rw [I.zero_mem, hI0]; simp
      rw [countBool_eq_of_iff _ _ _ (fun T _ => congrFun hEq T)]
      exact countBool_eq_zeroVec 0
  | succ m ih =>
    intro I
    let I0 : F2Subspace m := {
      mem := fun t => I.mem (consBit false t)
      zero_mem := by
        have h0 : consBit false (zeroVec m) = zeroVec (m + 1) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [h0]; exact I.zero_mem
      xor_mem := fun a b ha hb => by
        have hx : consBit false (xorVec a b) = xorVec (consBit false a) (consBit false b) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hx]; exact I.xor_mem _ _ ha hb
    }
    rcases ih I0 with ⟨P0, hCard0, hBij0⟩
    have hSplitAll : ∀ (p : BitVecN (m + 1) → Bool),
        countBool p (allBitVecs (m + 1)) =
        countBool (fun t => p (consBit false t)) (allBitVecs m) +
        countBool (fun t => p (consBit true t)) (allBitVecs m) := by
      intro p; simp only [allBitVecs, countBool_append, countBool_map]
    by_cases hEx1 : ∃ x1 : BitVecN (m + 1), I.mem x1 = true ∧ x1 0 = true
    · rcases hEx1 with ⟨x1, hx1Mem, hx10⟩
      let P : BitVecN (m + 1) := consBit true P0
      have hWtP : maskWeight P = maskWeight P0 + 1 := by
        simp only [P, maskWeight, consBit, Fin.cases_zero, Fin.cases_succ, ↓reduceIte]
        have hEta : (fun j : Fin m => P0 j) = P0 := rfl
        rw [hEta]; omega
      have hShift1 : ∀ (q : BitVecN (m + 1) → Bool),
          countBool (fun t => I.mem (consBit true t) && q (consBit true t)) (allBitVecs m) =
          countBool (fun t => I0.mem t && q (xorVec (consBit false t) x1)) (allBitVecs m) := by
        intro q
        let x1t : BitVecN m := fun j => x1 j.succ
        have hBi : ∀ t : BitVecN m, xorVec (consBit false (xorVec t x1t)) x1 = consBit true t := by
          intro t; funext i; refine Fin.cases ?_ ?_ i
          · simp [xorVec, consBit, hx10]
          · intro j; simp [xorVec, consBit, x1t]
        have hEqPred : (fun t => I.mem (consBit true t) && q (consBit true t)) =
                       (fun t => (fun u => I0.mem u && q (xorVec (consBit false u) x1)) (xorVec t x1t)) := by
          funext t; simp only [I0]
          rw [hBi t]
          have hMemIff : I.mem (consBit true t) = I.mem (consBit false (xorVec t x1t)) := by
            have hx : consBit false (xorVec t x1t) = xorVec (consBit true t) x1 := by
              rw [← hBi t, xorVec_assoc, xorVec_self, xorVec_zero_right]
            rw [hx]
            cases hm : I.mem (consBit true t) with
            | true => exact (I.xor_mem _ _ hm hx1Mem).symm
            | false =>
              cases hm2 : I.mem (xorVec (consBit true t) x1) with
              | false => rfl
              | true =>
                have hc := I.xor_mem _ _ hm2 hx1Mem
                rw [xorVec_assoc, xorVec_self, xorVec_zero_right] at hc
                rw [hc] at hm; cases hm
          rw [hMemIff]
        rw [hEqPred]
        exact countBool_xor_shift (fun u => I0.mem u && q (xorVec (consBit false u) x1)) x1t
      refine ⟨P, ?_, ?_⟩
      · simp only [F2Subspace.card, hSplitAll]
        have h1 := hShift1 (fun _ => true)
        simp only [Bool.and_true] at h1
        rw [h1]
        change I0.card + I0.card = 2 ^ maskWeight P
        rw [hCard0, hWtP, Nat.pow_succ]; omega
      · intro S hSubS
        let St : BitVecN m := fun j => S j.succ
        have hSubSt : MaskSub St P0 := fun j hj => hSubS j.succ hj
        rw [hSplitAll]
        cases hS0 : S 0 with
        | false =>
          have hTrue0 : countBool (fun t => I.mem (consBit true t) && (interMask (consBit true t) P == S)) (allBitVecs m) = 0 := by
            rw [countBool_eq_zero_iff]; intro t _
            cases hb : (interMask (consBit true t) P == S) with
            | false => simp
            | true =>
              have h0 := congrFun (eq_of_beq hb) 0
              simp [interMask, P, consBit, hS0] at h0
          rw [hTrue0, Nat.add_zero]
          have hEq0 : (fun t => I.mem (consBit false t) && (interMask (consBit false t) P == S)) =
                      (fun t => I0.mem t && (interMask t P0 == St)) := by
            funext t; simp only [I0]; congr 1
            cases h1 : (interMask (consBit false t) P == S) with
            | true =>
              have hSt : interMask t P0 = St := funext (fun j => congrFun (eq_of_beq h1) j.succ)
              rw [hSt]; simp
            | false =>
              cases h2 : (interMask t P0 == St) with
              | false => rfl
              | true =>
                have hAll : interMask (consBit false t) P = S := by
                  funext i; refine Fin.cases ?_ ?_ i
                  · simp [interMask, P, consBit, hS0]
                  · intro j; exact congrFun (eq_of_beq h2) j
                rw [hAll] at h1; simp at h1
          rw [hEq0]; exact hBij0 St hSubSt
        | true =>
          have hFalse0 : countBool (fun t => I.mem (consBit false t) && (interMask (consBit false t) P == S)) (allBitVecs m) = 0 := by
            rw [countBool_eq_zero_iff]; intro t _
            cases hb : (interMask (consBit false t) P == S) with
            | false => simp
            | true =>
              have h0 := congrFun (eq_of_beq hb) 0
              simp [interMask, P, consBit, hS0] at h0
          rw [hFalse0, Nat.zero_add, hShift1 (fun x => interMask x P == S)]
          let S' : BitVecN m := xorVec St (interMask (fun j => x1 j.succ) P0)
          have hSubS' : MaskSub S' P0 := by
            intro j hj
            cases hPj : P0 j with
            | true => rfl
            | false =>
              have hStF : St j = false := by
                cases hst : St j with | false => rfl | true => have := hSubSt j hst; rw [hPj] at this; cases this
              simp [S', xorVec, interMask, hStF, hPj] at hj
          have hEq1 : (fun t => I0.mem t && (interMask (xorVec (consBit false t) x1) P == S)) =
                      (fun t => I0.mem t && (interMask t P0 == S')) := by
            funext t; congr 1
            cases h1 : (interMask (xorVec (consBit false t) x1) P == S) with
            | true =>
              have heq := eq_of_beq h1
              have hTail : interMask t P0 = S' := by
                funext j
                have hj := congrFun heq j.succ
                simp only [interMask, xorVec, consBit, P, Fin.cases_succ, S', St] at hj ⊢
                cases htj : t j <;> cases hx1j : x1 j.succ <;> cases hP0j : P0 j <;> cases hSj : S j.succ <;> simp_all
              rw [hTail]; simp
            | false =>
              cases h2 : (interMask t P0 == S') with
              | false => rfl
              | true =>
                have hAll : interMask (xorVec (consBit false t) x1) P = S := by
                  funext i; refine Fin.cases ?_ ?_ i
                  · simp [interMask, xorVec, consBit, P, hx10, hS0]
                  · intro j
                    have hj := congrFun (eq_of_beq h2) j
                    simp only [interMask, xorVec, consBit, P, Fin.cases_succ, S', St] at hj ⊢
                    cases hP0j : P0 j with
                    | false =>
                      have hSjF : S j.succ = false := by cases h : S j.succ with | false => rfl | true => have := hSubSt j h; rw [hP0j] at this; cases this
                      simp [hSjF]
                    | true =>
                      cases htj : t j <;> cases hx1j : x1 j.succ <;> cases hSj : S j.succ <;> simp_all
                rw [hAll] at h1; simp at h1
          rw [hEq1]; exact hBij0 S' hSubS'
    · have hAllF : ∀ t : BitVecN m, I.mem (consBit true t) = false := by
        intro t; cases hm : I.mem (consBit true t) with
        | false => rfl
        | true => exact absurd ⟨consBit true t, hm, rfl⟩ hEx1
      let P : BitVecN (m + 1) := consBit false P0
      have hWtP : maskWeight P = maskWeight P0 := by
        simp only [P, maskWeight, consBit, Fin.cases_zero, Fin.cases_succ, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      refine ⟨P, ?_, ?_⟩
      · simp only [F2Subspace.card, hSplitAll]
        have h0 : countBool (fun t => I.mem (consBit true t)) (allBitVecs m) = 0 :=
          (countBool_eq_zero_iff _ _).mpr (fun t _ => hAllF t)
        rw [h0, Nat.add_zero, hWtP]; exact hCard0
      · intro S hSubS
        have hS0 : S 0 = false := by
          cases hs0 : S 0 with | false => rfl | true => have := hSubS 0 hs0; simp [P, consBit] at this
        let St : BitVecN m := fun j => S j.succ
        have hSubSt : MaskSub St P0 := fun j hj => hSubS j.succ hj
        rw [hSplitAll]
        have hTrue0 : countBool (fun t => I.mem (consBit true t) && (interMask (consBit true t) P == S)) (allBitVecs m) = 0 :=
          (countBool_eq_zero_iff _ _).mpr (fun t _ => by simp [hAllF t])
        rw [hTrue0, Nat.add_zero]
        have hEq0 : (fun t => I.mem (consBit false t) && (interMask (consBit false t) P == S)) =
                    (fun t => I0.mem t && (interMask t P0 == St)) := by
          funext t; simp only [I0]; congr 1
          cases h1 : (interMask (consBit false t) P == S) with
          | true =>
            have hSt : interMask t P0 = St := funext (fun j => congrFun (eq_of_beq h1) j.succ)
            rw [hSt]; simp
          | false =>
            cases h2 : (interMask t P0 == St) with
            | false => rfl
            | true =>
              have hAll : interMask (consBit false t) P = S := by
                funext i; refine Fin.cases ?_ ?_ i
                · simp [interMask, P, consBit, hS0]
                · intro j; exact congrFun (eq_of_beq h2) j
              rw [hAll] at h1; simp at h1
        rw [hEq0]; exact hBij0 St hSubSt

def orVec {n : Nat} (a b : BitVecN n) : BitVecN n := fun i => a i || b i

def maskSubBool : ∀ {n : Nat}, BitVecN n → BitVecN n → Bool
  | 0, _, _ => true
  | _ + 1, a, b => (!a 0 || b 0) && maskSubBool (fun j => a j.succ) (fun j => b j.succ)

theorem maskSubBool_eq_true_iff : ∀ {n : Nat} (a b : BitVecN n),
    maskSubBool a b = true ↔ MaskSub a b
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, a, b => by
    simp only [maskSubBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    rw [maskSubBool_eq_true_iff]
    constructor
    · rintro ⟨h0, htl⟩ i
      refine Fin.cases ?_ (fun j hj => htl j hj) i
      intro ha0
      rcases h0 with hF | hT
      · rw [ha0] at hF; cases hF
      · exact hT
    · intro h
      refine ⟨?_, fun j hj => h j.succ hj⟩
      cases ha0 : a 0 with
      | false => left; rfl
      | true => right; exact h 0 ha0

theorem maskSubBool_self : ∀ {n : Nat} (a : BitVecN n), maskSubBool a a = true :=
  fun a => (maskSubBool_eq_true_iff a a).mpr (fun _ h => h)

theorem maskSubBool_zero_left : ∀ {n : Nat} (a : BitVecN n), maskSubBool (zeroVec n) a = true :=
  fun a => (maskSubBool_eq_true_iff (zeroVec _) a).mpr (fun _ h => by simp [zeroVec] at h)

theorem maskSubBool_orVec_left {n : Nat} (m1 m2 a : BitVecN n) :
    maskSubBool (orVec m1 m2) a = (maskSubBool m1 a && maskSubBool m2 a) := by
  cases h : (maskSubBool m1 a && maskSubBool m2 a) with
  | true =>
    rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
    rw [maskSubBool_eq_true_iff] at h1 h2 ⊢
    intro i hi; simp only [orVec, Bool.or_eq_true] at hi
    rcases hi with h1i | h2i
    · exact h1 i h1i
    · exact h2 i h2i
  | false =>
    cases h0 : maskSubBool (orVec m1 m2) a with
    | false => rfl
    | true =>
      rw [maskSubBool_eq_true_iff] at h0
      have h1 : maskSubBool m1 a = true := (maskSubBool_eq_true_iff m1 a).mpr (fun i hi => h0 i (by simp [orVec, hi]))
      have h2 : maskSubBool m2 a = true := (maskSubBool_eq_true_iff m2 a).mpr (fun i hi => h0 i (by simp [orVec, hi]))
      rw [h1, h2] at h; cases h

theorem maskWeight_orVec_le : ∀ {n : Nat} (a b : BitVecN n),
    maskWeight (orVec a b) ≤ maskWeight a + maskWeight b
  | 0, _, _ => Nat.le_refl 0
  | n + 1, a, b => by
    unfold maskWeight
    have ih := maskWeight_orVec_le (fun j => a j.succ) (fun j => b j.succ)
    have hTail : (fun j : Fin n => orVec a b j.succ) = orVec (fun j => a j.succ) (fun j => b j.succ) := rfl
    have hHead : (if orVec a b 0 = true then 1 else 0) ≤
        (if a 0 = true then 1 else 0) + (if b 0 = true then 1 else 0) := by
      have aux : ∀ x y : Bool, (if (x || y) = true then 1 else 0) ≤
          (if x = true then 1 else 0) + (if y = true then 1 else 0) := by decide
      exact aux (a 0) (b 0)
    rw [hTail]
    omega

theorem maskWeight_setBit_true_le : ∀ {n : Nat} (m : BitVecN n) (i : Fin n),
    maskWeight (setBit m i true) ≤ maskWeight m + 1
  | 0, _, i => Fin.elim0 i
  | n + 1, m, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [maskWeight]
      have h0 : setBit m (0 : Fin (n + 1)) true 0 = true := setBit_self m 0 true
      have hTail : (fun j : Fin n => setBit m (0 : Fin (n + 1)) true j.succ) = fun j => m j.succ :=
        funext (fun j => setBit_ne m 0 j.succ true (Fin.succ_ne_zero j))
      rw [h0, hTail]; cases m 0 <;> simp <;> omega
    · intro j
      simp only [maskWeight]
      have h0 : setBit m j.succ true 0 = m 0 := setBit_ne m j.succ 0 true (Fin.succ_ne_zero j).symm
      have hTail : (fun k : Fin n => setBit m j.succ true k.succ) = setBit (fun k => m k.succ) j true := by
        funext k; simp only [setBit]
        cases h : (k == j) with
        | true => rw [eq_of_beq h]; simp
        | false =>
          have h2 : (k.succ == j.succ) = false := by
            cases h' : (k.succ == j.succ) with | false => rfl | true =>
              have hkj : k = j := Fin.ext (Nat.succ.inj (congrArg Fin.val (eq_of_beq h')))
              rw [hkj, beq_self_eq_true] at h; cases h
          simp [h2]
      rw [h0, hTail]
      have ih := maskWeight_setBit_true_le (fun k => m k.succ) j
      cases m 0 <;> simp <;> omega

theorem maskWeight_setBit_false_lt : ∀ {n : Nat} (m : BitVecN n) (i : Fin n),
    m i = true → maskWeight (setBit m i false) + 1 = maskWeight m
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, m, i, hi => by
    refine Fin.cases ?_ ?_ i hi
    · intro h0
      simp only [maskWeight]
      have hs0 : setBit m (0 : Fin (n + 1)) false 0 = false := setBit_self m 0 false
      have hTail : (fun j : Fin n => setBit m (0 : Fin (n + 1)) false j.succ) = fun j => m j.succ :=
        funext (fun j => setBit_ne m 0 j.succ false (Fin.succ_ne_zero j))
      rw [hs0, h0, hTail]; simp [Nat.add_comm]
    · intro j hj
      simp only [maskWeight]
      have h0 : setBit m j.succ false 0 = m 0 := setBit_ne m j.succ 0 false (Fin.succ_ne_zero j).symm
      have hTail : (fun k : Fin n => setBit m j.succ false k.succ) = setBit (fun k => m k.succ) j false := by
        funext k; simp only [setBit]
        cases h : (k == j) with
        | true => rw [eq_of_beq h]; simp
        | false =>
          have h2 : (k.succ == j.succ) = false := by
            cases h' : (k.succ == j.succ) with | false => rfl | true =>
              have hkj : k = j := Fin.ext (Nat.succ.inj (congrArg Fin.val (eq_of_beq h')))
              rw [hkj, beq_self_eq_true] at h; cases h
          simp [h2]
      rw [h0, hTail]
      have ih := maskWeight_setBit_false_lt (fun k => m k.succ) j hj
      omega

theorem listXor_append (xs ys : List Bool) :
    listXor (xs ++ ys) = xor (listXor xs) (listXor ys) := by
  induction xs with
  | nil => simp [listXor]
  | cons a xs ih => simp only [List.cons_append, listXor, ih]; cases a <;> cases listXor xs <;> cases listXor ys <;> rfl

theorem listXor_and_left {α : Type} (c : Bool) (f : α → Bool) (xs : List α) :
    listXor (xs.map (fun x => c && f x)) = (c && listXor (xs.map f)) := by
  cases c with
  | false => simp only [Bool.false_and]; exact listXor_const_false xs
  | true => simp

theorem listXor_allBitVecs_eq_single {n : Nat} (a : BitVecN n) (f : BitVecN n → Bool) :
    listXor ((allBitVecs n).map (fun x => (x == a) && f x)) = f a := by
  have hCnt : countBool (fun x => x == a) (allBitVecs n) = 1 := by
    have hEq : (fun x => x == a) = (fun x => (fun y => y == zeroVec n) (xorVec x a)) := by
      funext x; cases h1 : (x == a) with
      | true => rw [eq_of_beq h1, xorVec_self]; simp
      | false =>
        cases h2 : (xorVec x a == zeroVec n) with
        | false => exact h2.symm
        | true =>
          have hx := eq_of_xorVec_eq_zero x a (eq_of_beq h2)
          rw [hx, beq_self_eq_true] at h1; cases h1
    rw [hEq, countBool_xor_shift (fun y => y == zeroVec n) a]
    exact countBool_eq_zeroVec n
  have hAux : ∀ xs : List (BitVecN n),
      countBool (fun x => x == a) xs = 1 →
      listXor (xs.map (fun x => (x == a) && f x)) = f a := by
    intro xs; induction xs with
    | nil => intro h; simp [countBool] at h
    | cons x rest ih =>
      intro hCnt; simp only [countBool] at hCnt; simp only [List.map_cons, listXor]
      cases hx : (x == a) with
      | true =>
        simp only [hx, ↓reduceIte] at hCnt
        have h0 : countBool (fun y => y == a) rest = 0 := by omega
        have hRestF : listXor (rest.map (fun y => (y == a) && f y)) = false := by
          have hAll : ∀ y ∈ rest, ((y == a) && f y) = false := fun y hy => by
            have := (countBool_eq_zero_iff (fun z => z == a) rest).mp h0 y hy
            simp [this]
          have hEq : rest.map (fun y => (y == a) && f y) = rest.map (fun _ => false) :=
            List.map_congr_left hAll
          rw [hEq]; exact listXor_const_false rest
        rw [eq_of_beq hx, hRestF]; simp
      | false =>
        simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hCnt
        rw [ih hCnt]; simp
  exact hAux (allBitVecs n) hCnt

/-- **EXACT MÖBIUS CANCELLATION IDENTITY OVER `𝔽_2` (`listXor_allBitVecs_sub_between`):**
    `∑_{b ⊆ m ⊆ a} 1 ≡ [b == a] (mod 2)`! -/
theorem listXor_allBitVecs_sub_between :
    ∀ {n : Nat} (b a : BitVecN n),
      listXor ((allBitVecs n).map (fun m => maskSubBool b m && maskSubBool m a)) = (b == a)
  | 0, b, a => by
    have hEq : b = a := funext (fun i => Fin.elim0 i)
    subst hEq; simp [allBitVecs, listXor, maskSubBool]
  | n + 1, b, a => by
    simp only [allBitVecs, List.map_append, List.map_map, listXor_append]
    let b' : BitVecN n := fun j => b j.succ
    let a' : BitVecN n := fun j => a j.succ
    have hF : (allBitVecs n).map ((fun m => maskSubBool b m && maskSubBool m a) ∘ consBit false) =
              (allBitVecs n).map (fun m => !b 0 && (maskSubBool b' m && maskSubBool m a')) := by
      apply List.map_congr_left; intro m _
      simp only [Function.comp_apply, maskSubBool, consBit, Fin.cases_zero, Fin.cases_succ, Bool.or_false, Bool.not_false, Bool.true_or, Bool.true_and]
      cases b 0 <;> cases maskSubBool b' m <;> cases maskSubBool m a' <;> rfl
    have hT : (allBitVecs n).map ((fun m => maskSubBool b m && maskSubBool m a) ∘ consBit true) =
              (allBitVecs n).map (fun m => a 0 && (maskSubBool b' m && maskSubBool m a')) := by
      apply List.map_congr_left; intro m _
      simp only [Function.comp_apply, maskSubBool, consBit, Fin.cases_zero, Fin.cases_succ, Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or]
      cases a 0 <;> cases maskSubBool b' m <;> cases maskSubBool m a' <;> rfl
    rw [hF, hT, listXor_and_left, listXor_and_left, listXor_allBitVecs_sub_between b' a']
    have hBeq : (b == a) = ((b 0 == a 0) && (b' == a')) := by
      cases h : ((b 0 == a 0) && (b' == a')) with
      | true =>
        rcases Bool.and_eq_true _ _ |>.mp h with ⟨h0, htl⟩
        have hba : b = a := by
          funext i; refine Fin.cases (eq_of_beq h0) (fun j => congrFun (eq_of_beq htl) j) i
        rw [hba]; simp
      | false =>
        cases hba : (b == a) with
        | false => rfl
        | true =>
          have heq := eq_of_beq hba
          have h0 : (b 0 == a 0) = true := by rw [heq]; simp
          have htl : (b' == a') = true := by
            have h' : b' = a' := funext (fun j => congrFun heq j.succ)
            rw [h']; simp
          rw [h0, htl] at h; cases h
    rw [hBeq]
    cases b 0 <;> cases a 0 <;> cases (b' == a') <;> rfl

/-- Canonical representation of `𝔽_2[x_1, ..., x_n] / ⟨x_i^2 - x_i⟩`:
    `p m = true` iff the multilinear monomial `∏_{i : m i} x_i` appears in `p`. -/
abbrev PolyF2 (n : Nat) := BitVecN n → Bool

def polyZero {n : Nat} : PolyF2 n := fun _ => false

def polyOne {n : Nat} : PolyF2 n := fun m => m == zeroVec n

def polyMonomial {n : Nat} (m0 : BitVecN n) : PolyF2 n := fun m => m == m0

def polyVar {n : Nat} (i : Fin n) : PolyF2 n := polyMonomial (setBit (zeroVec n) i true)

def polyAdd {n : Nat} (p q : PolyF2 n) : PolyF2 n := fun m => xor (p m) (q m)

def listPolyAdd {n : Nat} : List (PolyF2 n) → PolyF2 n
  | [] => polyZero
  | p :: ps => polyAdd p (listPolyAdd ps)

/-- Exact variable multiplication `x_i · p (mod x_i² - x_i)` directly on monomial coefficients! -/
def polyMulVar {n : Nat} (i : Fin n) (p : PolyF2 n) : PolyF2 n :=
  fun t => if t i then xor (p t) (p (setBit t i false)) else false

def polyDegLe {n : Nat} (p : PolyF2 n) (d : Nat) : Prop :=
  ∀ m : BitVecN n, p m = true → maskWeight m ≤ d

/-- Exact evaluation of `p ∈ PolyF2 n` at Boolean point `a ∈ {0, 1}^n`. -/
def polyEval {n : Nat} (p : PolyF2 n) (a : BitVecN n) : Bool :=
  listXor ((allBitVecs n).map (fun m => p m && maskSubBool m a))

/-- Exact Möbius transform recovering `PolyF2 n` from any truth table `f : BitVecN n → Bool`. -/
def polyMobius {n : Nat} (f : BitVecN n → Bool) : PolyF2 n :=
  fun m => listXor ((allBitVecs n).map (fun a => f a && maskSubBool a m))

/-- Exact ring multiplication in `𝔽_2[x_1, ..., x_n] / ⟨x_i^2 - x_i⟩`. -/
def polyMul {n : Nat} (p q : PolyF2 n) : PolyF2 n :=
  polyMobius (fun a => polyEval p a && polyEval q a)

theorem polyAdd_self {n : Nat} (p : PolyF2 n) : polyAdd p p = polyZero := by
  funext m; simp only [polyAdd, polyZero]; cases p m <;> rfl

theorem polyAdd_zero_left {n : Nat} (p : PolyF2 n) : polyAdd polyZero p = p := by
  funext m; simp only [polyAdd, polyZero, Bool.false_xor]

theorem polyAdd_zero_right {n : Nat} (p : PolyF2 n) : polyAdd p polyZero = p := by
  funext m; simp only [polyAdd, polyZero, Bool.xor_false]

theorem polyDegLe_zero {n : Nat} (d : Nat) : polyDegLe (polyZero (n := n)) d :=
  fun _ h => by cases h

theorem polyDegLe_one {n : Nat} (d : Nat) : polyDegLe (polyOne (n := n)) d := by
  intro m hm; rw [eq_of_beq hm, maskWeight_zero]; exact Nat.zero_le d

theorem polyDegLe_monomial {n : Nat} (m0 : BitVecN n) {d : Nat} (h : maskWeight m0 ≤ d) :
    polyDegLe (polyMonomial m0) d := by
  intro m hm; rw [eq_of_beq hm]; exact h

theorem polyDegLe_add {n : Nat} {p q : PolyF2 n} {d : Nat} (hp : polyDegLe p d) (hq : polyDegLe q d) :
    polyDegLe (polyAdd p q) d := by
  intro m hm; simp only [polyAdd] at hm
  cases hpm : p m with
  | true => exact hp m hpm
  | false => rw [hpm, Bool.false_xor] at hm; exact hq m hm

theorem polyDegLe_mono {n : Nat} {p : PolyF2 n} {d1 d2 : Nat} (hp : polyDegLe p d1) (h : d1 ≤ d2) :
    polyDegLe p d2 := fun m hm => Nat.le_trans (hp m hm) h

theorem polyDegLe_listPolyAdd {n : Nat} (ps : List (PolyF2 n)) (d : Nat)
    (hAll : ∀ p ∈ ps, polyDegLe p d) : polyDegLe (listPolyAdd ps) d := by
  induction ps with
  | nil => exact polyDegLe_zero d
  | cons p rest ih =>
    exact polyDegLe_add (hAll p (List.Mem.head _)) (ih (fun q hq => hAll q (List.Mem.tail _ hq)))

theorem polyDegLe_mulVar {n : Nat} (i : Fin n) {p : PolyF2 n} {d : Nat} (hp : polyDegLe p d) :
    polyDegLe (polyMulVar i p) (d + 1) := by
  intro t ht; simp only [polyMulVar] at ht
  cases hti : t i with
  | false => simp [hti] at ht
  | true =>
    simp only [hti, ↓reduceIte] at ht
    cases hpt : p t with
    | true => exact Nat.le_trans (hp t hpt) (Nat.le_succ d)
    | false =>
      rw [hpt, Bool.false_xor] at ht
      have hlt := maskWeight_setBit_false_lt t i hti
      have hSub := hp (setBit t i false) ht
      omega

theorem polyEval_zero {n : Nat} (a : BitVecN n) : polyEval polyZero a = false := by
  simp only [polyEval, polyZero, Bool.false_and]; exact listXor_const_false (allBitVecs n)

theorem polyEval_one {n : Nat} (a : BitVecN n) : polyEval polyOne a = true := by
  simp only [polyEval, polyOne]
  have h := listXor_allBitVecs_eq_single (zeroVec n) (fun m => maskSubBool m a)
  rw [h]; exact maskSubBool_zero_left a

theorem polyEval_monomial {n : Nat} (m0 a : BitVecN n) : polyEval (polyMonomial m0) a = maskSubBool m0 a := by
  simp only [polyEval, polyMonomial]
  exact listXor_allBitVecs_eq_single m0 (fun m => maskSubBool m a)

theorem polyEval_var {n : Nat} (i : Fin n) (a : BitVecN n) : polyEval (polyVar i) a = a i := by
  simp only [polyVar, polyEval_monomial]
  cases hai : a i with
  | true =>
    rw [maskSubBool_eq_true_iff]; intro j hj
    by_cases hji : j = i
    · rw [hji]; exact hai
    · rw [setBit_ne _ i j true hji] at hj; simp [zeroVec] at hj
  | false =>
    cases h : maskSubBool (setBit (zeroVec n) i true) a with
    | false => rfl
    | true =>
      have := (maskSubBool_eq_true_iff _ _).mp h i (setBit_self _ i true)
      rw [hai] at this; cases this

theorem polyEval_add {n : Nat} (p q : PolyF2 n) (a : BitVecN n) :
    polyEval (polyAdd p q) a = xor (polyEval p a) (polyEval q a) := by
  simp only [polyEval, polyAdd]
  have hPt : (allBitVecs n).map (fun m => xor (p m) (q m) && maskSubBool m a) =
             (allBitVecs n).map (fun m => xor (p m && maskSubBool m a) (q m && maskSubBool m a)) := by
    apply List.map_congr_left; intro m _; cases p m <;> cases q m <;> cases maskSubBool m a <;> rfl
  rw [hPt, listXor_xor_map]

theorem polyEval_listPolyAdd {n : Nat} (ps : List (PolyF2 n)) (a : BitVecN n) :
    polyEval (listPolyAdd ps) a = listXor (ps.map (fun p => polyEval p a)) := by
  induction ps with
  | nil => exact polyEval_zero a
  | cons p rest ih => simp only [listPolyAdd, List.map_cons, listXor, polyEval_add, ih]

/-- **EXACT MÖBIUS INVERSION (LEFT INVERSE): `polyEval (polyMobius f) a = f a`!** -/
theorem polyEval_polyMobius {n : Nat} (f : BitVecN n → Bool) (a : BitVecN n) :
    polyEval (polyMobius f) a = f a := by
  simp only [polyEval, polyMobius]
  have h1 : (allBitVecs n).map (fun m => listXor ((allBitVecs n).map (fun b => f b && maskSubBool b m)) && maskSubBool m a) =
            (allBitVecs n).map (fun m => listXor ((allBitVecs n).map (fun b => f b && (maskSubBool b m && maskSubBool m a)))) := by
    apply List.map_congr_left; intro m _
    have hComm : (listXor ((allBitVecs n).map (fun b => f b && maskSubBool b m)) && maskSubBool m a) =
                 (maskSubBool m a && listXor ((allBitVecs n).map (fun b => f b && maskSubBool b m))) := Bool.and_comm _ _
    rw [hComm, ← listXor_and_left]
    congr 1; apply List.map_congr_left; intro b _
    cases f b <;> cases maskSubBool b m <;> cases maskSubBool m a <;> rfl
  rw [h1, listXor_swap]
  have h2 : (allBitVecs n).map (fun b => listXor ((allBitVecs n).map (fun m => f b && (maskSubBool b m && maskSubBool m a)))) =
            (allBitVecs n).map (fun b => (b == a) && f b) := by
    apply List.map_congr_left; intro b _
    rw [listXor_and_left, listXor_allBitVecs_sub_between, Bool.and_comm]
  rw [h2, listXor_allBitVecs_eq_single]

/-- **EXACT MÖBIUS INVERSION (RIGHT INVERSE): `polyMobius (polyEval p) = p`!** -/
theorem polyMobius_polyEval {n : Nat} (p : PolyF2 n) : polyMobius (polyEval p) = p := by
  funext m0
  simp only [polyMobius, polyEval]
  have h1 : (allBitVecs n).map (fun a => listXor ((allBitVecs n).map (fun m => p m && maskSubBool m a)) && maskSubBool a m0) =
            (allBitVecs n).map (fun a => listXor ((allBitVecs n).map (fun m => p m && (maskSubBool m a && maskSubBool a m0)))) := by
    apply List.map_congr_left; intro a _
    have hComm : (listXor ((allBitVecs n).map (fun m => p m && maskSubBool m a)) && maskSubBool a m0) =
                 (maskSubBool a m0 && listXor ((allBitVecs n).map (fun m => p m && maskSubBool m a))) := Bool.and_comm _ _
    rw [hComm, ← listXor_and_left]
    congr 1; apply List.map_congr_left; intro m _
    cases p m <;> cases maskSubBool m a <;> cases maskSubBool a m0 <;> rfl
  rw [h1, listXor_swap]
  have h2 : (allBitVecs n).map (fun m => listXor ((allBitVecs n).map (fun a => p m && (maskSubBool m a && maskSubBool a m0)))) =
            (allBitVecs n).map (fun m => (m == m0) && p m) := by
    apply List.map_congr_left; intro m _
    rw [listXor_and_left, listXor_allBitVecs_sub_between, Bool.and_comm]
  rw [h2, listXor_allBitVecs_eq_single]

theorem polyEval_inj {n : Nat} {p q : PolyF2 n} (h : ∀ a : BitVecN n, polyEval p a = polyEval q a) : p = q := by
  have hFun : polyEval p = polyEval q := funext h
  rw [← polyMobius_polyEval p, ← polyMobius_polyEval q, hFun]

theorem polyEval_mul {n : Nat} (p q : PolyF2 n) (a : BitVecN n) :
    polyEval (polyMul p q) a = (polyEval p a && polyEval q a) :=
  polyEval_polyMobius (fun x => polyEval p x && polyEval q x) a

theorem polyMul_comm {n : Nat} (p q : PolyF2 n) : polyMul p q = polyMul q p :=
  polyEval_inj (fun a => by simp only [polyEval_mul, Bool.and_comm])

theorem polyMul_assoc {n : Nat} (p q r : PolyF2 n) : polyMul (polyMul p q) r = polyMul p (polyMul q r) :=
  polyEval_inj (fun a => by simp only [polyEval_mul, Bool.and_assoc])

theorem polyMul_one_left {n : Nat} (p : PolyF2 n) : polyMul polyOne p = p :=
  polyEval_inj (fun a => by simp only [polyEval_mul, polyEval_one, Bool.true_and])

theorem polyMul_zero_left {n : Nat} (p : PolyF2 n) : polyMul polyZero p = polyZero :=
  polyEval_inj (fun a => by simp only [polyEval_mul, polyEval_zero, Bool.false_and])

theorem polyMul_zero_right {n : Nat} (p : PolyF2 n) : polyMul p polyZero = polyZero := by
  rw [polyMul_comm, polyMul_zero_left]

theorem polyMul_add_left {n : Nat} (p q r : PolyF2 n) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) :=
  polyEval_inj (fun a => by simp only [polyEval_mul, polyEval_add]; cases polyEval p a <;> cases polyEval q a <;> cases polyEval r a <;> rfl)

theorem polyMul_add_right {n : Nat} (p q r : PolyF2 n) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) := by
  rw [polyMul_comm, polyMul_add_left, polyMul_comm q p, polyMul_comm r p]

theorem polyMul_monomial {n : Nat} (m1 m2 : BitVecN n) :
    polyMul (polyMonomial m1) (polyMonomial m2) = polyMonomial (orVec m1 m2) :=
  polyEval_inj (fun a => by simp only [polyEval_mul, polyEval_monomial, maskSubBool_orVec_left])

theorem polyMul_listPolyAdd_left {n : Nat} (ps : List (PolyF2 n)) (q : PolyF2 n) :
    polyMul (listPolyAdd ps) q = listPolyAdd (ps.map (fun p => polyMul p q)) := by
  induction ps with
  | nil => exact polyMul_zero_left q
  | cons p rest ih => simp only [listPolyAdd, List.map_cons, polyMul_add_left, ih]

theorem polyMul_listPolyAdd_right {n : Nat} (p : PolyF2 n) (qs : List (PolyF2 n)) :
    polyMul p (listPolyAdd qs) = listPolyAdd (qs.map (fun q => polyMul p q)) := by
  rw [polyMul_comm, polyMul_listPolyAdd_left]
  congr 1; apply List.map_congr_left; intro q _; exact polyMul_comm q p

theorem poly_eq_sum_monomials {n : Nat} (p : PolyF2 n) :
    p = listPolyAdd ((allBitVecs n).map (fun m => if p m then polyMonomial m else polyZero)) := by
  apply polyEval_inj; intro a
  rw [polyEval_listPolyAdd, List.map_map]
  have hEq : (allBitVecs n).map ((fun q => polyEval q a) ∘ fun m => if p m then polyMonomial m else polyZero) =
             (allBitVecs n).map (fun m => p m && maskSubBool m a) := by
    apply List.map_congr_left; intro m _
    simp only [Function.comp_apply]
    cases hpm : p m with
    | false => simp [polyEval_zero]
    | true => simp [polyEval_monomial]
  rw [hEq]; rfl

theorem polyEval_mulVar {n : Nat} (i : Fin n) (p : PolyF2 n) (a : BitVecN n) :
    polyEval (polyMulVar i p) a = (a i && polyEval p a) := by
  have hSplit : ∀ (q : PolyF2 n),
      polyMulVar i q = listPolyAdd ((allBitVecs n).map (fun m => if q m then polyMonomial (setBit m i true) else polyZero)) := by
    intro q; funext t
    have hVal : ∀ (xs : List (BitVecN n)) (f : BitVecN n → PolyF2 n),
        listPolyAdd (xs.map f) t = listXor (xs.map (fun x => f x t)) := by
      intro xs f; induction xs with | nil => rfl | cons x rest ih => simp only [List.map_cons, listPolyAdd, polyAdd, listXor, ih]
    rw [hVal]
    cases hti : t i with
    | false =>
      simp only [polyMulVar, hti, Bool.false_eq_true, ↓reduceIte]
      symm
      have hAllF : ∀ m ∈ allBitVecs n, (if q m then polyMonomial (setBit m i true) else polyZero) t = false := by
        intro m _; cases q m with
        | false => rfl
        | true =>
          simp only [↓reduceIte, polyMonomial]
          cases h : (t == setBit m i true) with
          | false => rfl
          | true =>
            have htEq := congrFun (eq_of_beq h) i
            rw [setBit_self, hti] at htEq; cases htEq
      rw [List.map_congr_left hAllF]; exact listXor_const_false (allBitVecs n)
    | true =>
      simp only [polyMulVar, hti, ↓reduceIte]
      have hPt : ∀ m ∈ allBitVecs n,
          (if q m then polyMonomial (setBit m i true) else polyZero) t =
          xor ((m == t) && q m) ((m == setBit t i false) && q m) := by
        intro m _
        have hNe : t ≠ setBit t i false := fun heq => by
          have := congrFun heq i; rw [setBit_self, hti] at this; cases this
        by_cases h1 : m = t
        · subst h1
          have hSt : setBit m i true = m := by
            funext j; by_cases hji : j = i
            · rw [hji, setBit_self, hti]
            · exact setBit_ne m i j true hji
          have hNeB : (m == setBit m i false) = false := by
            cases h : (m == setBit m i false) with | false => rfl | true => exact absurd (eq_of_beq h) hNe
          rw [hSt, hNeB]; cases q m <;> simp [polyMonomial, polyZero]
        · by_cases h2 : m = setBit t i false
          · subst h2
            have hSt : setBit (setBit t i false) i true = t := by
              funext j; by_cases hji : j = i
              · rw [hji, setBit_self, hti]
              · rw [setBit_ne _ i j true hji, setBit_ne _ i j false hji]
            have hNeB : (setBit t i false == t) = false := by
              cases h : (setBit t i false == t) with | false => rfl | true => exact absurd (eq_of_beq h).symm hNe
            rw [hSt, hNeB]; cases q (setBit t i false) <;> simp [polyMonomial, polyZero]
          · have hStNe : (t == setBit m i true) = false := by
              cases h : (t == setBit m i true) with
              | false => rfl
              | true =>
                have heq := eq_of_beq h
                cases hmi : m i with
                | true =>
                  apply absurd _ h1; funext j; by_cases hji : j = i
                  · rw [hji, hmi, hti]
                  · have := congrFun heq j; rw [setBit_ne _ i j true hji] at this; exact this.symm
                | false =>
                  apply absurd _ h2; funext j; by_cases hji : j = i
                  · rw [hji, hmi, setBit_self]
                  · have := congrFun heq j; rw [setBit_ne _ i j true hji] at this; rw [setBit_ne _ i j false hji]; exact this.symm
            have h1f : (m == t) = false := by cases h : (m == t) with | false => rfl | true => exact absurd (eq_of_beq h) h1
            have h2f : (m == setBit t i false) = false := by cases h : (m == setBit t i false) with | false => rfl | true => exact absurd (eq_of_beq h) h2
            rw [h1f, h2f]; cases q m <;> simp [polyMonomial, polyZero, hStNe]
      rw [List.map_congr_left hPt, listXor_xor_map, listXor_allBitVecs_eq_single, listXor_allBitVecs_eq_single]
  rw [hSplit p, polyEval_listPolyAdd, List.map_map]
  have hRHS : (a i && polyEval p a) = listXor ((allBitVecs n).map (fun m => a i && (p m && maskSubBool m a))) := by
    rw [listXor_and_left]; rfl
  rw [hRHS]; congr 1
  apply List.map_congr_left; intro m _
  simp only [Function.comp_apply]
  cases hpm : p m with
  | false => simp [polyEval_zero]
  | true =>
    simp only [↓reduceIte, polyEval_monomial, Bool.true_and]
    have hOr : setBit m i true = orVec (setBit (zeroVec n) i true) m := by
      funext j; by_cases hji : j = i
      · rw [hji, setBit_self]; simp [orVec, setBit_self]
      · rw [setBit_ne m i j true hji]; simp [orVec, setBit_ne _ i j true hji, zeroVec]
    rw [hOr, maskSubBool_orVec_left]
    have hVar : maskSubBool (setBit (zeroVec n) i true) a = a i := by
      rw [← polyEval_monomial, ← polyEval_var i a]; rfl
    rw [hVar]

theorem polyMulVar_eq_polyMul_var {n : Nat} (i : Fin n) (p : PolyF2 n) :
    polyMulVar i p = polyMul (polyVar i) p :=
  polyEval_inj (fun a => by rw [polyEval_mulVar, polyEval_mul, polyEval_var])

theorem polyDegLe_polyMul {n : Nat} {p q : PolyF2 n} {d1 d2 : Nat}
    (hp : polyDegLe p d1) (hq : polyDegLe q d2) :
    polyDegLe (polyMul p q) (d1 + d2) := by
  rw [poly_eq_sum_monomials p, polyMul_listPolyAdd_left, List.map_map]
  refine polyDegLe_listPolyAdd _ (d1 + d2) (fun r hr => ?_)
  simp only [List.mem_map, Function.comp_apply] at hr
  rcases hr with ⟨m1, _, rfl⟩
  cases hpm1 : p m1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, polyMul_zero_left]; exact polyDegLe_zero _
  | true =>
    simp only [↓reduceIte]
    rw [poly_eq_sum_monomials q, polyMul_listPolyAdd_right, List.map_map]
    refine polyDegLe_listPolyAdd _ (d1 + d2) (fun s hs => ?_)
    simp only [List.mem_map, Function.comp_apply] at hs
    rcases hs with ⟨m2, _, rfl⟩
    cases hqm2 : q m2 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, polyMul_zero_right]; exact polyDegLe_zero _
    | true =>
      simp only [↓reduceIte, polyMul_monomial]
      exact polyDegLe_monomial (orVec m1 m2) (Nat.le_trans (maskWeight_orVec_le m1 m2) (Nat.add_le_add (hp m1 hpm1) (hq m2 hqm2)))

/-- **EXACT POLYNOMIAL CALCULUS OVER `𝔽_2` (`PCDeriv Φ D p`):**
    Inductive derivability of `p = 0` from polynomial axioms `Φ` at maximum degree `≤ D`
    in `𝔽_2[x_1, ..., x_n] / ⟨x_i^2 - x_i⟩`! -/
inductive PCDeriv {n : Nat} (Φ : List (PolyF2 n)) (D : Nat) : PolyF2 n → Prop where
  | zeroStep : PCDeriv Φ D polyZero
  | axiomStep {p : PolyF2 n} (hMem : p ∈ Φ) (hDeg : polyDegLe p D) : PCDeriv Φ D p
  | addStep {p q : PolyF2 n} (hp : PCDeriv Φ D p) (hq : PCDeriv Φ D q) : PCDeriv Φ D (polyAdd p q)
  | mulVarStep (i : Fin n) {p : PolyF2 n} (hp : PCDeriv Φ D p) (hDeg : polyDegLe (polyMulVar i p) D) :
      PCDeriv Φ D (polyMulVar i p)

theorem pcDeriv_degLe {n : Nat} {Φ : List (PolyF2 n)} {D : Nat} {p : PolyF2 n}
    (h : PCDeriv Φ D p) : polyDegLe p D := by
  induction h with
  | zeroStep => exact polyDegLe_zero D
  | axiomStep _ hDeg => exact hDeg
  | addStep _ _ ih1 ih2 => exact polyDegLe_add ih1 ih2
  | mulVarStep _ _ hDeg _ => exact hDeg

theorem pcDeriv_listPolyAdd {n : Nat} {Φ : List (PolyF2 n)} {D : Nat} (ps : List (PolyF2 n))
    (hAll : ∀ p ∈ ps, PCDeriv Φ D p) : PCDeriv Φ D (listPolyAdd ps) := by
  induction ps with
  | nil => exact .zeroStep
  | cons p rest ih =>
    exact .addStep (hAll p (List.Mem.head _)) (ih (fun q hq => hAll q (List.Mem.tail _ hq)))

/-- Multiplying ANY derived polynomial `p` (`deg p ≤ dp`) by a monomial `x_m` (`|m| ≤ dm`)
    stays inside `PCDeriv Φ D` whenever `dp + dm ≤ D`! -/
theorem pcDeriv_mul_monomial {n : Nat} {Φ : List (PolyF2 n)} {D dp : Nat}
    {p : PolyF2 n} (hp : PCDeriv Φ D p) (hdp : polyDegLe p dp) :
    ∀ (m : BitVecN n), dp + maskWeight m ≤ D → PCDeriv Φ D (polyMul (polyMonomial m) p) := by
  intro m
  have hRec : ∀ (k : Nat) (m : BitVecN n), maskWeight m = k → dp + k ≤ D →
      PCDeriv Φ D (polyMul (polyMonomial m) p) := by
    intro k; induction k with
    | zero =>
      intro m hm0 _
      have hmZ : m = zeroVec n := by
        have hAux : ∀ {r : Nat} (v : BitVecN r), maskWeight v = 0 → v = zeroVec r := by
          intro r; induction r with
          | zero => intro v _; funext i; exact Fin.elim0 i
          | succ r ih =>
            intro v hv; simp only [maskWeight] at hv
            have h0 : v 0 = false := by cases h : v 0 with | false => rfl | true => rw [h] at hv; simp at hv
            have htl := ih (fun j => v j.succ) (by rw [h0] at hv; simp at hv; exact hv)
            funext i; refine Fin.cases h0 (fun j => congrFun htl j) i
        exact hAux m hm0
      rw [hmZ]; change PCDeriv Φ D (polyMul polyOne p); rw [polyMul_one_left]; exact hp
    | succ k ih =>
      intro m hmk hSum
      have hEx : ∃ i : Fin n, m i = true := by
        apply Classical.byContradiction; intro hno
        have hAllF : ∀ i, m i = false := fun i => by cases h : m i with | false => rfl | true => exact absurd ⟨i, h⟩ hno
        have hmZ : m = zeroVec n := funext hAllF
        rw [hmZ, maskWeight_zero] at hmk; omega
      rcases hEx with ⟨i, hi⟩
      let m' := setBit m i false
      have hm'Wt : maskWeight m' = k := by
        change maskWeight (setBit m i false) = k
        have := maskWeight_setBit_false_lt m i hi; omega
      have hPrev := ih m' hm'Wt (by omega)
      have hDegPrev : polyDegLe (polyMul (polyMonomial m') p) (dp + k) := by
        have h := polyDegLe_polyMul (polyDegLe_monomial m' (by omega : maskWeight m' ≤ k)) hdp
        rwa [Nat.add_comm] at h
      have hStep := PCDeriv.mulVarStep i hPrev (polyDegLe_mono (polyDegLe_mulVar i hDegPrev) (by omega))
      have hEq : polyMulVar i (polyMul (polyMonomial m') p) = polyMul (polyMonomial m) p := by
        rw [polyMulVar_eq_polyMul_var, ← polyMul_assoc]; simp only [polyVar, polyMul_monomial]
        congr 2; funext j; dsimp only [m']; by_cases hji : j = i
        · rw [hji, orVec, setBit_self, Bool.true_or, hi]
        · rw [orVec, setBit_ne _ i j true hji, zeroVec, Bool.false_or, setBit_ne _ i j false hji]
      rwa [hEq] at hStep
  intro hle; exact hRec (maskWeight m) m rfl hle

/-- **DERIVED PC POLYNOMIAL MULTIPLICATION RULE (`pcDeriv_mul_poly`):**
    If `p` (`deg ≤ dp`) is derived in `PC_D(Φ)` and `q` has `deg ≤ dq` with `dp + dq ≤ D`,
    then `p · q` is derived in `PC_D(Φ)`! -/
theorem pcDeriv_mul_poly {n : Nat} {Φ : List (PolyF2 n)} {D dp dq : Nat}
    {p q : PolyF2 n} (hp : PCDeriv Φ D p) (hdp : polyDegLe p dp) (hdq : polyDegLe q dq)
    (hSum : dp + dq ≤ D) : PCDeriv Φ D (polyMul q p) := by
  rw [poly_eq_sum_monomials q, polyMul_listPolyAdd_left, List.map_map]
  refine pcDeriv_listPolyAdd _ (fun r hr => ?_)
  simp only [List.mem_map, Function.comp_apply] at hr; rcases hr with ⟨m, _, rfl⟩
  cases hqm : q m with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, polyMul_zero_left]; exact .zeroStep
  | true =>
    simp only [↓reduceIte]
    exact pcDeriv_mul_monomial hp hdp m (Nat.le_trans (Nat.add_le_add_left (hdq m hqm) dp) hSum)

def boolLitPoly {n : Nat} (lit : BoolLit n) : PolyF2 n :=
  if lit.2 then polyAdd polyOne (polyVar lit.1) else polyVar lit.1

def boolClausePoly {n : Nat} : BoolClause n → PolyF2 n
  | [] => polyOne
  | lit :: rest => polyMul (boolLitPoly lit) (boolClausePoly rest)

def cnfPolys {n : Nat} (Φ : List (BoolClause n)) : List (PolyF2 n) :=
  Φ.map boolClausePoly

theorem polyEval_boolLitPoly {n : Nat} (lit : BoolLit n) (a : BitVecN n) :
    polyEval (boolLitPoly lit) a = !(a lit.1 == lit.2) := by
  simp only [boolLitPoly]
  cases lit.2 with
  | true => simp only [↓reduceIte, polyEval_add, polyEval_one, polyEval_var]; cases a lit.1 <;> rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte, polyEval_var]; cases a lit.1 <;> rfl

theorem polyEval_boolClausePoly {n : Nat} (C : BoolClause n) (a : BitVecN n) :
    polyEval (boolClausePoly C) a = !(evalBoolClause C a) := by
  induction C with
  | nil => simp [boolClausePoly, evalBoolClause, polyEval_one]
  | cons lit rest ih =>
    simp only [boolClausePoly, evalBoolClause, List.any_cons, polyEval_mul, polyEval_boolLitPoly, ih]
    cases (a lit.1 == lit.2) <;> cases evalBoolClause rest a <;> rfl

theorem polyDegLe_boolClausePoly {n : Nat} (C : BoolClause n) :
    polyDegLe (boolClausePoly C) C.length := by
  induction C with
  | nil => exact polyDegLe_one 0
  | cons lit rest ih =>
    simp only [boolClausePoly, List.length_cons]
    have hLit : polyDegLe (boolLitPoly lit) 1 := by
      have hVar : polyDegLe (polyVar lit.1) 1 :=
        polyDegLe_monomial _ (by have := maskWeight_setBit_true_le (zeroVec n) lit.1; rw [maskWeight_zero] at this; exact this)
      simp only [boolLitPoly]; cases lit.2 with
      | true => exact polyDegLe_add (polyDegLe_one 1) hVar
      | false => exact hVar
    have h := polyDegLe_polyMul hLit ih
    rwa [Nat.add_comm] at h

/-- Exact falsifying polynomial of any Boolean function `F : BitVecN n → Bool`:
    `polyEval (falsPoly F) x = !(F x)` (`true` iff `x` falsifies `F`). -/
def falsPoly {n : Nat} (F : BitVecN n → Bool) : PolyF2 n :=
  polyMobius (fun x => !(F x))

theorem polyEval_falsPoly {n : Nat} (F : BitVecN n → Bool) (x : BitVecN n) :
    polyEval (falsPoly F) x = !(F x) :=
  polyEval_polyMobius (fun y => !(F y)) x

/-- `𝔽_2`-linear combination of a list of polynomials `U` with coefficient bitvector `c`. -/
def polyLinComb {n : Nat} (U : List (PolyF2 n)) (c : BitVecN U.length) : PolyF2 n :=
  listPolyAdd ((List.finRange U.length).map (fun i => if c i then U.get i else polyZero))

theorem polyLinComb_zero {n : Nat} (U : List (PolyF2 n)) :
    polyLinComb U (zeroVec U.length) = polyZero := by
  unfold polyLinComb
  have hEq : (List.finRange U.length).map (fun i => if zeroVec U.length i then U.get i else polyZero) =
             (List.finRange U.length).map (fun _ => polyZero) := by
    apply List.map_congr_left; intro i _; simp [zeroVec]
  rw [hEq]
  have hZero : ∀ xs : List (Fin U.length), listPolyAdd (xs.map (fun _ => (polyZero : PolyF2 n))) = polyZero := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, listPolyAdd, ih, polyAdd_zero_left]
  exact hZero (List.finRange U.length)

theorem polyLinComb_xor {n : Nat} (U : List (PolyF2 n)) (c1 c2 : BitVecN U.length) :
    polyLinComb U (xorVec c1 c2) = polyAdd (polyLinComb U c1) (polyLinComb U c2) := by
  unfold polyLinComb
  have hPt : ∀ i : Fin U.length,
      (if xorVec c1 c2 i then U.get i else polyZero) =
      polyAdd (if c1 i then U.get i else polyZero) (if c2 i then U.get i else polyZero) := by
    intro i
    have aux : ∀ (a b : Bool) (p : PolyF2 n),
        (if xor a b then p else polyZero) = polyAdd (if a then p else polyZero) (if b then p else polyZero) := by
      intro a b p; cases a <;> cases b <;> simp [polyAdd_zero_left, polyAdd_zero_right, polyAdd_self]
    exact aux (c1 i) (c2 i) (U.get i)
  have hAux : ∀ xs : List (Fin U.length),
      listPolyAdd (xs.map (fun i => if xorVec c1 c2 i then U.get i else polyZero)) =
      polyAdd (listPolyAdd (xs.map (fun i => if c1 i then U.get i else polyZero)))
              (listPolyAdd (xs.map (fun i => if c2 i then U.get i else polyZero))) := by
    intro xs; induction xs with
    | nil => simp [listPolyAdd, polyAdd_zero_left]
    | cons i rest ih =>
      simp only [List.map_cons, listPolyAdd, hPt i, ih]
      apply polyEval_inj; intro x
      simp only [polyEval_add]
      cases polyEval (if c1 i then U.get i else polyZero) x <;>
      cases polyEval (if c2 i then U.get i else polyZero) x <;>
      cases polyEval (listPolyAdd (rest.map (fun j => if c1 j then U.get j else polyZero))) x <;>
      cases polyEval (listPolyAdd (rest.map (fun j => if c2 j then U.get j else polyZero))) x <;> rfl
  exact hAux (List.finRange U.length)

theorem polyDegLe_polyLinComb {n : Nat} {d : Nat} (U : List (PolyF2 n)) (c : BitVecN U.length)
    (hAll : ∀ u ∈ U, polyDegLe u d) : polyDegLe (polyLinComb U c) d := by
  unfold polyLinComb
  refine polyDegLe_listPolyAdd _ d (fun p hp => ?_)
  simp only [List.mem_map] at hp; rcases hp with ⟨i, _, rfl⟩
  cases c i with
  | false => exact polyDegLe_zero d
  | true => exact hAll (U.get i) (List.get_mem U i)

theorem polyMul_polyLinComb_left {n : Nat} (U : List (PolyF2 n)) (c : BitVecN U.length) (q : PolyF2 n) :
    polyMul (polyLinComb U c) q =
    listPolyAdd ((List.finRange U.length).map (fun i => if c i then polyMul (U.get i) q else polyZero)) := by
  unfold polyLinComb
  rw [polyMul_listPolyAdd_left, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  simp only [Function.comp_apply]
  cases c i with
  | false => exact polyMul_zero_left q
  | true => rfl

/-- `p` lies in the `𝔽_2`-span of `B`. -/
def InPolySpan {n : Nat} (B : List (PolyF2 n)) (p : PolyF2 n) : Prop :=
  ∃ w : BitVecN B.length, p = polyLinComb B w

theorem inPolySpan_zero {n : Nat} (B : List (PolyF2 n)) : InPolySpan B polyZero :=
  ⟨zeroVec B.length, (polyLinComb_zero B).symm⟩

theorem inPolySpan_add {n : Nat} {B : List (PolyF2 n)} {p q : PolyF2 n}
    (hp : InPolySpan B p) (hq : InPolySpan B q) : InPolySpan B (polyAdd p q) := by
  rcases hp with ⟨w1, rfl⟩; rcases hq with ⟨w2, rfl⟩
  exact ⟨xorVec w1 w2, (polyLinComb_xor B w1 w2).symm⟩

theorem inPolySpan_listPolyAdd {n : Nat} {B : List (PolyF2 n)} (ps : List (PolyF2 n))
    (hAll : ∀ p ∈ ps, InPolySpan B p) : InPolySpan B (listPolyAdd ps) := by
  induction ps with
  | nil => exact inPolySpan_zero B
  | cons p rest ih =>
    exact inPolySpan_add (hAll p (List.Mem.head _)) (ih (fun q hq => hAll q (List.Mem.tail _ hq)))

/-- `U` is `𝔽_2`-linearly independent modulo `PCDeriv Φ D`. -/
def PolyLinIndepMod {n : Nat} (Φ : List (PolyF2 n)) (D : Nat) (U : List (PolyF2 n)) : Prop :=
  ∀ c : BitVecN U.length, c ≠ zeroVec U.length → ¬ PCDeriv Φ D (polyLinComb U c)

/-- One step of an unrestricted 2-premise semantic proof DAG over Boolean
    functions `F : BitVecN n → Bool` (subsumes arbitrary-depth, arbitrary-forgetting
    `DagResXor` and bounded-top-fan-in mixed bipolar depth-3 systems). -/
inductive SemanticDagStep {n : Nat} (Φ : List (PolyF2 n))
    (lines : List (BitVecN n → Bool)) (k : Nat) (F : BitVecN n → Bool) : Prop where
  | axiomStep (f : PolyF2 n) (hf : f ∈ Φ)
      (hSound : ∀ x : BitVecN n, F x = false → polyEval f x = true) :
      SemanticDagStep Φ lines k F
  | inferStep (i j : Fin lines.length) (hi : i.val < k) (hj : j.val < k)
      (hSound : ∀ x : BitVecN n, lines.get i x = true → lines.get j x = true → F x = true) :
      SemanticDagStep Φ lines k F

/-- Unrestricted semantic DAG refutation of polynomial system `Φ` (ZERO depth,
    forgetting, or regularity constraints). -/
structure SemanticDagProof {n : Nat} (Φ : List (PolyF2 n)) where
  lines : List (BitVecN n → Bool)
  nonempty : 0 < lines.length
  valid : ∀ k : Fin lines.length, SemanticDagStep Φ lines k.val (lines.get k)
  final_false : ∀ x : BitVecN n, lines.get ⟨lines.length - 1, by omega⟩ x = false

def SemanticDagProof.size {n : Nat} {Φ : List (PolyF2 n)} (pf : SemanticDagProof Φ) : Nat :=
  pf.lines.length

/-- **EXACT THREE-TERM RING IDENTITY (`common_multiplier_step_identity`):**
    In `𝔽_2[x]/⟨x_i²-x_i⟩`, for ANY `M, Pa, Pb, Pc`:
    `M·Pc = Pc·(M·Pa) + (Pc·(1+Pa))·(M·Pb) + M·Pc·(1+Pa)·(1+Pb)`! -/
theorem common_multiplier_step_identity {n : Nat} (M Pa Pb Pc : PolyF2 n) :
    polyMul M Pc =
    polyAdd (polyAdd (polyMul Pc (polyMul M Pa))
                     (polyMul (polyMul Pc (polyAdd polyOne Pa)) (polyMul M Pb)))
            (polyMul M (polyMul Pc (polyMul (polyAdd polyOne Pa) (polyAdd polyOne Pb)))) := by
  apply polyEval_inj; intro x
  simp only [polyEval_add, polyEval_mul, polyEval_one]
  cases polyEval M x <;> cases polyEval Pa x <;> cases polyEval Pb x <;> cases polyEval Pc x <;> rfl

/-- **Extension-variable-free common-multiplier DAG collapse** (following Braun 2026 / Pang 2026):
    Given ANY unrestricted `SemanticDagProof Φ` (of arbitrary depth and arbitrary forgetting!),
    ANY low-degree polynomial proxies `P : Fin pf.lines.length → PolyF2 n` (`deg(P k) ≤ δ`),
    and ANY multiplier `M` (`deg(M) ≤ D_M`) that annihilates every proxy error
    `E_k := P k + falsPoly (lines[k])` (`M · E_k = 0`), the ENTIRE proof DAG collapses
    in ONE shot (ZERO degree accumulation across depth!) to `PCDeriv Φ D M` whenever
    `D_M + 3 * δ ≤ D` and `D_M + δ + w ≤ D`! -/
theorem common_multiplier_dag_collapse {n : Nat} {Φ : List (PolyF2 n)} {w D_M δ D : Nat}
    (hAxiomDeg : ∀ f ∈ Φ, polyDegLe f w)
    (hD3 : D_M + 3 * δ ≤ D)
    (hDw : D_M + δ + w ≤ D)
    (pf : SemanticDagProof Φ)
    (P : Fin pf.lines.length → PolyF2 n)
    (hDegP : ∀ k, polyDegLe (P k) δ)
    (M : PolyF2 n)
    (hDegM : polyDegLe M D_M)
    (hAnn : ∀ k : Fin pf.lines.length,
      polyMul M (polyAdd (P k) (falsPoly (pf.lines.get k))) = polyZero) :
    PCDeriv Φ D M := by
  have hAnnPt : ∀ (k : Fin pf.lines.length) (x : BitVecN n),
      polyEval M x = true → polyEval (P k) x = !(pf.lines.get k x) := by
    intro k x hMx
    have h0 := congrFun (congrArg polyEval (hAnn k)) x
    simp only [polyEval_mul, polyEval_add, polyEval_falsPoly, polyEval_zero, hMx, Bool.true_and] at h0
    cases h1 : polyEval (P k) x <;> cases h2 : pf.lines.get k x <;> simp_all
  have hIndB : ∀ (B : Nat) (k : Nat) (hkB : k < B) (hk : k < pf.lines.length),
      PCDeriv Φ D (polyMul M (P ⟨k, hk⟩)) := by
    intro B; induction B with
    | zero => intro k hkB; omega
    | succ B ih =>
      intro k hkB hk
      let fk : Fin pf.lines.length := ⟨k, hk⟩
      have hStep := pf.valid fk
      cases hStep with
      | axiomStep f hf hSound =>
        have hEq : polyMul M (P fk) = polyMul (polyMul M (P fk)) f := by
          apply polyEval_inj; intro x
          simp only [polyEval_mul]
          cases hMx : polyEval M x with
          | false => simp
          | true =>
            have hP := hAnnPt fk x hMx
            cases hFx : pf.lines.get fk x with
            | true => simp [hP, hFx]
            | false =>
              have hfx := hSound x hFx
              simp [hP, hFx, hfx]
        rw [hEq]
        have hfDer : PCDeriv Φ D f :=
          .axiomStep hf (polyDegLe_mono (hAxiomDeg f hf) (by omega))
        exact pcDeriv_mul_poly hfDer (hAxiomDeg f hf) (polyDegLe_polyMul hDegM (hDegP fk)) (by omega)
      | inferStep i j hi hj hSound =>
        have hfkVal : fk.val = k := rfl
        have hDerI : PCDeriv Φ D (polyMul M (P i)) := ih i.val (by omega) i.isLt
        have hDerJ : PCDeriv Φ D (polyMul M (P j)) := ih j.val (by omega) j.isLt
        have hErrZero : polyMul M (polyMul (P fk) (polyMul (polyAdd polyOne (P i)) (polyAdd polyOne (P j)))) = polyZero := by
          apply polyEval_inj; intro x
          simp only [polyEval_mul, polyEval_add, polyEval_one, polyEval_zero]
          cases hMx : polyEval M x with
          | false => simp
          | true =>
            have hPi := hAnnPt i x hMx
            have hPj := hAnnPt j x hMx
            have hPk := hAnnPt fk x hMx
            cases hFi : pf.lines.get i x with
            | false => simp [hPi, hFi]
            | true =>
              cases hFj : pf.lines.get j x with
              | false => simp [hPj, hFj]
              | true =>
                have hFk := hSound x hFi hFj
                simp [hPk, hFk]
        rw [common_multiplier_step_identity M (P i) (P j) (P fk), hErrZero, polyAdd_zero_right]
        have hTerm1 : PCDeriv Φ D (polyMul (P fk) (polyMul M (P i))) :=
          pcDeriv_mul_poly hDerI (polyDegLe_polyMul hDegM (hDegP i)) (hDegP fk) (by omega)
        have hDeg1Pi : polyDegLe (polyAdd polyOne (P i)) δ :=
          polyDegLe_add (polyDegLe_one δ) (hDegP i)
        have hDegMult2 : polyDegLe (polyMul (P fk) (polyAdd polyOne (P i))) (δ + δ) :=
          polyDegLe_polyMul (hDegP fk) hDeg1Pi
        have hTerm2 : PCDeriv Φ D (polyMul (polyMul (P fk) (polyAdd polyOne (P i))) (polyMul M (P j))) :=
          pcDeriv_mul_poly hDerJ (polyDegLe_polyMul hDegM (hDegP j)) hDegMult2 (by omega)
        exact .addStep hTerm1 hTerm2
  have hNonempty := pf.nonempty
  let kLast : Fin pf.lines.length := ⟨pf.lines.length - 1, by omega⟩
  have hLastDer : PCDeriv Φ D (polyMul M (P kLast)) := hIndB pf.lines.length kLast.val kLast.isLt kLast.isLt
  have hEqM : M = polyMul M (P kLast) := by
    apply polyEval_inj; intro x
    simp only [polyEval_mul]
    cases hMx : polyEval M x with
    | false => rfl
    | true =>
      have hP := hAnnPt kLast x hMx
      have hF : pf.lines.get kLast x = false := pf.final_false x
      rw [hP, hF]; rfl
  rwa [hEqM]

theorem list_length_filter_add_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem list_nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p x with
    | false => exact ih h.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hMem => h.1 (List.mem_filter.mp hMem).1, ih h.2⟩

/-- Pure-`Nat` Pigeonhole Principle on any `Nodup` list `xs` (`m < xs.length`). -/
theorem pigeonhole_nat_lt {α : Type} :
    ∀ (m : Nat) (xs : List α) (f : α → Nat),
      xs.Nodup → m < xs.length → (∀ x ∈ xs, f x < m) →
      ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ f x = f y
  | 0, xs, f, _, hLen, hLt => by
    cases xs with
    | nil => simp at hLen
    | cons x _ => have := hLt x (List.Mem.head _); omega
  | m + 1, xs, f, hNd, hLen, hLt => by
    let hi := xs.filter (fun x => f x == m)
    let lo := xs.filter (fun x => !(f x == m))
    have hSum : hi.length + lo.length = xs.length :=
      list_length_filter_add_not (fun x => f x == m) xs
    by_cases hHi : 2 ≤ hi.length
    · have hHiNd : hi.Nodup := list_nodup_filter _ hNd
      cases hEqHi : hi with
      | nil => rw [hEqHi] at hHi; simp at hHi
      | cons x rest =>
        cases hEqRest : rest with
        | nil => rw [hEqHi, hEqRest] at hHi; simp at hHi
        | cons y tail =>
          rw [hEqHi, hEqRest, List.nodup_cons] at hHiNd
          have hxy : x ≠ y := fun h => hHiNd.1 (h ▸ List.Mem.head _)
          have hxMem : x ∈ hi := by rw [hEqHi]; exact List.Mem.head _
          have hyMem : y ∈ hi := by rw [hEqHi, hEqRest]; exact List.Mem.tail _ (List.Mem.head _)
          have hxF := List.mem_filter.mp hxMem
          have hyF := List.mem_filter.mp hyMem
          exact ⟨x, hxF.1, y, hyF.1, hxy, (eq_of_beq hxF.2).trans (eq_of_beq hyF.2).symm⟩
    · have hLoLen : m < lo.length := by omega
      have hLoNd : lo.Nodup := list_nodup_filter _ hNd
      have hLoLt : ∀ x ∈ lo, f x < m := by
        intro x hx
        have hF := List.mem_filter.mp hx
        have hLtS := hLt x hF.1
        have hNe : f x ≠ m := by
          intro heq; rw [heq, beq_self_eq_true] at hF; simp at hF
        omega
      rcases pigeonhole_nat_lt m lo f hLoNd hLoLen hLoLt with ⟨x, hx, y, hy, hxy, hEq⟩
      exact ⟨x, (List.mem_filter.mp hx).1, y, (List.mem_filter.mp hy).1, hxy, hEq⟩

theorem list_nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hMem => ?_, list_nodup_map_of_inj hf h.2⟩
    simp only [List.mem_map] at hMem
    rcases hMem with ⟨y, hy, heq⟩
    exact h.1 (hf y x heq ▸ hy)

theorem allBitVecs_nodup : ∀ (n : Nat), (allBitVecs n).Nodup
  | 0 => by simp [allBitVecs]
  | n + 1 => by
    have ih := allBitVecs_nodup n
    simp only [allBitVecs]
    have hInj : ∀ (b : Bool) (u v : BitVecN n), consBit b u = consBit b v → u = v := by
      intro b u v h; funext j; exact congrFun h j.succ
    have hNdF : ((allBitVecs n).map (consBit false)).Nodup := list_nodup_map_of_inj (hInj false) ih
    have hNdT : ((allBitVecs n).map (consBit true)).Nodup := list_nodup_map_of_inj (hInj true) ih
    rw [List.nodup_append]
    refine ⟨hNdF, hNdT, fun a ha b hb heq => ?_⟩
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨u, _, rfl⟩; rcases hb with ⟨v, _, rfl⟩
    have h0 := congrFun heq 0
    simp [consBit] at h0

/-- Exact bijection `BitVecN k → Nat` into `[0, 2^k)`. -/
def bitVecToNat : ∀ {k : Nat}, BitVecN k → Nat
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * bitVecToNat (fun j => v j.succ)

theorem bitVecToNat_lt : ∀ {k : Nat} (v : BitVecN k), bitVecToNat v < 2 ^ k
  | 0, _ => by simp [bitVecToNat]
  | k + 1, v => by
    simp only [bitVecToNat, Nat.pow_succ]
    have ih := bitVecToNat_lt (fun j : Fin k => v j.succ)
    cases v 0 <;> simp <;> omega

theorem bitVecToNat_inj : ∀ {k : Nat} {u v : BitVecN k},
    bitVecToNat u = bitVecToNat v → u = v
  | 0, _, _, _ => funext (fun i => Fin.elim0 i)
  | k + 1, u, v, h => by
    simp only [bitVecToNat] at h
    have h0 : u 0 = v 0 := by cases hu : u 0 <;> cases hv : v 0 <;> simp_all <;> omega
    have hTl : bitVecToNat (fun j : Fin k => u j.succ) = bitVecToNat (fun j : Fin k => v j.succ) := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp_all <;> omega
    have hEqTl := bitVecToNat_inj hTl
    funext i; refine Fin.cases h0 (fun j => congrFun hEqTl j) i

/-- Pack a list of bounded naturals `f i < 2 ^ (rs[i])` injectively into `< 2 ^ (listSum id rs)`. -/
def packPow2 : ∀ (rs : List Nat), (Fin rs.length → Nat) → Nat
  | [], _ => 0
  | r :: rest, f => f ⟨0, Nat.zero_lt_succ _⟩ + 2 ^ r * packPow2 rest (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem packPow2_lt : ∀ (rs : List Nat) (f : Fin rs.length → Nat),
    (∀ i : Fin rs.length, f i < 2 ^ (rs.get i)) →
    packPow2 rs f < 2 ^ (listSum id rs)
  | [], _, _ => by simp [packPow2, listSum]
  | r :: rest, f, hLt => by
    simp only [packPow2, listSum, id_eq, Nat.pow_add]
    have h0 : f ⟨0, Nat.zero_lt_succ _⟩ < 2 ^ r := hLt ⟨0, Nat.zero_lt_succ _⟩
    have hRest : packPow2 rest (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) < 2 ^ listSum id rest :=
      packPow2_lt rest _ (fun i => hLt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hPos : 0 < 2 ^ r := pow_pos_of_pos (by omega)
    have hMul : 2 ^ r * (packPow2 rest (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) + 1) ≤
                2 ^ r * 2 ^ listSum id rest := Nat.mul_le_mul_left _ hRest
    rw [Nat.mul_add, Nat.mul_one] at hMul
    omega

theorem packPow2_inj : ∀ (rs : List Nat) (f g : Fin rs.length → Nat),
    (∀ i, f i < 2 ^ (rs.get i)) →
    (∀ i, g i < 2 ^ (rs.get i)) →
    packPow2 rs f = packPow2 rs g →
    ∀ i : Fin rs.length, f i = g i
  | [], _, _, _, _, _, i => Fin.elim0 i
  | r :: rest, f, g, hf, hg, hEq, i => by
    simp only [packPow2] at hEq
    have hf0 : f ⟨0, Nat.zero_lt_succ _⟩ < 2 ^ r := hf ⟨0, Nat.zero_lt_succ _⟩
    have hg0 : g ⟨0, Nat.zero_lt_succ _⟩ < 2 ^ r := hg ⟨0, Nat.zero_lt_succ _⟩
    have hPos : 0 < 2 ^ r := pow_pos_of_pos (by omega)
    have hMod : f ⟨0, Nat.zero_lt_succ _⟩ = g ⟨0, Nat.zero_lt_succ _⟩ := by
      have h1 := congrArg (· % 2 ^ r) hEq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at h1
      exact h1
    have hDiv : packPow2 rest (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
                packPow2 rest (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
      have h2 : 2 ^ r * packPow2 rest (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
                2 ^ r * packPow2 rest (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by omega
      exact Nat.eq_of_mul_eq_mul_left hPos h2
    have hRec := packPow2_inj rest _ _
      (fun j => hf ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => hg ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) hDiv
    refine Fin.cases hMod (fun j => hRec j) i

/-- **SIMULTANEOUS KERNEL INTERSECTION (`common_multiplier_exists_of_rank_sum_lt`):**
    Given ANY list `U` of degree-`≤ D_M` polynomials linearly independent modulo `PCDeriv Φ D`,
    and ANY list of target polynomials `Es` with spanning sets `Bs` of total rank
    `∑_s |Bs[s]| < |U|`, there exists a common multiplier `M` (`deg(M) ≤ D_M`) such that
    `¬ PCDeriv Φ D M` AND `M · Es[s] = 0` for EVERY `s` simultaneously! -/
theorem common_multiplier_exists_of_rank_sum_lt {n : Nat} {Φ : List (PolyF2 n)} {D D_M : Nat}
    (U : List (PolyF2 n))
    (hDegU : ∀ u ∈ U, polyDegLe u D_M)
    (hIndep : PolyLinIndepMod Φ D U)
    (Es : List (PolyF2 n))
    (Bs : Fin Es.length → List (PolyF2 n))
    (hSpan : ∀ (s : Fin Es.length) (u : PolyF2 n), u ∈ U → InPolySpan (Bs s) (polyMul u (Es.get s)))
    (hRankLt : listSum (fun s => (Bs s).length) (List.finRange Es.length) < U.length) :
    ∃ M : PolyF2 n, polyDegLe M D_M ∧ ¬ PCDeriv Φ D M ∧
      ∀ s : Fin Es.length, polyMul M (Es.get s) = polyZero := by
  -- For every c and s, (polyLinComb U c) · Es[s] lies in span(Bs s)
  have hAllSpan : ∀ (c : BitVecN U.length) (s : Fin Es.length),
      InPolySpan (Bs s) (polyMul (polyLinComb U c) (Es.get s)) := by
    intro c s
    rw [polyMul_polyLinComb_left]
    refine inPolySpan_listPolyAdd _ (fun p hp => ?_)
    simp only [List.mem_map] at hp; rcases hp with ⟨i, _, rfl⟩
    cases c i with
    | false => exact inPolySpan_zero (Bs s)
    | true => exact hSpan s (U.get i) (List.get_mem U i)
  let rs : List Nat := (List.finRange Es.length).map (fun s => (Bs s).length)
  have hRsLen : rs.length = Es.length := by simp [rs]
  have hRsGet : ∀ (i : Fin rs.length), rs.get i = (Bs ⟨i.val, by omega⟩).length := by
    intro i; simp [rs]
  have hSumRs : listSum id rs = listSum (fun s => (Bs s).length) (List.finRange Es.length) := by
    have hAux : ∀ xs : List (Fin Es.length),
        listSum id (xs.map (fun s => (Bs s).length)) = listSum (fun s => (Bs s).length) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, listSum, id_eq, ih]
    exact hAux (List.finRange Es.length)
  -- Choose canonical coordinate vector w(c, s) for each (c, s)
  let wChoice : BitVecN U.length → (s : Fin Es.length) → BitVecN (Bs s).length :=
    fun c s => Classical.choose (hAllSpan c s)
  have hwSpec : ∀ c s, polyMul (polyLinComb U c) (Es.get s) = polyLinComb (Bs s) (wChoice c s) :=
    fun c s => Classical.choose_spec (hAllSpan c s)
  let code : BitVecN U.length → Nat :=
    fun c => packPow2 rs (fun i => bitVecToNat (wChoice c ⟨i.val, by omega⟩))
  have hCodeLt : ∀ c : BitVecN U.length, code c < 2 ^ listSum id rs := by
    intro c; refine packPow2_lt rs _ (fun i => ?_)
    rw [hRsGet i]; exact bitVecToNat_lt _
  have hPowLt : 2 ^ listSum id rs < (allBitVecs U.length).length := by
    rw [allBitVecs_length, hSumRs]
    have hMono : ∀ a b : Nat, a < b → 2 ^ a < 2 ^ b := by
      intro a b hab
      have hRec : ∀ k : Nat, 2 ^ a < 2 ^ (a + 1 + k) := by
        intro k; induction k with
        | zero =>
          simp only [Nat.add_zero, Nat.pow_succ]
          have := pow_pos_of_pos (k := a) (by omega : 0 < 2); omega
        | succ k ih =>
          rw [← Nat.add_assoc, Nat.pow_succ]; omega
      have hEq : b = a + 1 + (b - a - 1) := by omega
      rw [hEq]; exact hRec (b - a - 1)
    exact hMono _ _ hRankLt
  rcases pigeonhole_nat_lt (2 ^ listSum id rs) (allBitVecs U.length) code
      (allBitVecs_nodup U.length) hPowLt (fun c _ => hCodeLt c) with
      ⟨c1, _, c2, _, hcNe, hCodeEq⟩
  have hCoordEq : ∀ s : Fin Es.length, wChoice c1 s = wChoice c2 s := by
    intro s
    have hNat := packPow2_inj rs _ _
      (fun i => by rw [hRsGet i]; exact bitVecToNat_lt _)
      (fun i => by rw [hRsGet i]; exact bitVecToNat_lt _)
      hCodeEq ⟨s.val, by omega⟩
    exact bitVecToNat_inj hNat
  let c := xorVec c1 c2
  have hcNz : c ≠ zeroVec U.length := by
    intro hZ; apply hcNe
    have h1 : xorVec (xorVec c1 c2) c2 = xorVec (zeroVec U.length) c2 := congrArg (fun v => xorVec v c2) hZ
    rw [xorVec_assoc, xorVec_self, xorVec_zero_right, xorVec_zero_left] at h1
    exact h1
  refine ⟨polyLinComb U c, polyDegLe_polyLinComb U c hDegU, hIndep c hcNz, fun s => ?_⟩
  rw [polyLinComb_xor, polyMul_add_left, hwSpec c1 s, hwSpec c2 s, hCoordEq s, polyAdd_self]

/-- **GENERAL COMMON-MULTIPLIER SIZE LOWER BOUND (`common_multiplier_size_lower_bound`):**
    If every line `k` of a `SemanticDagProof Φ` has a degree-`≤ δ` proxy `P k` whose error
    `E_k = P k + falsPoly(lines[k])` has multiplication-map rank `≤ |Bs k|` on `U`, then
    `|U| ≤ ∑_k |Bs k|`! -/
theorem common_multiplier_size_lower_bound {n : Nat} {Φ : List (PolyF2 n)} {w D_M δ D : Nat}
    (hAxiomDeg : ∀ f ∈ Φ, polyDegLe f w)
    (hD3 : D_M + 3 * δ ≤ D)
    (hDw : D_M + δ + w ≤ D)
    (U : List (PolyF2 n))
    (hDegU : ∀ u ∈ U, polyDegLe u D_M)
    (hIndep : PolyLinIndepMod Φ D U)
    (pf : SemanticDagProof Φ)
    (P : Fin pf.lines.length → PolyF2 n)
    (hDegP : ∀ k, polyDegLe (P k) δ)
    (Bs : Fin pf.lines.length → List (PolyF2 n))
    (hSpan : ∀ (k : Fin pf.lines.length) (u : PolyF2 n), u ∈ U →
      InPolySpan (Bs k) (polyMul u (polyAdd (P k) (falsPoly (pf.lines.get k))))) :
    U.length ≤ listSum (fun k => (Bs k).length) (List.finRange pf.lines.length) := by
  apply Classical.byContradiction; intro hNot
  have hLt : listSum (fun k => (Bs k).length) (List.finRange pf.lines.length) < U.length := by omega
  let Es : List (PolyF2 n) :=
    (List.finRange pf.lines.length).map (fun k => polyAdd (P k) (falsPoly (pf.lines.get k)))
  have hEsLen : Es.length = pf.lines.length := by simp [Es]
  have hEsGet : ∀ s : Fin Es.length,
      Es.get s = polyAdd (P ⟨s.val, by omega⟩) (falsPoly (pf.lines.get ⟨s.val, by omega⟩)) := by
    intro s; simp [Es]
  let Bs' : Fin Es.length → List (PolyF2 n) := fun s => Bs ⟨s.val, by omega⟩
  have hSumEq : listSum (fun s => (Bs' s).length) (List.finRange Es.length) =
                listSum (fun k => (Bs k).length) (List.finRange pf.lines.length) := by
    have hAux : ∀ (a b : Nat) (hab : a = b) (f : Fin a → Nat) (g : Fin b → Nat),
        (∀ i : Fin a, f i = g ⟨i.val, by omega⟩) →
        listSum f (List.finRange a) = listSum g (List.finRange b) := by
      intro a b hab; subst hab; intro f g hfg
      exact listSum_eq_of_pointwise f g (List.finRange a) (fun i _ => hfg i)
    exact hAux Es.length pf.lines.length hEsLen _ _ (fun _ => rfl)
  have hSpan' : ∀ (s : Fin Es.length) (u : PolyF2 n), u ∈ U → InPolySpan (Bs' s) (polyMul u (Es.get s)) := by
    intro s u hu; rw [hEsGet s]; exact hSpan ⟨s.val, by omega⟩ u hu
  rcases common_multiplier_exists_of_rank_sum_lt U hDegU hIndep Es Bs' hSpan' (by omega) with
    ⟨M, hDegM, hNotDer, hAnn⟩
  have hAnnK : ∀ k : Fin pf.lines.length,
      polyMul M (polyAdd (P k) (falsPoly (pf.lines.get k))) = polyZero := by
    intro k
    have h := hAnn ⟨k.val, by omega⟩
    rwa [hEsGet ⟨k.val, by omega⟩] at h
  exact hNotDer (common_multiplier_dag_collapse hAxiomDeg hD3 hDw pf P hDegP M hDegM hAnnK)

def natBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natBinom n k + natBinom n (k + 1)

def binomSum (m d : Nat) : Nat :=
  listSum (fun j => natBinom m j) (List.range (d + 1))

theorem natBinom_mono_left : ∀ {a b : Nat} (k : Nat), a ≤ b → natBinom a k ≤ natBinom b k := by
  have hStep : ∀ (m k : Nat), natBinom m k ≤ natBinom (m + 1) k := by
    intro m k; cases k with
    | zero => simp [natBinom]
    | succ k => simp only [natBinom]; omega
  intro a b k hab
  have hRec : ∀ (d : Nat), natBinom a k ≤ natBinom (a + d) k := by
    intro d; induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans ih (hStep (a + d) k)
  have hEq : b = a + (b - a) := by omega
  rw [hEq]; exact hRec (b - a)

theorem binomSum_mono_left {a b : Nat} (d : Nat) (hab : a ≤ b) :
    binomSum a d ≤ binomSum b d := by
  unfold binomSum
  have hAux : ∀ xs : List Nat,
      listSum (fun j => natBinom a j) xs ≤ listSum (fun j => natBinom b j) xs := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons j rest ih =>
      simp only [listSum]; have := natBinom_mono_left j hab; omega
  exact hAux (List.range (d + 1))

theorem countBool_submask_weight_eq_binom :
    ∀ {n : Nat} (mask : BitVecN n) (j : Nat),
      countBool (fun m => maskSubBool m mask && (maskWeight m == j)) (allBitVecs n) =
      natBinom (maskWeight mask) j
  | 0, mask, j => by
    have hm0 : maskWeight mask = 0 := rfl
    rw [hm0]
    simp only [allBitVecs, countBool, Nat.add_zero]
    have hSub : maskSubBool (fun i : Fin 0 => Fin.elim0 i) mask = true :=
      (maskSubBool_eq_true_iff _ _).mpr (fun i => Fin.elim0 i)
    have hWt : maskWeight (fun i : Fin 0 => Fin.elim0 i) = 0 := rfl
    rw [hSub, hWt, Bool.true_and]
    cases j with
    | zero => simp [natBinom]
    | succ j => simp [natBinom]
  | n + 1, mask, j => by
    simp only [allBitVecs, countBool_append, countBool_map]
    let maskTl : BitVecN n := fun i => mask i.succ
    have hSub0 : ∀ t : BitVecN n, maskSubBool (consBit false t) mask = maskSubBool t maskTl := by
      intro t
      cases h1 : maskSubBool (consBit false t) mask with
      | true =>
        symm; rw [maskSubBool_eq_true_iff]; intro i hi
        exact (maskSubBool_eq_true_iff _ _).mp h1 i.succ hi
      | false =>
        cases h2 : maskSubBool t maskTl with
        | false => rfl
        | true =>
          have ht : maskSubBool (consBit false t) mask = true := by
            rw [maskSubBool_eq_true_iff]; intro i hi
            exact Fin.cases (fun h => by simp [consBit] at h) (fun k hk => (maskSubBool_eq_true_iff _ _).mp h2 k hk) i hi
          rw [ht] at h1; cases h1
    have hWt0 : ∀ t : BitVecN n, maskWeight (consBit false t) = maskWeight t := by
      intro t; simp [maskWeight, consBit]
    have hWt1 : ∀ t : BitVecN n, maskWeight (consBit true t) = maskWeight t + 1 := by
      intro t; simp only [maskWeight, consBit, Fin.cases_zero, Fin.cases_succ, ↓reduceIte]
      have hEta : (fun j : Fin n => t j) = t := rfl
      rw [hEta]; omega
    have hPart0 : countBool (fun t => maskSubBool (consBit false t) mask && (maskWeight (consBit false t) == j)) (allBitVecs n) =
                  natBinom (maskWeight maskTl) j := by
      have hEq : (fun t => maskSubBool (consBit false t) mask && (maskWeight (consBit false t) == j)) =
                 (fun t => maskSubBool t maskTl && (maskWeight t == j)) := by
        funext t; rw [hSub0 t, hWt0 t]
      rw [hEq]; exact countBool_submask_weight_eq_binom maskTl j
    rw [hPart0]
    cases hm0 : mask 0 with
    | false =>
      have hWtMask : maskWeight mask = maskWeight maskTl := by
        simp [maskWeight, hm0, maskTl]
      have hPart1 : countBool (fun t => maskSubBool (consBit true t) mask && (maskWeight (consBit true t) == j)) (allBitVecs n) = 0 := by
        rw [countBool_eq_zero_iff]; intro t _
        have hF : maskSubBool (consBit true t) mask = false := by
          cases h : maskSubBool (consBit true t) mask with
          | false => rfl
          | true =>
            have := (maskSubBool_eq_true_iff _ _).mp h 0 (by simp [consBit])
            rw [hm0] at this; cases this
        simp [hF]
      rw [hPart1, Nat.add_zero, hWtMask]
    | true =>
      have hWtMask : maskWeight mask = maskWeight maskTl + 1 := by
        simp only [maskWeight, hm0, ↓reduceIte, maskTl]; omega
      have hSub1 : ∀ t : BitVecN n, maskSubBool (consBit true t) mask = maskSubBool t maskTl := by
        intro t
        cases h1 : maskSubBool (consBit true t) mask with
        | true =>
          symm; rw [maskSubBool_eq_true_iff]; intro i hi
          exact (maskSubBool_eq_true_iff _ _).mp h1 i.succ hi
        | false =>
          cases h2 : maskSubBool t maskTl with
          | false => rfl
          | true =>
            have ht : maskSubBool (consBit true t) mask = true := by
              rw [maskSubBool_eq_true_iff]; intro i hi
              exact Fin.cases (fun _ => hm0) (fun k hk => (maskSubBool_eq_true_iff _ _).mp h2 k hk) i hi
            rw [ht] at h1; cases h1
      cases j with
      | zero =>
        have hPart1 : countBool (fun t => maskSubBool (consBit true t) mask && (maskWeight (consBit true t) == 0)) (allBitVecs n) = 0 := by
          rw [countBool_eq_zero_iff]; intro t _; rw [hWt1 t]; simp
        rw [hPart1, Nat.add_zero, hWtMask]; simp [natBinom]
      | succ j =>
        have hPart1 : countBool (fun t => maskSubBool (consBit true t) mask && (maskWeight (consBit true t) == j + 1)) (allBitVecs n) =
                      natBinom (maskWeight maskTl) j := by
          have hEq : (fun t => maskSubBool (consBit true t) mask && (maskWeight (consBit true t) == j + 1)) =
                     (fun t => maskSubBool t maskTl && (maskWeight t == j)) := by
            funext t; rw [hSub1 t, hWt1 t]
            have hBeq : (maskWeight t + 1 == j + 1) = (maskWeight t == j) := by
              cases h1 : (maskWeight t == j) with
              | true => rw [eq_of_beq h1]; simp
              | false =>
                cases h2 : (maskWeight t + 1 == j + 1) with
                | false => rfl
                | true =>
                  have := Nat.succ.inj (eq_of_beq h2); rw [this, beq_self_eq_true] at h1; cases h1
            rw [hBeq]
          rw [hEq]; exact countBool_submask_weight_eq_binom maskTl j
        rw [hPart1, hWtMask]; simp only [natBinom]; omega

theorem countBool_submask_le_eq_binomSum {n : Nat} (mask : BitVecN n) (d : Nat) :
    countBool (fun m => maskSubBool m mask && decide (maskWeight m ≤ d)) (allBitVecs n) =
    binomSum (maskWeight mask) d := by
  induction d with
  | zero =>
    unfold binomSum; simp only [List.range_succ, List.range_zero, List.nil_append, listSum, Nat.add_zero]
    rw [← countBool_submask_weight_eq_binom mask 0]
    refine countBool_eq_of_iff _ _ (allBitVecs n) (fun m _ => ?_)
    congr 1; cases h : maskWeight m <;> rfl
  | succ d ih =>
    unfold binomSum; rw [List.range_succ, listSum_append]; simp only [listSum, Nat.add_zero]
    rw [← countBool_submask_weight_eq_binom mask (d + 1)]
    have hIH : listSum (fun j => natBinom (maskWeight mask) j) (List.range (d + 1)) =
               countBool (fun m => maskSubBool m mask && decide (maskWeight m ≤ d)) (allBitVecs n) := ih.symm
    rw [hIH]
    have hSplit : ∀ xs : List (BitVecN n),
        countBool (fun m => maskSubBool m mask && decide (maskWeight m ≤ d + 1)) xs =
        countBool (fun m => maskSubBool m mask && decide (maskWeight m ≤ d)) xs +
        countBool (fun m => maskSubBool m mask && (maskWeight m == d + 1)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons m rest ihxs =>
        simp only [countBool]
        have hHead :
            (if (maskSubBool m mask && decide (maskWeight m ≤ d + 1)) = true then 1 else 0) =
            (if (maskSubBool m mask && decide (maskWeight m ≤ d)) = true then 1 else 0) +
            (if (maskSubBool m mask && (maskWeight m == d + 1)) = true then 1 else 0) := by
          cases hSub : maskSubBool m mask with
          | false => simp
          | true =>
            simp only [Bool.true_and]
            by_cases hle : maskWeight m ≤ d
            · have h1 : decide (maskWeight m ≤ d + 1) = true := decide_eq_true (by omega)
              have h2 : decide (maskWeight m ≤ d) = true := decide_eq_true hle
              have h3 : (maskWeight m == d + 1) = false := by
                cases h : (maskWeight m == d + 1) with | false => rfl | true => have := eq_of_beq h; omega
              rw [h1, h2, h3]; rfl
            · by_cases heq : maskWeight m = d + 1
              · have h1 : decide (maskWeight m ≤ d + 1) = true := decide_eq_true (by omega)
                have h2 : decide (maskWeight m ≤ d) = false := decide_eq_false hle
                have h3 : (maskWeight m == d + 1) = true := by rw [heq]; simp
                rw [h1, h2, h3]; rfl
              · have h1 : decide (maskWeight m ≤ d + 1) = false := decide_eq_false (by omega)
                have h2 : decide (maskWeight m ≤ d) = false := decide_eq_false hle
                have h3 : (maskWeight m == d + 1) = false := by
                  cases h : (maskWeight m == d + 1) with | false => rfl | true => exact absurd (eq_of_beq h) heq
                rw [h1, h2, h3]; rfl
        omega
    exact hSplit (allBitVecs n)

-- Helper: linear polynomial `∑_i v_i x_i` and product of a list of polynomials

def linPoly {n : Nat} (v : BitVecN n) : PolyF2 n :=
  listPolyAdd ((List.finRange n).map (fun i => if v i then polyVar i else polyZero))

theorem polyEval_linPoly {n : Nat} (v x : BitVecN n) :
    polyEval (linPoly v) x = dotF2 v x := by
  rw [dotF2_eq_listXor_finRange]
  unfold linPoly
  rw [polyEval_listPolyAdd, List.map_map]
  congr 1; apply List.map_congr_left; intro i _
  simp only [Function.comp_apply]
  cases v i with
  | false => simp [polyEval_zero]
  | true => simp [polyEval_var]

theorem polyDegLe_linPoly {n : Nat} (v : BitVecN n) : polyDegLe (linPoly v) 1 := by
  unfold linPoly
  refine polyDegLe_listPolyAdd _ 1 (fun p hp => ?_)
  simp only [List.mem_map] at hp; rcases hp with ⟨i, _, rfl⟩
  cases v i with
  | false => exact polyDegLe_zero 1
  | true =>
    exact polyDegLe_monomial _ (by have := maskWeight_setBit_true_le (zeroVec n) i; rw [maskWeight_zero] at this; exact this)

def listPolyMul {n : Nat} : List (PolyF2 n) → PolyF2 n
  | [] => polyOne
  | p :: rest => polyMul p (listPolyMul rest)

theorem polyEval_listPolyMul {n : Nat} (ps : List (PolyF2 n)) (x : BitVecN n) :
    polyEval (listPolyMul ps) x = ps.all (fun p => polyEval p x) := by
  induction ps with
  | nil => simp [listPolyMul, polyEval_one]
  | cons p rest ih => simp only [listPolyMul, List.all_cons, polyEval_mul, ih]

theorem polyDegLe_listPolyMul_ite {n : Nat} {α : Type} (cond : α → Bool) (f : α → PolyF2 n)
    (xs : List α) (h1 : ∀ a ∈ xs, cond a = true → polyDegLe (f a) 1) :
    polyDegLe (listPolyMul (xs.map (fun a => if cond a then f a else polyOne))) (countBool cond xs) := by
  induction xs with
  | nil => exact polyDegLe_one 0
  | cons a rest ih =>
    simp only [List.map_cons, listPolyMul, countBool]
    have ih' := ih (fun b hb hc => h1 b (List.Mem.tail _ hb) hc)
    cases hca : cond a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, polyMul_one_left, Nat.zero_add]; exact ih'
    | true =>
      simp only [↓reduceIte]
      exact polyDegLe_polyMul (h1 a (List.Mem.head _) hca) ih'

-- Helper: unique witness extraction from `countBool p xs = 1` on a `Nodup` list

theorem exists_unique_of_countBool_eq_one {α : Type} (p : α → Bool) (xs : List α)
    (hNd : xs.Nodup) (h1 : countBool p xs = 1) :
    (∃ x ∈ xs, p x = true) ∧ (∀ x ∈ xs, ∀ y ∈ xs, p x = true → p y = true → x = y) := by
  induction xs with
  | nil => simp [countBool] at h1
  | cons a rest ih =>
    rw [List.nodup_cons] at hNd
    simp only [countBool] at h1
    cases hpa : p a with
    | true =>
      simp only [hpa, ↓reduceIte] at h1
      have hRest0 : countBool p rest = 0 := by omega
      have hRestF : ∀ y ∈ rest, p y = false := (countBool_eq_zero_iff p rest).mp hRest0
      refine ⟨⟨a, List.Mem.head _, hpa⟩, fun x hx y hy hpx hpy => ?_⟩
      cases hx with
      | head =>
        cases hy with
        | head => rfl
        | tail _ hyr => rw [hRestF y hyr] at hpy; cases hpy
      | tail _ hxr => rw [hRestF x hxr] at hpx; cases hpx
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1
      rcases ih hNd.2 h1 with ⟨⟨x, hxr, hpx⟩, hUniq⟩
      refine ⟨⟨x, List.Mem.tail _ hxr, hpx⟩, fun u hu v hv hpu hpv => ?_⟩
      cases hu with
      | head => rw [hpa] at hpu; cases hpu
      | tail _ hur =>
        cases hv with
        | head => rw [hpa] at hpv; cases hpv
        | tail _ hvr => exact hUniq u hur v hvr hpu hpv

-- Helper: `evalLinClause C x = false ↔ xorVec x x0 ∈ (clauseSubspace C)^⊥`

theorem evalLinClause_false_iff_ortho {n : Nat} (C : LinClause n) (x0 : BitVecN n)
    (hx0 : evalLinClause C x0 = false) (x : BitVecN n) :
    evalLinClause C x = false ↔ (clauseSubspace C).ortho.mem (xorVec x x0) = true := by
  have hFalseAll : ∀ (y : BitVecN n), evalLinClause C y = false ↔ ∀ e ∈ C, dotF2 e.coeff y = !(e.rhs) := by
    intro y; unfold evalLinClause evalLinEq
    constructor
    · intro h e he
      have hNotAny : ∀ e' ∈ C, (dotF2 e'.coeff y == e'.rhs) = false := by
        intro e' he'; cases hb : (dotF2 e'.coeff y == e'.rhs) with
        | false => rfl
        | true =>
          have hT : C.any (fun e'' => dotF2 e''.coeff y == e''.rhs) = true := List.any_eq_true.mpr ⟨e', he', hb⟩
          rw [hT] at h; cases h
      have hf := hNotAny e he
      cases hd : dotF2 e.coeff y <;> cases hr : e.rhs <;> simp_all
    · intro hall
      cases h : C.any (fun e => dotF2 e.coeff y == e.rhs) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp h with ⟨e, he, hb⟩
        have hEq := hall e he
        rw [hEq] at hb; cases e.rhs <;> simp at hb
  have hx0All := (hFalseAll x0).mp hx0
  rw [hFalseAll x, mem_ortho_iff]
  constructor
  · intro hxAll v hv
    -- Show every v ∈ spanSubspace (C.map coeff) has dotF2 v (xorVec x x0) = false
    have hSpan : ∀ (L : List (LinEq n)) (u : BitVecN n),
        (∀ e ∈ L, dotF2 e.coeff (xorVec x x0) = false) →
        (spanSubspace (L.map LinEq.coeff)).mem u = true →
        dotF2 u (xorVec x x0) = false := by
      intro L; induction L with
      | nil =>
        intro u _ hu
        have hu0 : u = zeroVec n := eq_of_beq hu
        rw [hu0]; exact dotF2_zero_left _ _ (fun _ => rfl)
      | cons e rest ih =>
        intro u hL hu
        simp only [List.map_cons, spanSubspace, F2Subspace.adjoin, Bool.or_eq_true] at hu
        cases hu with
        | inl hIn => exact ih u (fun e' he' => hL e' (List.Mem.tail _ he')) hIn
        | inr hShift =>
          have h1 := ih (xorVec u e.coeff) (fun e' he' => hL e' (List.Mem.tail _ he')) hShift
          have h2 := hL e (List.Mem.head _)
          have huEq : u = xorVec (xorVec u e.coeff) e.coeff := by
            rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
          rw [huEq, dotF2_xor_left, h1, h2]; rfl
    refine hSpan C v (fun e he => ?_) hv
    rw [dotF2_xor_right, hxAll e he, hx0All e he, Bool.xor_self]
  · intro hOrtho e he
    have hMemI : (clauseSubspace C).mem e.coeff = true :=
      mem_spanSubspace_of_mem (C.map LinEq.coeff) e.coeff (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hd := hOrtho e.coeff hMemI
    rw [dotF2_xor_right, hx0All e he] at hd
    cases h1 : dotF2 e.coeff x <;> cases h2 : e.rhs <;> simp_all

-- Helper: `maskWeight m = countBool m (List.finRange n)`

theorem maskWeight_eq_countBool_finRange :
    ∀ {n : Nat} (m : BitVecN n), maskWeight m = countBool m (List.finRange n)
  | 0, _ => rfl
  | n + 1, m => by
    rw [List.finRange_succ]; simp only [maskWeight, countBool, countBool_map]
    have ih := maskWeight_eq_countBool_finRange (fun j : Fin n => m j.succ)
    rw [ih]

-- Helper: pivot basis decomposition for any `F2Subspace n`

theorem subspace_pivot_basis {n : Nat} (I : F2Subspace n) :
    ∃ (P : BitVecN n) (b : Fin n → BitVecN n),
      I.card = 2 ^ maskWeight P ∧
      (∀ i : Fin n, P i = true → I.mem (b i) = true ∧ interMask (b i) P = setBit (zeroVec n) i true) ∧
      (∀ y : BitVecN n, I.ortho.mem y = true ↔ ∀ i : Fin n, P i = true → dotF2 (b i) y = false) := by
  rcases subspace_pivot_columns I with ⟨P, hCard, hBij⟩
  have hMemAll : ∀ {k : Nat} (v : BitVecN k), v ∈ allBitVecs k := by
    intro k; induction k with
    | zero => intro v; simp only [allBitVecs, List.mem_singleton]; funext i; exact Fin.elim0 i
    | succ k ih =>
      intro v; simp only [allBitVecs, List.mem_append, List.mem_map]
      cases hv0 : v 0 with
      | false =>
        left; refine ⟨fun j => v j.succ, ih _, ?_⟩
        funext i; refine Fin.cases (by simp [consBit, hv0]) (fun _ => rfl) i
      | true =>
        right; refine ⟨fun j => v j.succ, ih _, ?_⟩
        funext i; refine Fin.cases (by simp [consBit, hv0]) (fun _ => rfl) i
  have hExPivot : ∀ (i : Fin n), P i = true →
      ∃ v : BitVecN n, I.mem v = true ∧ interMask v P = setBit (zeroVec n) i true := by
    intro i hi
    have hSub : MaskSub (setBit (zeroVec n) i true) P := by
      intro j hj; by_cases hji : j = i
      · rwa [hji]
      · rw [setBit_ne _ i j true hji] at hj; cases hj
    have h1 := hBij (setBit (zeroVec n) i true) hSub
    rcases (exists_unique_of_countBool_eq_one _ (allBitVecs n) (allBitVecs_nodup n) h1).1 with ⟨v, _, hv⟩
    simp only [Bool.and_eq_true] at hv
    exact ⟨v, hv.1, eq_of_beq hv.2⟩
  let b : Fin n → BitVecN n := fun i =>
    if hi : P i = true then Classical.choose (hExPivot i hi) else zeroVec n
  have hbSpec : ∀ i : Fin n, P i = true → I.mem (b i) = true ∧ interMask (b i) P = setBit (zeroVec n) i true := by
    intro i hi; simp only [b, hi, ↓reduceDIte]; exact Classical.choose_spec (hExPivot i hi)
  refine ⟨P, b, hCard, hbSpec, fun y => ?_⟩
  rw [mem_ortho_iff]
  constructor
  · intro hAll i hi; exact hAll (b i) (hbSpec i hi).1
  · intro hB u hu
    -- Decompose `u ∈ I` into `w = xor_{i : P i && u i} b i`
    let listXorVec : List (BitVecN n) → BitVecN n :=
      fun vs => fun j => listXor (vs.map (fun v => v j))
    have hMemList : ∀ vs : List (BitVecN n), (∀ v ∈ vs, I.mem v = true) → I.mem (listXorVec vs) = true := by
      intro vs; induction vs with
      | nil =>
        intro _; have h0 : listXorVec [] = zeroVec n := funext (fun _ => rfl)
        rw [h0]; exact I.zero_mem
      | cons v rest ih =>
        intro hAll
        have hCons : listXorVec (v :: rest) = xorVec v (listXorVec rest) := funext (fun _ => rfl)
        rw [hCons]
        exact I.xor_mem v (listXorVec rest) (hAll v (List.Mem.head _)) (ih (fun x hx => hAll x (List.Mem.tail _ hx)))
    let terms : List (BitVecN n) := (List.finRange n).map (fun i => if P i && u i then b i else zeroVec n)
    let w : BitVecN n := listXorVec terms
    have hwMem : I.mem w = true := by
      refine hMemList terms (fun v hv => ?_)
      simp only [terms, List.mem_map] at hv; rcases hv with ⟨i, _, rfl⟩
      cases hPi : P i with
      | false => simp [I.zero_mem]
      | true => cases u i with | false => simp [I.zero_mem] | true => simp [(hbSpec i hPi).1]
    have hwInter : interMask w P = interMask u P := by
      funext j; simp only [interMask]
      cases hPj : P j with
      | false => simp
      | true =>
        simp only [Bool.and_true, w, listXorVec, terms, List.map_map]
        have hMapEq : (List.finRange n).map ((fun v => v j) ∘ fun i => if P i && u i then b i else zeroVec n) =
                      (List.finRange n).map (fun i => if i == j then u i else false) := by
          apply List.map_congr_left; intro i _
          simp only [Function.comp_apply]
          by_cases hij : i = j
          · subst hij
            have hbi : b i i = true := by
              have hInt := congrFun (hbSpec i hPj).2 i
              simp only [interMask, hPj, Bool.and_true, setBit_self] at hInt; exact hInt
            simp only [hPj, Bool.true_and, beq_self_eq_true, ↓reduceIte]
            cases u i <;> simp [hbi, zeroVec]
          · have hNeB : (i == j) = false := by
              cases h : (i == j) with | false => rfl | true => exact absurd (eq_of_beq h) hij
            simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
            cases hPi : P i with
            | false => simp [zeroVec]
            | true =>
              have hbij : b i j = false := by
                have hInt := congrFun (hbSpec i hPi).2 j
                simp only [interMask, hPj, Bool.and_true, setBit_ne _ i j true (Ne.symm hij), zeroVec] at hInt
                exact hInt
              cases u i <;> simp [hbij, zeroVec]
        rw [hMapEq]
        have hCnt1 : countBool (fun i : Fin n => i == j) (List.finRange n) = 1 := by
          have hEq : (fun i : Fin n => i == j) = (fun i => j == i) := by
            funext i; cases h1 : (i == j) with
            | true => rw [eq_of_beq h1]; simp
            | false => cases h2 : (j == i) with | false => rfl | true => rw [eq_of_beq h2] at h1; simp at h1
          rw [hEq]; exact countBool_finRange_eq_one n j
        exact listXor_ite_unique (List.finRange n) j u hCnt1
    have hSubU : MaskSub (interMask u P) P := fun j hj => by simp only [interMask, Bool.and_eq_true] at hj; exact hj.2
    have hUniq := (exists_unique_of_countBool_eq_one _ (allBitVecs n) (allBitVecs_nodup n) (hBij (interMask u P) hSubU)).2
    have huEqW : u = w := hUniq u (hMemAll u) w (hMemAll w)
      (by simp [hu]) (by simp [hwMem, hwInter])
    rw [huEqW]
    -- dotF2 w y = listXor of dotF2 (term_i) y = false!
    have hDotList : ∀ vs : List (BitVecN n),
        (∀ v ∈ vs, dotF2 v y = false) → dotF2 (listXorVec vs) y = false := by
      intro vs; induction vs with
      | nil =>
        intro _; have h0 : listXorVec [] = zeroVec n := funext (fun _ => rfl)
        rw [h0]; exact dotF2_zero_left _ _ (fun _ => rfl)
      | cons v rest ih =>
        intro hAll
        have hCons : listXorVec (v :: rest) = xorVec v (listXorVec rest) := funext (fun _ => rfl)
        rw [hCons, dotF2_xor_left, hAll v (List.Mem.head _), ih (fun x hx => hAll x (List.Mem.tail _ hx))]; rfl
    refine hDotList terms (fun v hv => ?_)
    simp only [terms, List.mem_map] at hv; rcases hv with ⟨i, _, rfl⟩
    cases hPi : P i with
    | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact dotF2_zero_left _ _ (fun _ => rfl)
    | true =>
      cases u i with
      | false => simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact dotF2_zero_left _ _ (fun _ => rfl)
      | true => simp [hB i hPi]

theorem pow2_le_iff_le : ∀ {a b : Nat}, 2 ^ a ≤ 2 ^ b → a ≤ b := by
  intro a b h
  apply Classical.byContradiction; intro hNot
  have hGt : b < a := by omega
  have hRec : ∀ k : Nat, 2 ^ b < 2 ^ (b + 1 + k) := by
    intro k; induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.pow_succ]
      have := pow_pos_of_pos (k := b) (by omega : 0 < 2); omega
    | succ k ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega
  have hEq : a = b + 1 + (a - b - 1) := by omega
  rw [hEq] at h
  have := hRec (a - b - 1); omega

/-- **RANK-TO-DEGREE BRIDGE (`linClause_falsPoly_degLe_rank`):**
    Every `Res(⊕)` linear clause `C` whose subspace has `|(clauseSubspace C)| ≤ 2^r`
    has falsifying polynomial `falsPoly (evalLinClause C)` of exact algebraic degree `≤ r`! -/
theorem linClause_falsPoly_degLe_rank {n : Nat} (C : LinClause n) (r : Nat)
    (hRank : (clauseSubspace C).card ≤ 2 ^ r) :
    polyDegLe (falsPoly (evalLinClause C)) r := by
  by_cases hEx : ∃ x0 : BitVecN n, evalLinClause C x0 = false
  · rcases hEx with ⟨x0, hx0⟩
    rcases subspace_pivot_basis (clauseSubspace C) with ⟨P, b, hCard, _, hOrthoIff⟩
    have hWtLe : maskWeight P ≤ r := pow2_le_iff_le (by rw [← hCard]; exact hRank)
    let fac : Fin n → PolyF2 n := fun i =>
      polyAdd polyOne (polyAdd (if dotF2 (b i) x0 then polyOne else polyZero) (linPoly (b i)))
    let Q : PolyF2 n := listPolyMul ((List.finRange n).map (fun i => if P i then fac i else polyOne))
    have hEq : falsPoly (evalLinClause C) = Q := by
      apply polyEval_inj; intro x
      rw [polyEval_falsPoly, polyEval_listPolyMul, List.all_map]
      cases hCx : evalLinClause C x with
      | false =>
        simp only [Bool.not_false]
        have hOr := (evalLinClause_false_iff_ortho C x0 hx0 x).mp hCx
        have hB := (hOrthoIff (xorVec x x0)).mp hOr
        symm; rw [List.all_eq_true]; intro i _
        simp only [Function.comp_apply]
        cases hPi : P i with
        | false => simp [polyEval_one]
        | true =>
          have hdi := hB i hPi
          rw [dotF2_xor_right] at hdi
          simp only [↓reduceIte, fac, polyEval_add, polyEval_one, polyEval_linPoly]
          cases h1 : dotF2 (b i) x0 <;> cases h2 : dotF2 (b i) x <;> simp_all [polyEval_one, polyEval_zero]
      | true =>
        simp only [Bool.not_true]
        symm
        cases hAll : (List.finRange n).all (fun i => polyEval (if P i then fac i else polyOne) x) with
        | false => exact hAll
        | true =>
          exfalso
          have hB : ∀ i : Fin n, P i = true → dotF2 (b i) (xorVec x x0) = false := by
            intro i hPi
            have hT := List.all_eq_true.mp hAll i (List.mem_finRange i)
            simp only [hPi, ↓reduceIte, fac, polyEval_add, polyEval_one, polyEval_linPoly] at hT
            rw [dotF2_xor_right]
            cases h1 : dotF2 (b i) x0 <;> cases h2 : dotF2 (b i) x <;> simp_all [polyEval_one, polyEval_zero]
          have hOr := (hOrthoIff (xorVec x x0)).mpr hB
          have hF := (evalLinClause_false_iff_ortho C x0 hx0 x).mpr hOr
          rw [hCx] at hF; cases hF
    rw [hEq]
    have hDegQ : polyDegLe Q (countBool P (List.finRange n)) := by
      refine polyDegLe_listPolyMul_ite P fac (List.finRange n) (fun i _ _ => ?_)
      have hConst : polyDegLe (if dotF2 (b i) x0 then (polyOne : PolyF2 n) else polyZero) 1 := by
        cases dotF2 (b i) x0 with
        | false => exact polyDegLe_zero 1
        | true => exact polyDegLe_one 1
      exact polyDegLe_add (polyDegLe_one 1) (polyDegLe_add hConst (polyDegLe_linPoly (b i)))
    rw [← maskWeight_eq_countBool_finRange P] at hDegQ
    exact polyDegLe_mono hDegQ hWtLe
  · have hZero : falsPoly (evalLinClause C) = polyZero := by
      apply polyEval_inj; intro x; rw [polyEval_falsPoly, polyEval_zero]
      cases h : evalLinClause C x with
      | true => rfl
      | false => exact absurd ⟨x, h⟩ hEx
    rw [hZero]; exact polyDegLe_zero r

/-- Helper: `maskWeight m + maskWeight (fun i => !(m i)) = n`. -/
theorem maskWeight_add_compl :
    ∀ {n : Nat} (m : BitVecN n), maskWeight m + maskWeight (fun i => !(m i)) = n
  | 0, _ => rfl
  | n + 1, m => by
    unfold maskWeight
    have ih := maskWeight_add_compl (fun j : Fin n => m j.succ)
    have hHead : (if m 0 = true then 1 else 0) + (if (!m 0) = true then 1 else 0) = 1 := by
      have aux : ∀ b : Bool, (if b = true then 1 else 0) + (if (!b) = true then 1 else 0) = 1 := by decide
      exact aux (m 0)
    change ((if m 0 = true then 1 else 0) + maskWeight (fun j => m j.succ)) +
           ((if (!m 0) = true then 1 else 0) + maskWeight (fun j => !(m j.succ))) = n + 1
    omega

/-- **EXACT AFFINE CODIMENSION-`t` MULTIPLIER-RANK BOUND (`mul_affine_codim_span_binom`):**
    For EVERY `Res(⊕)` linear clause `C` whose subspace has codimension `≥ t`
    (`2^t ≤ (clauseSubspace C).card`), there exists a spanning set `B_C` of cardinality
    `B_C.length ≤ binomSum (n - t) D_M = ∑_{j=0}^{D_M} \binom{n - t}{j}` such that for EVERY
    polynomial `p : PolyF2 n` of degree `≤ D_M`, `p · falsPoly(evalLinClause C) ∈ span(B_C)`! -/
theorem mul_affine_codim_span_binom {n : Nat} (C : LinClause n) (t D_M : Nat)
    (hCodim : 2 ^ t ≤ (clauseSubspace C).card) :
    ∃ B : List (PolyF2 n),
      B.length ≤ binomSum (n - t) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B (polyMul p (falsPoly (evalLinClause C))) := by
  rcases subspace_pivot_basis (clauseSubspace C) with ⟨P, b, hCard, hbSpec, hOrthoIff⟩
  have htLe : t ≤ maskWeight P := pow2_le_iff_le (by rw [← hCard]; exact hCodim)
  let nonP : BitVecN n := fun j => !(P j)
  have hNonPWt : maskWeight nonP = n - maskWeight P := by
    have hSum : maskWeight P + maskWeight nonP = n := maskWeight_add_compl P
    omega
  let lowNonP : List (BitVecN n) :=
    (allBitVecs n).filter (fun m => maskSubBool m nonP && decide (maskWeight m ≤ D_M))
  let RC : PolyF2 n := falsPoly (evalLinClause C)
  let B : List (PolyF2 n) := lowNonP.map (fun m => polyMul (polyMonomial m) RC)
  have hLenFilter : ∀ {α : Type} (q : α → Bool) (xs : List α),
      (xs.filter q).length = countBool q xs := by
    intro α q xs; induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.filter_cons, countBool]; cases q x <;> simp [ih] <;> omega
  have hBLen : B.length ≤ binomSum (n - t) D_M := by
    simp only [B, List.length_map, lowNonP]
    rw [hLenFilter, countBool_submask_le_eq_binomSum nonP D_M, hNonPWt]
    exact binomSum_mono_left D_M (by omega)
  refine ⟨B, hBLen, fun p hDegP => ?_⟩
  by_cases hEx : ∃ x0 : BitVecN n, evalLinClause C x0 = false
  · rcases hEx with ⟨x0, hx0⟩
    -- Define degree-≤1 substitution on non-pivot variables `nonP`
    let substVar : Fin n → PolyF2 n := fun i =>
      if P i then
        polyAdd (if dotF2 (b i) x0 then polyOne else polyZero)
                (linPoly (diffMask (b i) (setBit (zeroVec n) i true)))
      else polyVar i
    have hSubstDeg : ∀ i : Fin n, polyDegLe (substVar i) 1 := by
      intro i; simp only [substVar]
      cases P i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact polyDegLe_monomial _ (by have := maskWeight_setBit_true_le (zeroVec n) i; rw [maskWeight_zero] at this; exact this)
      | true =>
        simp only [↓reduceIte]
        have hConst : polyDegLe (if dotF2 (b i) x0 then (polyOne : PolyF2 n) else polyZero) 1 := by
          cases dotF2 (b i) x0 with
          | false => exact polyDegLe_zero 1
          | true => exact polyDegLe_one 1
        exact polyDegLe_add hConst (polyDegLe_linPoly _)
    have hSubstSupp : ∀ (i : Fin n) (m : BitVecN n), (substVar i) m = true → MaskSub m nonP := by
      intro i m hm
      have hSuppAdd : ∀ {q1 q2 : PolyF2 n},
          (∀ m', q1 m' = true → MaskSub m' nonP) → (∀ m', q2 m' = true → MaskSub m' nonP) →
          ∀ m', polyAdd q1 q2 m' = true → MaskSub m' nonP := by
        intro q1 q2 h1 h2 m' hm'
        simp only [polyAdd] at hm'
        cases hq1 : q1 m' with
        | true => exact h1 m' hq1
        | false => rw [hq1, Bool.false_xor] at hm'; exact h2 m' hm'
      have hSuppList : ∀ (ps : List (PolyF2 n)),
          (∀ q ∈ ps, ∀ m', q m' = true → MaskSub m' nonP) →
          ∀ m', listPolyAdd ps m' = true → MaskSub m' nonP := by
        intro ps; induction ps with
        | nil => intro _ m' hm'; cases hm'
        | cons q rest ih =>
          intro hAll; exact hSuppAdd (hAll q (List.Mem.head _)) (ih (fun q' hq' => hAll q' (List.Mem.tail _ hq')))
      have hSuppZero : ∀ m', (polyZero : PolyF2 n) m' = true → MaskSub m' nonP := fun _ h => by cases h
      have hSuppOne : ∀ m', (polyOne : PolyF2 n) m' = true → MaskSub m' nonP := by
        intro m' hm' j hj; rw [eq_of_beq hm'] at hj; cases hj
      simp only [substVar] at hm
      cases hPi : P i with
      | false =>
        simp only [hPi, Bool.false_eq_true, ↓reduceIte, polyVar, polyMonomial] at hm
        intro j hj; rw [eq_of_beq hm] at hj
        by_cases hji : j = i
        · subst hji; simp [nonP, hPi]
        · rw [setBit_ne _ i j true hji] at hj; cases hj
      | true =>
        simp only [hPi, ↓reduceIte] at hm
        have hConstSupp : ∀ m', (if dotF2 (b i) x0 then polyOne else polyZero) m' = true → MaskSub m' nonP := by
          cases dotF2 (b i) x0 with
          | false => exact hSuppZero
          | true => exact hSuppOne
        refine hSuppAdd hConstSupp ?_ m hm
        refine hSuppList _ (fun q hq => ?_)
        simp only [List.mem_map] at hq; rcases hq with ⟨j, _, rfl⟩
        cases hDj : diffMask (b i) (setBit (zeroVec n) i true) j with
        | false => exact hSuppZero
        | true =>
          simp only [↓reduceIte, polyVar, polyMonomial]
          intro m' hm' k hk; rw [eq_of_beq hm'] at hk
          by_cases hkj : k = j
          · subst hkj
            simp only [diffMask, Bool.and_eq_true, Bool.not_eq_true'] at hDj
            have hNeI : k ≠ i := by
              intro hki; subst hki; rw [setBit_self] at hDj; cases hDj.2
            have hInt := congrFun (hbSpec i hPi).2 k
            simp only [interMask, hDj.1, Bool.true_and, setBit_ne _ i k true hNeI, zeroVec] at hInt
            simp [nonP, hInt]
          · rw [setBit_ne _ j k true hkj] at hk; cases hk
    have hSubstEval : ∀ (i : Fin n) (x : BitVecN n),
        polyEval RC x = true → polyEval (substVar i) x = x i := by
      intro i x hRC
      rw [polyEval_falsPoly] at hRC
      have hCx : evalLinClause C x = false := by cases h : evalLinClause C x <;> simp_all
      have hOr := (evalLinClause_false_iff_ortho C x0 hx0 x).mp hCx
      have hB := (hOrthoIff (xorVec x x0)).mp hOr
      simp only [substVar]
      cases hPi : P i with
      | false => simp [polyEval_var]
      | true =>
        simp only [↓reduceIte, polyEval_add, polyEval_linPoly]
        have hEq0 := hB i hPi
        rw [dotF2_xor_right] at hEq0
        have hbi : b i i = true := by
          have hInt := congrFun (hbSpec i hPi).2 i
          simp only [interMask, hPi, Bool.and_true, setBit_self] at hInt; exact hInt
        have hDiff : diffMask (b i) (setBit (zeroVec n) i true) = setBit (b i) i false := by
          funext j; by_cases hji : j = i
          · rw [hji, diffMask, setBit_self, setBit_self]; simp
          · rw [diffMask, setBit_ne _ i j true hji, setBit_ne _ i j false hji]; simp [zeroVec]
        rw [hDiff]
        have hSplit := dotF2_clearBit_left (b i) x i hbi
        cases h1 : dotF2 (b i) x0 <;> cases h2 : dotF2 (setBit (b i) i false) x <;> cases h3 : x i <;>
          simp_all [polyEval_one, polyEval_zero]
    -- Substituted monomial & substituted polynomial
    have hSuppMul : ∀ {q1 q2 : PolyF2 n},
        (∀ m, q1 m = true → MaskSub m nonP) → (∀ m, q2 m = true → MaskSub m nonP) →
        ∀ m, polyMul q1 q2 m = true → MaskSub m nonP := by
      intro q1 q2 h1 h2
      have hSuppAdd : ∀ {a b : PolyF2 n},
          (∀ m, a m = true → MaskSub m nonP) → (∀ m, b m = true → MaskSub m nonP) →
          ∀ m, polyAdd a b m = true → MaskSub m nonP := by
        intro a b ha hb m hm; simp only [polyAdd] at hm
        cases ham : a m with
        | true => exact ha m ham
        | false => rw [ham, Bool.false_xor] at hm; exact hb m hm
      have hSuppList : ∀ (ps : List (PolyF2 n)),
          (∀ q ∈ ps, ∀ m, q m = true → MaskSub m nonP) →
          ∀ m, listPolyAdd ps m = true → MaskSub m nonP := by
        intro ps; induction ps with
        | nil => intro _ m hm; cases hm
        | cons q rest ih =>
          intro hAll; exact hSuppAdd (hAll q (List.Mem.head _)) (ih (fun q' hq' => hAll q' (List.Mem.tail _ hq')))
      rw [poly_eq_sum_monomials q1, polyMul_listPolyAdd_left, List.map_map]
      refine hSuppList _ (fun r hr => ?_)
      simp only [List.mem_map, Function.comp_apply] at hr; rcases hr with ⟨m1, _, rfl⟩
      cases hq1 : q1 m1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, polyMul_zero_left]; intro _ h; cases h
      | true =>
        simp only [↓reduceIte]
        rw [poly_eq_sum_monomials q2, polyMul_listPolyAdd_right, List.map_map]
        refine hSuppList _ (fun s hs => ?_)
        simp only [List.mem_map, Function.comp_apply] at hs; rcases hs with ⟨m2, _, rfl⟩
        cases hq2 : q2 m2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, polyMul_zero_right]; intro _ h; cases h
        | true =>
          simp only [↓reduceIte, polyMul_monomial, polyMonomial]
          intro m hm j hj; rw [eq_of_beq hm] at hj
          simp only [orVec, Bool.or_eq_true] at hj
          cases hj with
          | inl h1j => exact h1 m1 hq1 j h1j
          | inr h2j => exact h2 m2 hq2 j h2j
    let substMon : BitVecN n → PolyF2 n := fun m =>
      listPolyMul ((List.finRange n).map (fun i => if m i then substVar i else polyOne))
    have hSubstMonDeg : ∀ m : BitVecN n, polyDegLe (substMon m) (maskWeight m) := by
      intro m; rw [maskWeight_eq_countBool_finRange m]
      exact polyDegLe_listPolyMul_ite m substVar (List.finRange n) (fun i _ _ => hSubstDeg i)
    have hSubstMonSupp : ∀ m m' : BitVecN n, substMon m m' = true → MaskSub m' nonP := by
      intro m
      have hListMulSupp : ∀ ps : List (PolyF2 n),
          (∀ q ∈ ps, ∀ m', q m' = true → MaskSub m' nonP) →
          ∀ m', listPolyMul ps m' = true → MaskSub m' nonP := by
        intro ps; induction ps with
        | nil =>
          intro _ m' hm' j hj; rw [eq_of_beq hm'] at hj; cases hj
        | cons q rest ih =>
          intro hAll
          exact hSuppMul (hAll q (List.Mem.head _)) (ih (fun q' hq' => hAll q' (List.Mem.tail _ hq')))
      refine hListMulSupp _ (fun q hq => ?_)
      simp only [List.mem_map] at hq; rcases hq with ⟨i, _, rfl⟩
      cases m i with
      | false => intro m' hm' j hj; rw [eq_of_beq hm'] at hj; cases hj
      | true => exact hSubstSupp i
    have hSubstMonEval : ∀ (m x : BitVecN n),
        polyEval RC x = true → polyEval (substMon m) x = polyEval (polyMonomial m) x := by
      intro m x hRC
      rw [polyEval_listPolyMul, polyEval_monomial, List.all_map]
      cases hSub : maskSubBool m x with
      | true =>
        rw [List.all_eq_true]; intro i _
        simp only [Function.comp_apply]
        cases hmi : m i with
        | false => simp [polyEval_one]
        | true =>
          simp only [↓reduceIte, hSubstEval i x hRC]
          exact (maskSubBool_eq_true_iff m x).mp hSub i hmi
      | false =>
        cases hAll : (List.finRange n).all (fun i => polyEval (if m i then substVar i else polyOne) x) with
        | false => exact hAll
        | true =>
          exfalso
          have hT : maskSubBool m x = true := by
            rw [maskSubBool_eq_true_iff]; intro i hmi
            have hi := List.all_eq_true.mp hAll i (List.mem_finRange i)
            simp only [hmi, ↓reduceIte, hSubstEval i x hRC] at hi; exact hi
          rw [hT] at hSub; cases hSub
    let q : PolyF2 n := listPolyAdd ((allBitVecs n).map (fun m => if p m then substMon m else polyZero))
    have hqDeg : polyDegLe q D_M := by
      refine polyDegLe_listPolyAdd _ D_M (fun r hr => ?_)
      simp only [List.mem_map] at hr; rcases hr with ⟨m, _, rfl⟩
      cases hpm : p m with
      | false => exact polyDegLe_zero D_M
      | true => exact polyDegLe_mono (hSubstMonDeg m) (hDegP m hpm)
    have hqSupp : ∀ m : BitVecN n, q m = true → MaskSub m nonP := by
      have hSuppAdd : ∀ {a b : PolyF2 n},
          (∀ m, a m = true → MaskSub m nonP) → (∀ m, b m = true → MaskSub m nonP) →
          ∀ m, polyAdd a b m = true → MaskSub m nonP := by
        intro a b ha hb m hm; simp only [polyAdd] at hm
        cases ham : a m with
        | true => exact ha m ham
        | false => rw [ham, Bool.false_xor] at hm; exact hb m hm
      have hSuppList : ∀ (ps : List (PolyF2 n)),
          (∀ r ∈ ps, ∀ m, r m = true → MaskSub m nonP) →
          ∀ m, listPolyAdd ps m = true → MaskSub m nonP := by
        intro ps; induction ps with
        | nil => intro _ m hm; cases hm
        | cons r rest ih =>
          intro hAll; exact hSuppAdd (hAll r (List.Mem.head _)) (ih (fun r' hr' => hAll r' (List.Mem.tail _ hr')))
      refine hSuppList _ (fun r hr => ?_)
      simp only [List.mem_map] at hr; rcases hr with ⟨m, _, rfl⟩
      cases p m with
      | false => intro _ h; cases h
      | true => exact hSubstMonSupp m
    have hEqProd : polyMul p RC = polyMul q RC := by
      apply polyEval_inj; intro x
      simp only [polyEval_mul]
      cases hRC : polyEval RC x with
      | false => simp
      | true =>
        simp only [Bool.and_true]
        have hLHS : polyEval p x = polyEval (listPolyAdd ((allBitVecs n).map (fun m => if p m then polyMonomial m else polyZero))) x :=
          congrArg (fun r => polyEval r x) (poly_eq_sum_monomials p)
        rw [hLHS]
        simp only [q, polyEval_listPolyAdd, List.map_map]
        congr 1; apply List.map_congr_left; intro m _
        simp only [Function.comp_apply]
        cases p m with
        | false => rfl
        | true => exact (hSubstMonEval m x hRC).symm
    rw [hEqProd, poly_eq_sum_monomials q, polyMul_listPolyAdd_left, List.map_map]
    -- Every nonzero monomial `m` of `q` belongs to `lowNonP`, so `polyMul (polyMonomial m) RC ∈ B`!
    have hMemB : ∀ r ∈ B, InPolySpan B r := by
      intro r hr
      rcases List.mem_iff_get.mp hr with ⟨idx, hidx⟩
      let w : BitVecN B.length := setBit (zeroVec B.length) idx true
      refine ⟨w, ?_⟩
      apply polyEval_inj; intro x
      unfold polyLinComb; rw [polyEval_listPolyAdd, List.map_map]
      have hMapEq : (List.finRange B.length).map ((fun s => polyEval s x) ∘ fun i => if w i then B.get i else polyZero) =
                    (List.finRange B.length).map (fun i => if i == idx then polyEval (B.get i) x else false) := by
        apply List.map_congr_left; intro i _
        simp only [Function.comp_apply, w]
        by_cases hi : i = idx
        · subst hi; simp [setBit_self]
        · have hF : (i == idx) = false := by cases h : (i == idx) with | false => rfl | true => exact absurd (eq_of_beq h) hi
          simp [setBit_ne _ idx i true hi, zeroVec, hF, polyEval_zero]
      rw [hMapEq]
      have hCnt1 : countBool (fun i : Fin B.length => i == idx) (List.finRange B.length) = 1 := by
        have hEq : (fun i : Fin B.length => i == idx) = (fun i => idx == i) := by
          funext i; cases h1 : (i == idx) with
          | true => rw [eq_of_beq h1]; simp
          | false => cases h2 : (idx == i) with | false => rfl | true => rw [eq_of_beq h2] at h1; simp at h1
        rw [hEq]; exact countBool_finRange_eq_one B.length idx
      rw [listXor_ite_unique (List.finRange B.length) idx (fun i => polyEval (B.get i) x) hCnt1, hidx]
    refine inPolySpan_listPolyAdd _ (fun r hr => ?_)
    simp only [List.mem_map, Function.comp_apply] at hr; rcases hr with ⟨m, hmAll, rfl⟩
    cases hqm : q m with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, polyMul_zero_left]; exact inPolySpan_zero B
    | true =>
      simp only [↓reduceIte]
      have hInLow : m ∈ lowNonP := by
        refine List.mem_filter.mpr ⟨hmAll, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(maskSubBool_eq_true_iff m nonP).mpr (hqSupp m hqm), hqDeg m hqm⟩
      exact hMemB _ (List.mem_map.mpr ⟨m, hInLow, rfl⟩)
  · have hZero : RC = polyZero := by
      apply polyEval_inj; intro x; rw [polyEval_falsPoly, polyEval_zero]
      cases h : evalLinClause C x with | true => rfl | false => exact absurd ⟨x, h⟩ hEx
    change InPolySpan B (polyMul p RC)
    rw [hZero, polyMul_zero_right]; exact inPolySpan_zero B

-- Bridge from Boolean CNF -> `DagResXor` -> `SemanticDagProof`

def boolLitToLinEq {n : Nat} (lit : BoolLit n) : LinEq n :=
  ⟨setBit (zeroVec n) lit.1 true, lit.2⟩

theorem evalLinEq_boolLitToLinEq {n : Nat} (lit : BoolLit n) (x : BitVecN n) :
    evalLinEq (boolLitToLinEq lit) x = (x lit.1 == lit.2) := by
  simp only [evalLinEq, boolLitToLinEq]
  have hDot : dotF2 (setBit (zeroVec n) lit.1 true) x = x lit.1 := by
    rw [dotF2_clearBit_left _ x lit.1 (setBit_self _ _ _)]
    have h0 : setBit (setBit (zeroVec n) lit.1 true) lit.1 false = zeroVec n := by
      funext j; by_cases hji : j = lit.1
      · rw [hji, setBit_self]; rfl
      · rw [setBit_ne _ lit.1 j false hji, setBit_ne _ lit.1 j true hji]
    rw [h0, dotF2_zero_left (zeroVec n) x (fun _ => rfl), Bool.xor_false]
  rw [hDot]

def boolClauseToLinClause {n : Nat} (C : BoolClause n) : LinClause n :=
  C.map boolLitToLinEq

theorem evalLinClause_boolClauseToLinClause {n : Nat} (C : BoolClause n) (x : BitVecN n) :
    evalLinClause (boolClauseToLinClause C) x = evalBoolClause C x := by
  induction C with
  | nil => rfl
  | cons lit rest ih =>
    simp only [boolClauseToLinClause, evalLinClause, evalBoolClause, List.map_cons, List.any_cons,
               evalLinEq_boolLitToLinEq]
    exact congrArg (fun b => (x lit.1 == lit.2) || b) ih

/-- Arbitrary-fan-in conjunction of `𝔽_2`-linear equations `⋀_j (ℓ_j = b_j)`
    (defining an exact affine subspace, the De Morgan dual of `LinClause n`). -/
abbrev LinConj (n : Nat) := List (LinEq n)

def evalLinConj {n : Nat} (A : LinConj n) (x : BitVecN n) : Bool :=
  A.all (fun e => evalLinEq e x)

def negLinEq {n : Nat} (e : LinEq n) : LinEq n :=
  ⟨e.coeff, !(e.rhs)⟩

def negLinEqs {n : Nat} (A : LinConj n) : LinClause n :=
  A.map negLinEq

def conjSubspace {n : Nat} (A : LinConj n) : F2Subspace n :=
  spanSubspace (A.map LinEq.coeff)

/-- Exact truth-indicator polynomial `truePoly F` (`polyEval (truePoly F) x = F x`). -/
def truePoly {n : Nat} (F : BitVecN n → Bool) : PolyF2 n :=
  polyMobius F

theorem polyEval_truePoly {n : Nat} (F : BitVecN n → Bool) (x : BitVecN n) :
    polyEval (truePoly F) x = F x :=
  polyEval_polyMobius F x

theorem evalLinEq_negLinEq {n : Nat} (e : LinEq n) (x : BitVecN n) :
    evalLinEq (negLinEq e) x = !(evalLinEq e x) := by
  simp only [evalLinEq, negLinEq]
  cases dotF2 e.coeff x <;> cases e.rhs <;> rfl

theorem evalLinConj_eq_not_evalLinClause_neg {n : Nat} (A : LinConj n) (x : BitVecN n) :
    evalLinConj A x = !(evalLinClause (negLinEqs A) x) := by
  induction A with
  | nil => rfl
  | cons e rest ih =>
    have hL : evalLinConj (e :: rest) x = (evalLinEq e x && evalLinConj rest x) := rfl
    have hR : evalLinClause (negLinEqs (e :: rest)) x =
        (evalLinEq (negLinEq e) x || evalLinClause (negLinEqs rest) x) := rfl
    rw [hL, hR, evalLinEq_negLinEq, ih]
    cases evalLinEq e x <;> cases evalLinClause (negLinEqs rest) x <;> rfl

theorem clauseSubspace_negLinEqs {n : Nat} (A : LinConj n) :
    clauseSubspace (negLinEqs A) = conjSubspace A := by
  unfold clauseSubspace conjSubspace negLinEqs
  rw [List.map_map]
  rfl

/-- **EXACT DE MORGAN POLYNOMIAL DUALITY (`truePoly_evalLinConj_eq_falsPoly_neg`):**
    The indicator polynomial of an affine subspace `A = ⋀_j (ℓ_j = b_j)` is identically equal
    to the falsifying polynomial of its negated `Res(⊕)` linear clause `⋁_j (ℓ_j ≠ b_j)`! -/
theorem truePoly_evalLinConj_eq_falsPoly_neg {n : Nat} (A : LinConj n) :
    truePoly (evalLinConj A) = falsPoly (evalLinClause (negLinEqs A)) := by
  apply polyEval_inj; intro x
  rw [polyEval_truePoly, polyEval_falsPoly, evalLinConj_eq_not_evalLinClause_neg]

theorem linConj_truePoly_degLe_rank {n : Nat} (A : LinConj n) (r : Nat)
    (hRank : (conjSubspace A).card ≤ 2 ^ r) :
    polyDegLe (truePoly (evalLinConj A)) r := by
  rw [truePoly_evalLinConj_eq_falsPoly_neg]
  apply linClause_falsPoly_degLe_rank (negLinEqs A) r
  rwa [clauseSubspace_negLinEqs]

/-- **DUAL AFFINE CODIMENSION-`t` MULTIPLIER-RANK BOUND (`mul_linConj_codim_span_binom`):**
    For EVERY conjunction of linear equations `A` of codimension `≥ t` (`2^t ≤ |conjSubspace A|`),
    multiplication by the affine subspace indicator `1_A = truePoly (evalLinConj A)` on
    degree-`≤ D_M` polynomials has rank `≤ binomSum (n - t) D_M`! -/
theorem mul_linConj_codim_span_binom {n : Nat} (A : LinConj n) (t D_M : Nat)
    (hCodim : 2 ^ t ≤ (conjSubspace A).card) :
    ∃ B : List (PolyF2 n),
      B.length ≤ binomSum (n - t) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B (polyMul p (truePoly (evalLinConj A))) := by
  rw [truePoly_evalLinConj_eq_falsPoly_neg]
  apply mul_affine_codim_span_binom (negLinEqs A) t D_M
  rwa [clauseSubspace_negLinEqs]

theorem polyMul_polyLinComb_right {n : Nat} (B : List (PolyF2 n)) (w : BitVecN B.length) (E : PolyF2 n) :
    polyMul (polyLinComb B w) E =
    polyLinComb (B.map (fun b => polyMul b E)) (fun i => w ⟨i.val, by have h := i.isLt; simp only [List.length_map] at h; exact h⟩) := by
  apply polyEval_inj; intro x
  rw [polyEval_mul]
  unfold polyLinComb
  rw [polyEval_listPolyAdd, polyEval_listPolyAdd, List.map_map, List.map_map]
  have hLen : (B.map (fun b => polyMul b E)).length = B.length := List.length_map ..
  have hReidx : ∀ (a b : Nat) (hab : a = b) (f : Fin a → Bool) (g : Fin b → Bool),
      (∀ i : Fin a, f i = g ⟨i.val, by omega⟩) →
      (List.finRange a).map f = (List.finRange b).map g := by
    intro a b hab; subst hab; intro f g hfg
    exact List.map_congr_left (fun i _ => hfg i)
  have hAux : ∀ (xs : List Bool) (e : Bool),
      (listXor xs && e) = listXor (xs.map (fun b => b && e)) := by
    intro xs e; induction xs with
    | nil => simp [listXor]
    | cons b rest ih =>
      simp only [listXor, List.map_cons]
      rw [← ih]; cases b <;> cases listXor rest <;> cases e <;> rfl
  rw [hAux, List.map_map]
  symm
  congr 1
  refine hReidx (B.map (fun b => polyMul b E)).length B.length hLen _ _ (fun i => ?_)
  simp only [Function.comp_apply]
  have hGet : (B.map (fun b => polyMul b E)).get i = polyMul (B.get ⟨i.val, by omega⟩) E := by
    simp [List.get_eq_getElem, List.getElem_map]
  rw [hGet]
  by_cases hwi : w ⟨i.val, by omega⟩ = true
  · simp [hwi, polyEval_mul]
  · simp [hwi, polyEval_zero]

/-- **LINEAR-MAP SUPPORT-RESTRICTION RANK MONOTONICITY (`inPolySpan_mul_of_support_sub`):**
    If `supp(E) ⊆ supp(S)` (i.e. `∀ x, E(x) = true → S(x) = true`), then for ANY spanning list
    `B` for `{p · S : deg(p) ≤ D_M}`, the mapped list `B.map (· * E)` has the EXACT SAME
    cardinality `|B|` and spans `{p · E : deg(p) ≤ D_M}`! -/
theorem inPolySpan_mul_of_support_sub {n : Nat} {D_M : Nat} (E S : PolyF2 n) (B : List (PolyF2 n))
    (hSub : ∀ x : BitVecN n, polyEval E x = true → polyEval S x = true)
    (hSpanS : ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B (polyMul p S)) :
    ∃ B' : List (PolyF2 n), B'.length = B.length ∧
      ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B' (polyMul p E) := by
  refine ⟨B.map (fun b => polyMul b E), List.length_map .., fun p hDegP => ?_⟩
  rcases hSpanS p hDegP with ⟨w, hw⟩
  refine ⟨fun i => w ⟨i.val, by have h := i.isLt; simp only [List.length_map] at h; exact h⟩, ?_⟩
  rw [← polyMul_polyLinComb_right B w E, ← hw, polyMul_assoc]
  have hSE : polyMul S E = E := by
    apply polyEval_inj; intro x; rw [polyEval_mul]
    cases hEx : polyEval E x with
    | false => simp
    | true => rw [hSub x hEx]; rfl
  rw [hSE]

theorem inPolySpan_append_left {n : Nat} (B1 B2 : List (PolyF2 n)) (p : PolyF2 n)
    (hp : InPolySpan B1 p) : InPolySpan (B1 ++ B2) p := by
  rcases hp with ⟨w, rfl⟩
  let w' : BitVecN (B1 ++ B2).length := fun i =>
    if h : i.val < B1.length then w ⟨i.val, h⟩ else false
  refine ⟨w', ?_⟩
  apply polyEval_inj; intro x
  unfold polyLinComb
  rw [polyEval_listPolyAdd, polyEval_listPolyAdd, List.map_map, List.map_map]
  have hSplit : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
      (List.finRange (a + b)).map f =
      (List.finRange a).map (fun i => f ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun j => f ⟨a + j.val, by omega⟩) := by
    intro a b f
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
                 List.length_finRange]
      by_cases hka : k < a
      · simp only [hka, ↓reduceDIte]; congr 1
      · simp only [hka, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega
  have hLen : (B1 ++ B2).length = B1.length + B2.length := List.length_append ..
  have hReidx : ∀ (m k : Nat) (hmk : m = k) (f : Fin m → Bool) (g : Fin k → Bool),
      (∀ i : Fin m, f i = g ⟨i.val, by omega⟩) →
      (List.finRange m).map f = (List.finRange k).map g := by
    intro m k hmk; subst hmk; intro f g hfg; exact List.map_congr_left (fun i _ => hfg i)
  have hStep0 : (List.finRange (B1 ++ B2).length).map
        ((fun q => polyEval q x) ∘ fun i => if w' i = true then (B1 ++ B2).get i else polyZero) =
      (List.finRange (B1.length + B2.length)).map
        (fun i => polyEval (if w' ⟨i.val, by omega⟩ = true then (B1 ++ B2).get ⟨i.val, by omega⟩ else polyZero) x) :=
    hReidx (B1 ++ B2).length (B1.length + B2.length) hLen _ _ (fun _ => rfl)
  rw [hStep0, hSplit B1.length B2.length, listXor_append]
  have hPart1 : (List.finRange B1.length).map (fun i =>
      polyEval (if w' ⟨i.val, by omega⟩ = true then (B1 ++ B2).get ⟨i.val, by omega⟩ else polyZero) x) =
      (List.finRange B1.length).map ((fun q => polyEval q x) ∘ fun i => if w i = true then B1.get i else polyZero) := by
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply, w', i.isLt, ↓reduceDIte]
    have hGet : (B1 ++ B2).get ⟨i.val, by omega⟩ = B1.get i := by
      simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
    rw [hGet]
  have hPart2 : (List.finRange B2.length).map (fun j =>
      polyEval (if w' ⟨B1.length + j.val, by omega⟩ = true then (B1 ++ B2).get ⟨B1.length + j.val, by omega⟩ else polyZero) x) =
      (List.finRange B2.length).map (fun _ => false) := by
    apply List.map_congr_left; intro j _
    have hNot : ¬ (B1.length + j.val < B1.length) := by omega
    simp [w', hNot, polyEval_zero]
  rw [hPart1, hPart2, listXor_const_false, Bool.xor_false]

theorem inPolySpan_append_right {n : Nat} (B1 B2 : List (PolyF2 n)) (p : PolyF2 n)
    (hp : InPolySpan B2 p) : InPolySpan (B1 ++ B2) p := by
  rcases hp with ⟨w, rfl⟩
  let w' : BitVecN (B1 ++ B2).length := fun i =>
    if h : i.val < B1.length then false
    else w ⟨i.val - B1.length, by have hi := i.isLt; simp only [List.length_append] at hi; omega⟩
  refine ⟨w', ?_⟩
  apply polyEval_inj; intro x
  unfold polyLinComb
  rw [polyEval_listPolyAdd, polyEval_listPolyAdd, List.map_map, List.map_map]
  have hSplit : ∀ (a b : Nat) (f : Fin (a + b) → Bool),
      (List.finRange (a + b)).map f =
      (List.finRange a).map (fun i => f ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun j => f ⟨a + j.val, by omega⟩) := by
    intro a b f
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
                 List.length_finRange]
      by_cases hka : k < a
      · simp only [hka, ↓reduceDIte]; congr 1
      · simp only [hka, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega
  have hLen : (B1 ++ B2).length = B1.length + B2.length := List.length_append ..
  have hReidx : ∀ (m k : Nat) (hmk : m = k) (f : Fin m → Bool) (g : Fin k → Bool),
      (∀ i : Fin m, f i = g ⟨i.val, by omega⟩) →
      (List.finRange m).map f = (List.finRange k).map g := by
    intro m k hmk; subst hmk; intro f g hfg; exact List.map_congr_left (fun i _ => hfg i)
  have hStep0 : (List.finRange (B1 ++ B2).length).map
        ((fun q => polyEval q x) ∘ fun i => if w' i = true then (B1 ++ B2).get i else polyZero) =
      (List.finRange (B1.length + B2.length)).map
        (fun i => polyEval (if w' ⟨i.val, by omega⟩ = true then (B1 ++ B2).get ⟨i.val, by omega⟩ else polyZero) x) :=
    hReidx (B1 ++ B2).length (B1.length + B2.length) hLen _ _ (fun _ => rfl)
  rw [hStep0, hSplit B1.length B2.length, listXor_append]
  have hPart1 : (List.finRange B1.length).map (fun i =>
      polyEval (if w' ⟨i.val, by omega⟩ = true then (B1 ++ B2).get ⟨i.val, by omega⟩ else polyZero) x) =
      (List.finRange B1.length).map (fun _ => false) := by
    apply List.map_congr_left; intro i _
    simp [w', i.isLt, polyEval_zero]
  have hPart2 : (List.finRange B2.length).map (fun j =>
      polyEval (if w' ⟨B1.length + j.val, by omega⟩ = true then (B1 ++ B2).get ⟨B1.length + j.val, by omega⟩ else polyZero) x) =
      (List.finRange B2.length).map ((fun q => polyEval q x) ∘ fun j => if w j = true then B2.get j else polyZero) := by
    apply List.map_congr_left; intro j _
    have hNot : ¬ (B1.length + j.val < B1.length) := by omega
    simp only [Function.comp_apply, w', hNot, ↓reduceDIte]
    have hSub : B1.length + j.val - B1.length = j.val := by omega
    have hFin : (⟨B1.length + j.val - B1.length, by omega⟩ : Fin B2.length) = j := Fin.ext hSub
    have hGet : (B1 ++ B2).get ⟨B1.length + j.val, by omega⟩ = B2.get j := by
      simp [List.get_eq_getElem, List.getElem_append_right (by omega : B1.length ≤ B1.length + j.val), hSub]
    rw [hFin, hGet]
  rw [hPart1, hPart2, listXor_const_false, Bool.false_xor]

/-- **GENERAL UNION-OF-SUBSETS MULTIPLICATION-RANK BOUND (`mul_span_of_union_cover`):**
    If `supp(E) ⊆ ⋃_{S ∈ Ss} supp(S)` and every `S ∈ Ss` has multiplication-map rank `≤ r` on
    degree-`≤ D_M` polynomials, then `E` has multiplication-map rank `≤ Ss.length * r`! -/
theorem mul_span_of_union_cover {n : Nat} {D_M r : Nat} :
    ∀ (Ss : List (PolyF2 n)) (E : PolyF2 n),
      (∀ x : BitVecN n, polyEval E x = true → ∃ S ∈ Ss, polyEval S x = true) →
      (∀ S ∈ Ss, ∃ B : List (PolyF2 n), B.length ≤ r ∧
        ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B (polyMul p S)) →
      ∃ B : List (PolyF2 n), B.length ≤ Ss.length * r ∧
        ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B (polyMul p E)
  | [], E, hCov, _ => by
    have hE0 : E = polyZero := by
      apply polyEval_inj; intro x; rw [polyEval_zero]
      cases h : polyEval E x with
      | false => rfl
      | true => rcases hCov x h with ⟨_, hMem, _⟩; cases hMem
    refine ⟨[], by simp, fun p _ => ?_⟩
    rw [hE0, polyMul_zero_right]; exact inPolySpan_zero []
  | S :: rest, E, hCov, hRanks => by
    -- Partition E into E1 := E · S (supported in S) and E2 := E · (1 + S) (covered by rest)
    let E1 : PolyF2 n := polyMul E S
    let E2 : PolyF2 n := polyMul E (polyAdd polyOne S)
    have hEsplit : E = polyAdd E1 E2 := by
      apply polyEval_inj; intro x
      simp only [E1, E2, polyEval_add, polyEval_mul, polyEval_one]
      cases polyEval E x <;> cases polyEval S x <;> rfl
    have hSub1 : ∀ x : BitVecN n, polyEval E1 x = true → polyEval S x = true := by
      intro x hx; simp only [E1, polyEval_mul, Bool.and_eq_true] at hx; exact hx.2
    have hCov2 : ∀ x : BitVecN n, polyEval E2 x = true → ∃ T ∈ rest, polyEval T x = true := by
      intro x hx
      simp only [E2, polyEval_mul, polyEval_add, polyEval_one, Bool.and_eq_true] at hx
      have hSxF : polyEval S x = false := by cases h : polyEval S x <;> simp_all
      rcases hCov x hx.1 with ⟨T, hTmem, hTx⟩
      cases hTmem with
      | head => rw [hSxF] at hTx; cases hTx
      | tail _ hTrest => exact ⟨T, hTrest, hTx⟩
    rcases hRanks S (List.Mem.head _) with ⟨BS, hBSlen, hBSspan⟩
    rcases inPolySpan_mul_of_support_sub E1 S BS hSub1 hBSspan with ⟨B1, hB1len, hB1span⟩
    rcases mul_span_of_union_cover rest E2 hCov2 (fun T hT => hRanks T (List.Mem.tail _ hT)) with
      ⟨B2, hB2len, hB2span⟩
    refine ⟨B1 ++ B2, ?_, fun p hDegP => ?_⟩
    · simp only [List.length_append, List.length_cons]
      have hMulSucc : (rest.length + 1) * r = r + rest.length * r := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hMulSucc]; omega
    · rw [hEsplit, polyMul_add_right]
      exact inPolySpan_add
        (inPolySpan_append_left B1 B2 _ (hB1span p hDegP))
        (inPolySpan_append_right B1 B2 _ (hB2span p hDegP))

/-- A line of a mixed bipolar depth-3 parity system (`Π_3^⊕ ∪ Σ_3^⊕`):
    - `cnfXor cs`: `⋀_{C ∈ cs} (⋁_{ℓ ∈ C} (ℓ = b))` (`Π_3^⊕`, arbitrary bottom fan-in),
    - `dnfXor ds`: `⋁_{A ∈ ds} (⋀_{ℓ ∈ A} (ℓ = b))` (`Σ_3^⊕`, arbitrary bottom fan-in).
    `Res(⊕)` is the strict special case `cnfXor [C]` (`topFanIn = 1`). -/
inductive BipolarDepth3Line (n : Nat) where
  | cnfXor (cs : List (LinClause n)) : BipolarDepth3Line n
  | dnfXor (ds : List (LinConj n))   : BipolarDepth3Line n

def BipolarDepth3Line.eval {n : Nat} : BipolarDepth3Line n → BitVecN n → Bool
  | .cnfXor cs, x => cs.all (fun C => evalLinClause C x)
  | .dnfXor ds, x => ds.any (fun A => evalLinConj A x)

def BipolarDepth3Line.topFanIn {n : Nat} : BipolarDepth3Line n → Nat
  | .cnfXor cs => cs.length
  | .dnfXor ds => ds.length

theorem polyDegLe_listPolyMul_const {n : Nat} (ps : List (PolyF2 n)) (δ : Nat)
    (hDeg : ∀ p ∈ ps, polyDegLe p δ) :
    polyDegLe (listPolyMul ps) (ps.length * δ) := by
  induction ps with
  | nil => simpa [listPolyMul] using polyDegLe_one (n := n) 0
  | cons p rest ih =>
    simp only [listPolyMul, List.length_cons]
    have hMul := polyDegLe_polyMul (hDeg p (List.Mem.head _)) (ih (fun q hq => hDeg q (List.Mem.tail _ hq)))
    have hEq : δ + rest.length * δ = (rest.length + 1) * δ := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rwa [hEq] at hMul

/-- Helper: any subspace with `¬ (card ≤ 2^δ)` has exact codimension `≥ δ + 1` (`2^(δ+1) ≤ card`). -/
theorem subspace_card_ge_pow_succ_of_gt {n : Nat} (I : F2Subspace n) (δ : Nat)
    (hGt : ¬ (I.card ≤ 2 ^ δ)) : 2 ^ (δ + 1) ≤ I.card := by
  rcases subspace_pivot_columns I with ⟨P0, hCard, _⟩
  rw [hCard] at hGt ⊢
  have hPowMono : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := by
    intro a b hab
    have hRec : ∀ d : Nat, 2 ^ a ≤ 2 ^ (a + d) := by
      intro d; induction d with
      | zero => exact Nat.le_refl _
      | succ d ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega
    have hEq : b = a + (b - a) := by omega
    rw [hEq]; exact hRec (b - a)
  have hLt : δ < maskWeight P0 := by
    apply Classical.byContradiction; intro hNot
    exact hGt (hPowMono (maskWeight P0) δ (by omega))
  exact hPowMono (δ + 1) (maskWeight P0) (by omega)

/-- **DETERMINISTIC ZERO-RANDOMNESS PROXY FOR `Π_3^⊕` (`CNF ∘ XOR`) LINES:**
    For EVERY `cs : List (LinClause n)` of top fan-in `t = cs.length`, dropping high-codim clauses
    (`card > 2^δ`) produces a deterministic proxy `P` of degree `≤ cs.length * δ` whose error
    `E = P + falsPoly(eval (cnfXor cs))` has multiplication-map rank `≤ cs.length * binomSum (n - (δ + 1)) D_M`! -/
theorem bipolar_cnfXor_deterministic_proxy {n : Nat} (cs : List (LinClause n)) (δ D_M : Nat) :
    ∃ (P : PolyF2 n) (B : List (PolyF2 n)),
      polyDegLe P (cs.length * δ) ∧
      B.length ≤ cs.length * binomSum (n - (δ + 1)) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M →
        InPolySpan B (polyMul p (polyAdd P (falsPoly (BipolarDepth3Line.eval (.cnfXor cs))))) := by
  let termPoly : LinClause n → PolyF2 n := fun C =>
    if (clauseSubspace C).card ≤ 2 ^ δ then
      polyAdd polyOne (falsPoly (evalLinClause C))
    else polyOne
  let P : PolyF2 n := polyAdd polyOne (listPolyMul (cs.map termPoly))
  have hDegP : polyDegLe P (cs.length * δ) := by
    refine polyDegLe_add (polyDegLe_one _) ?_
    have hMapDeg := polyDegLe_listPolyMul_const (cs.map termPoly) δ (fun q hq => by
      simp only [List.mem_map] at hq; rcases hq with ⟨C, _, rfl⟩
      simp only [termPoly]
      split
      · rename_i hLe
        exact polyDegLe_add (polyDegLe_one δ) (linClause_falsPoly_degLe_rank C δ hLe)
      · exact polyDegLe_one δ)
    rwa [List.length_map] at hMapDeg
  -- High-codim clauses cover the entire error support of `E = P + falsPoly(cnfXor cs)`!
  let highCs : List (LinClause n) := cs.filter (fun C => !(decide ((clauseSubspace C).card ≤ 2 ^ δ)))
  let Ss : List (PolyF2 n) := highCs.map (fun C => falsPoly (evalLinClause C))
  have hHighLen : highCs.length ≤ cs.length := List.length_filter_le ..
  have hCov : ∀ x : BitVecN n,
      polyEval (polyAdd P (falsPoly (BipolarDepth3Line.eval (.cnfXor cs)))) x = true →
      ∃ S ∈ Ss, polyEval S x = true := by
    intro x hErr
    simp only [P, polyEval_add, polyEval_one, polyEval_listPolyMul, polyEval_falsPoly,
               BipolarDepth3Line.eval, List.all_map] at hErr
    have hComp : cs.all ((fun p => polyEval p x) ∘ termPoly) = cs.all (fun C => polyEval (termPoly C) x) := rfl
    rw [hComp] at hErr
    have hDiff : cs.all (fun C => polyEval (termPoly C) x) ≠ cs.all (fun C => evalLinClause C x) := by
      intro hEq; rw [hEq] at hErr
      cases cs.all (fun C => evalLinClause C x) <;> simp at hErr
    -- Specifically, whenever evalLinClause C x = true, polyEval (termPoly C) x = true!
    have hImp : ∀ C ∈ cs, evalLinClause C x = true → polyEval (termPoly C) x = true := by
      intro C _ hCx
      simp only [termPoly]
      split
      · simp [polyEval_add, polyEval_one, polyEval_falsPoly, hCx]
      · simp [polyEval_one]
    have hFxFalse : cs.all (fun C => evalLinClause C x) = false := by
      cases hF : cs.all (fun C => evalLinClause C x) with
      | false => rfl
      | true =>
        have hPT : cs.all (fun C => polyEval (termPoly C) x) = true := by
          rw [List.all_eq_true]; intro C hC
          exact hImp C hC (List.all_eq_true.mp hF C hC)
        exact absurd (hPT.trans hF.symm) hDiff
    have hPTtrue : cs.all (fun C => polyEval (termPoly C) x) = true := by
      cases hP : cs.all (fun C => polyEval (termPoly C) x) with
      | true => rfl
      | false => exact absurd (hP.trans hFxFalse.symm) hDiff
    -- Extract C ∈ cs with evalLinClause C x = false
    have hExFalse : ∃ C ∈ cs, evalLinClause C x = false := by
      apply Classical.byContradiction; intro hNot
      have hAllT : cs.all (fun C => evalLinClause C x) = true := by
        rw [List.all_eq_true]; intro C hC
        cases hCx : evalLinClause C x with
        | true => rfl
        | false => exact absurd ⟨C, hC, hCx⟩ hNot
      rw [hAllT] at hFxFalse; cases hFxFalse
    rcases hExFalse with ⟨C, hCmem, hCxFalse⟩
    have hNotLow : ¬ ((clauseSubspace C).card ≤ 2 ^ δ) := by
      intro hLe
      have hTermT := List.all_eq_true.mp hPTtrue C hCmem
      simp only [termPoly, hLe, ↓reduceIte, polyEval_add, polyEval_one, polyEval_falsPoly, hCxFalse] at hTermT
      cases hTermT
    refine ⟨falsPoly (evalLinClause C), List.mem_map.mpr ⟨C, List.mem_filter.mpr ⟨hCmem, ?_⟩, rfl⟩, ?_⟩
    · simp [decide_eq_false hNotLow]
    · simp [polyEval_falsPoly, hCxFalse]
  have hRanks : ∀ S ∈ Ss, ∃ B : List (PolyF2 n), B.length ≤ binomSum (n - (δ + 1)) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B (polyMul p S) := by
    intro S hS
    simp only [Ss, List.mem_map] at hS
    rcases hS with ⟨C, hCfilt, rfl⟩
    have hGt : ¬ ((clauseSubspace C).card ≤ 2 ^ δ) := by
      have hB := (List.mem_filter.mp hCfilt).2
      intro hLe; rw [decide_eq_true hLe] at hB; cases hB
    exact mul_affine_codim_span_binom C (δ + 1) D_M (subspace_card_ge_pow_succ_of_gt _ δ hGt)
  rcases mul_span_of_union_cover Ss _ hCov hRanks with ⟨B, hBlen, hBspan⟩
  refine ⟨P, B, hDegP, ?_, hBspan⟩
  have hSsLen : Ss.length = highCs.length := List.length_map ..
  rw [hSsLen] at hBlen
  exact Nat.le_trans hBlen (Nat.mul_le_mul_right _ hHighLen)

/-- **DETERMINISTIC ZERO-RANDOMNESS PROXY FOR `Σ_3^⊕` (`DNF ∘ XOR`) LINES:**
    Exact De Morgan dual for `ds : List (LinConj n)` (unions of arbitrary-codim affine subspaces):
    dropping high-codim terms (`card > 2^δ`) produces a deterministic proxy `P` of degree
    `≤ ds.length * δ` whose error has multiplication-map rank `≤ ds.length * binomSum (n - (δ + 1)) D_M`! -/
theorem bipolar_dnfXor_deterministic_proxy {n : Nat} (ds : List (LinConj n)) (δ D_M : Nat) :
    ∃ (P : PolyF2 n) (B : List (PolyF2 n)),
      polyDegLe P (ds.length * δ) ∧
      B.length ≤ ds.length * binomSum (n - (δ + 1)) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M →
        InPolySpan B (polyMul p (polyAdd P (falsPoly (BipolarDepth3Line.eval (.dnfXor ds))))) := by
  let termPoly : LinConj n → PolyF2 n := fun A =>
    if (conjSubspace A).card ≤ 2 ^ δ then
      polyAdd polyOne (truePoly (evalLinConj A))
    else polyOne
  let P : PolyF2 n := listPolyMul (ds.map termPoly)
  have hDegP : polyDegLe P (ds.length * δ) := by
    have hMapDeg := polyDegLe_listPolyMul_const (ds.map termPoly) δ (fun q hq => by
      simp only [List.mem_map] at hq; rcases hq with ⟨A, _, rfl⟩
      simp only [termPoly]
      split
      · rename_i hLe
        exact polyDegLe_add (polyDegLe_one δ) (linConj_truePoly_degLe_rank A δ hLe)
      · exact polyDegLe_one δ)
    rwa [List.length_map] at hMapDeg
  let highDs : List (LinConj n) := ds.filter (fun A => !(decide ((conjSubspace A).card ≤ 2 ^ δ)))
  let Ss : List (PolyF2 n) := highDs.map (fun A => truePoly (evalLinConj A))
  have hHighLen : highDs.length ≤ ds.length := List.length_filter_le ..
  have hCov : ∀ x : BitVecN n,
      polyEval (polyAdd P (falsPoly (BipolarDepth3Line.eval (.dnfXor ds)))) x = true →
      ∃ S ∈ Ss, polyEval S x = true := by
    intro x hErr
    simp only [P, polyEval_add, polyEval_listPolyMul, polyEval_falsPoly,
               BipolarDepth3Line.eval, List.all_map] at hErr
    have hComp : ds.all ((fun p => polyEval p x) ∘ termPoly) = ds.all (fun A => polyEval (termPoly A) x) := rfl
    rw [hComp] at hErr
    have hImp : ∀ A ∈ ds, !(evalLinConj A x) = true → polyEval (termPoly A) x = true := by
      intro A _ hAF
      have hAxF : evalLinConj A x = false := by cases h : evalLinConj A x <;> simp_all
      simp only [termPoly]
      split
      · simp [polyEval_add, polyEval_one, polyEval_truePoly, hAxF]
      · simp [polyEval_one]
    have hFalsDiff : ds.all (fun A => polyEval (termPoly A) x) ≠ !(ds.any (fun A => evalLinConj A x)) := by
      intro hEq; rw [hEq] at hErr; simp at hErr
    have hAnyTrue : ds.any (fun A => evalLinConj A x) = true := by
      cases hAny : ds.any (fun A => evalLinConj A x) with
      | true => rfl
      | false =>
        have hPT : ds.all (fun A => polyEval (termPoly A) x) = true := by
          rw [List.all_eq_true]; intro A hA
          have hAF : evalLinConj A x = false := by
            cases hAx : evalLinConj A x with
            | false => rfl
            | true =>
              have hT : ds.any (fun A => evalLinConj A x) = true := List.any_eq_true.mpr ⟨A, hA, hAx⟩
              rw [hT] at hAny; cases hAny
          exact hImp A hA (by simp [hAF])
        rw [hAny] at hFalsDiff; exact absurd (hPT.trans rfl) hFalsDiff
    have hPTtrue : ds.all (fun A => polyEval (termPoly A) x) = true := by
      cases hP : ds.all (fun A => polyEval (termPoly A) x) with
      | true => rfl
      | false => rw [hAnyTrue] at hFalsDiff; exact absurd hP hFalsDiff
    rcases List.any_eq_true.mp hAnyTrue with ⟨A, hAmem, hAxTrue⟩
    have hNotLow : ¬ ((conjSubspace A).card ≤ 2 ^ δ) := by
      intro hLe
      have hTermT := List.all_eq_true.mp hPTtrue A hAmem
      simp only [termPoly, hLe, ↓reduceIte, polyEval_add, polyEval_one, polyEval_truePoly, hAxTrue] at hTermT
      cases hTermT
    refine ⟨truePoly (evalLinConj A), List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hAmem, ?_⟩, rfl⟩, ?_⟩
    · simp [decide_eq_false hNotLow]
    · simp [polyEval_truePoly, hAxTrue]
  have hRanks : ∀ S ∈ Ss, ∃ B : List (PolyF2 n), B.length ≤ binomSum (n - (δ + 1)) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M → InPolySpan B (polyMul p S) := by
    intro S hS
    simp only [Ss, List.mem_map] at hS
    rcases hS with ⟨A, hAfilt, rfl⟩
    have hGt : ¬ ((conjSubspace A).card ≤ 2 ^ δ) := by
      have hB := (List.mem_filter.mp hAfilt).2
      intro hLe; rw [decide_eq_true hLe] at hB; cases hB
    exact mul_linConj_codim_span_binom A (δ + 1) D_M (subspace_card_ge_pow_succ_of_gt _ δ hGt)
  rcases mul_span_of_union_cover Ss _ hCov hRanks with ⟨B, hBlen, hBspan⟩
  refine ⟨P, B, hDegP, ?_, hBspan⟩
  have hSsLen : Ss.length = highDs.length := List.length_map ..
  rw [hSsLen] at hBlen
  exact Nat.le_trans hBlen (Nat.mul_le_mul_right _ hHighLen)

theorem bipolar_depth3_line_deterministic_proxy {n : Nat} (L : BipolarDepth3Line n) (t δ D_M : Nat)
    (hFanIn : L.topFanIn ≤ t) :
    ∃ (P : PolyF2 n) (B : List (PolyF2 n)),
      polyDegLe P (t * δ) ∧
      B.length ≤ t * binomSum (n - (δ + 1)) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M →
        InPolySpan B (polyMul p (polyAdd P (falsPoly L.eval))) := by
  cases L with
  | cnfXor cs =>
    rcases bipolar_cnfXor_deterministic_proxy cs δ D_M with ⟨P, B, hDeg, hLen, hSpan⟩
    exact ⟨P, B, polyDegLe_mono hDeg (Nat.mul_le_mul_right δ hFanIn),
           Nat.le_trans hLen (Nat.mul_le_mul_right _ hFanIn), hSpan⟩
  | dnfXor ds =>
    rcases bipolar_dnfXor_deterministic_proxy ds δ D_M with ⟨P, B, hDeg, hLen, hSpan⟩
    exact ⟨P, B, polyDegLe_mono hDeg (Nat.mul_le_mul_right δ hFanIn),
           Nat.le_trans hLen (Nat.mul_le_mul_right _ hFanIn), hSpan⟩

/-- **Deterministic common-multiplier size lower bound for bounded-top-fan-in mixed bipolar
    depth-3 semantic systems `Π_3^⊕(t) ∪ Σ_3^⊕(t)` (`bipolar_depth3_bounded_topfanin_rank_bound`):**
    For EVERY unsatisfiable Boolean CNF `Φ` (max clause width `≤ w`), EVERY `U` of degree
    `≤ D_M` linearly independent modulo `PCDeriv (cnfPolys Φ) D` (`D_M + 3 * (t * δ) ≤ D`
    and `D_M + t * δ + w ≤ D`), and EVERY completely unrestricted `SemanticDagProof (cnfPolys Φ)`
    whose lines are arbitrary mixes of `Π_3^⊕(t)` (`CNF ∘ XOR`) and `Σ_3^⊕(t)` (`DNF ∘ XOR`)
    with top fan-in `≤ t` and ARBITRARY bottom fan-in:
      **`U.length ≤ pf.size * (t * binomSum (n - (δ + 1)) D_M)`**!
    Works deterministically (without random restrictions) at linear PC degree `D_M ≪ n / 2`. -/
theorem bipolar_depth3_bounded_topfanin_rank_bound {n : Nat} {Φ : List (BoolClause n)}
    {w D_M t δ D : Nat}
    (hWidth : ∀ C ∈ Φ, C.length ≤ w)
    (hD3 : D_M + 3 * (t * δ) ≤ D)
    (hDw : D_M + t * δ + w ≤ D)
    (U : List (PolyF2 n))
    (hDegU : ∀ u ∈ U, polyDegLe u D_M)
    (hIndep : PolyLinIndepMod (cnfPolys Φ) D U)
    (pf : SemanticDagProof (cnfPolys Φ))
    (rep : Fin pf.lines.length → BipolarDepth3Line n)
    (hRepEval : ∀ k, pf.lines.get k = (rep k).eval)
    (hRepFanIn : ∀ k, (rep k).topFanIn ≤ t) :
    U.length ≤ pf.size * (t * binomSum (n - (δ + 1)) D_M) := by
  have hAxiomDeg : ∀ f ∈ cnfPolys Φ, polyDegLe f w := by
    intro f hf; simp only [cnfPolys, List.mem_map] at hf
    rcases hf with ⟨C, hC, rfl⟩
    exact polyDegLe_mono (polyDegLe_boolClausePoly C) (hWidth C hC)
  let pair : Fin pf.lines.length → PolyF2 n × List (PolyF2 n) := fun k =>
    let ex := bipolar_depth3_line_deterministic_proxy (rep k) t δ D_M (hRepFanIn k)
    (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
  have hPairSpec : ∀ k,
      polyDegLe (pair k).1 (t * δ) ∧
      (pair k).2.length ≤ t * binomSum (n - (δ + 1)) D_M ∧
      ∀ p : PolyF2 n, polyDegLe p D_M →
        InPolySpan (pair k).2 (polyMul p (polyAdd (pair k).1 (falsPoly (rep k).eval))) := by
    intro k
    exact Classical.choose_spec (Classical.choose_spec (bipolar_depth3_line_deterministic_proxy (rep k) t δ D_M (hRepFanIn k)))
  have hBound := common_multiplier_size_lower_bound hAxiomDeg hD3 hDw U hDegU hIndep pf
    (fun k => (pair k).1)
    (fun k => (hPairSpec k).1)
    (fun k => (pair k).2)
    (fun k u hu => by rw [hRepEval k]; exact (hPairSpec k).2.2 u (hDegU u hu))
  have hSumLe : listSum (fun k => (pair k).2.length) (List.finRange pf.lines.length) ≤
                listSum (fun _ => t * binomSum (n - (δ + 1)) D_M) (List.finRange pf.lines.length) := by
    have hAux : ∀ xs : List (Fin pf.lines.length),
        listSum (fun k => (pair k).2.length) xs ≤
        listSum (fun _ => t * binomSum (n - (δ + 1)) D_M) xs := by
      intro xs; induction xs with
      | nil => exact Nat.le_refl 0
      | cons k rest ih => simp only [listSum]; have := (hPairSpec k).2.1; omega
    exact hAux (List.finRange pf.lines.length)
  rw [listSum_const, List.length_finRange] at hSumLe
  exact Nat.le_trans hBound hSumLe

theorem natBinom_absorption : ∀ (m d : Nat), (d + 1) * natBinom m (d + 1) = (m - d) * natBinom m d := by
  intro m; induction m with
  | zero => intro d; simp [natBinom]
  | succ m ih =>
    intro d; cases d with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_zero, Nat.one_mul]
      have hB1 : ∀ k : Nat, natBinom k 1 = k := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => simp [natBinom, ihk]; omega
      rw [hB1 (m + 1)]; simp [natBinom]
    | succ d =>
      simp only [natBinom]
      have h1 := ih (d + 1)
      have h2 := ih d
      by_cases hmd : d + 1 ≤ m
      · have hSub1 : m + 1 - (d + 1) = m - d := by omega
        have hSub2 : m - d = (m - (d + 1)) + 1 := by omega
        rw [hSub1, Nat.mul_add, Nat.mul_add]
        have hL1 : (d + 1 + 1) * natBinom m (d + 1) = (d + 1) * natBinom m (d + 1) + natBinom m (d + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hR2 : (m - d) * natBinom m (d + 1) = (m - (d + 1)) * natBinom m (d + 1) + natBinom m (d + 1) := by
          rw [hSub2, Nat.add_mul, Nat.one_mul]
        omega
      · have hGt : m < d + 1 := by omega
        have hZeroOfGt : ∀ (a b : Nat), a < b → natBinom a b = 0 := by
          intro a; induction a with
          | zero => intro b hb; cases b with | zero => omega | succ b => rfl
          | succ a iha =>
            intro b hb; cases b with
            | zero => omega
            | succ b => simp only [natBinom, iha b (by omega), iha (b + 1) (by omega)]
        rw [hZeroOfGt m (d + 1) hGt, hZeroOfGt m (d + 2) (by omega)]
        by_cases hEq : m = d
        · subst hEq; simp
        · rw [hZeroOfGt m d (by omega)]; simp

theorem binomSum_succ_left (m D : Nat) :
    binomSum (m + 1) (D + 1) = binomSum m (D + 1) + binomSum m D := by
  unfold binomSum
  have hRec : ∀ k : Nat,
      listSum (fun j => natBinom (m + 1) j) (List.range (k + 2)) =
      listSum (fun j => natBinom m j) (List.range (k + 2)) +
      listSum (fun j => natBinom m j) (List.range (k + 1)) := by
    intro k; induction k with
    | zero =>
      have hR2 : List.range 2 = [0, 1] := rfl
      have hR1 : List.range 1 = [0] := rfl
      rw [hR2, hR1]
      simp only [listSum, natBinom]
      have h01 : natBinom m (0 + 1) = natBinom m 1 := rfl
      omega
    | succ k ih =>
      have hR3 : List.range (k + 3) = List.range (k + 2) ++ [k + 2] := List.range_succ
      have hR2 : List.range (k + 2) = List.range (k + 1) ++ [k + 1] := List.range_succ
      calc listSum (fun j => natBinom (m + 1) j) (List.range (k + 3))
          = listSum (fun j => natBinom (m + 1) j) (List.range (k + 2)) + natBinom (m + 1) (k + 2) := by
            rw [hR3, listSum_append]; simp [listSum]
        _ = (listSum (fun j => natBinom m j) (List.range (k + 2)) +
             listSum (fun j => natBinom m j) (List.range (k + 1))) +
            (natBinom m (k + 1) + natBinom m (k + 2)) := by rw [ih]; rfl
        _ = (listSum (fun j => natBinom m j) (List.range (k + 2)) + natBinom m (k + 2)) +
            (listSum (fun j => natBinom m j) (List.range (k + 1)) + natBinom m (k + 1)) := by omega
        _ = listSum (fun j => natBinom m j) (List.range (k + 3)) +
            listSum (fun j => natBinom m j) (List.range (k + 2)) := by
            rw [hR3, listSum_append, hR2, listSum_append]; simp [listSum]
  exact hRec D

theorem natBinom_le_binomSum (m D : Nat) : natBinom m D ≤ binomSum m D := by
  unfold binomSum
  rw [List.range_succ, listSum_append]
  simp only [listSum, Nat.add_zero]; omega

theorem binomSum_succ_right (m D : Nat) :
    binomSum m (D + 1) = binomSum m D + natBinom m (D + 1) := by
  unfold binomSum
  rw [List.range_succ, listSum_append]; simp [listSum]

/-- **1-STEP EXACT PASCAL GROWTH LOWER BOUND (`binomSum_one_step_growth`):**
    For ALL `m, D : Nat` with `D ≤ m`, `(m + 1 + D) * binomSum m D ≤ (m + 1) * binomSum (m + 1) D`! -/
theorem binomSum_one_step_growth (m D : Nat) (hDm : D ≤ m) :
    (m + 1 + D) * binomSum m D ≤ (m + 1) * binomSum (m + 1) D := by
  cases D with
  | zero =>
    have h0 : ∀ a : Nat, binomSum a 0 = 1 := fun a => by
      simp [binomSum, List.range_succ, listSum, natBinom]
    rw [h0 m, h0 (m + 1)]; omega
  | succ d =>
    have hAbs := natBinom_absorption m d
    have hLe : natBinom m d ≤ binomSum m d := natBinom_le_binomSum m d
    have hMulLe : (m - d) * natBinom m d ≤ (m - d) * binomSum m d := Nat.mul_le_mul_left _ hLe
    have hStep1 : (d + 1) * binomSum m (d + 1) ≤ (m + 1) * binomSum m d := by
      rw [binomSum_succ_right, Nat.mul_add, hAbs]
      have hSplit : (m + 1) * binomSum m d = (d + 1) * binomSum m d + (m - d) * binomSum m d := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hSplit]; omega
    rw [binomSum_succ_left, Nat.mul_add, Nat.add_mul]
    omega

/-- **PURE-`Nat` EXPONENTIAL RATIO BYPASSING `n / 2` (`binomSum_exp_ratio_sub_k`):**
    For ALL `n, D, k : Nat` with `1 ≤ D` and `D + k ≤ n`:
      **`(n + D)^k * binomSum (n - k) D ≤ n^k * binomSum n D`**!
    At ANY linear degree `D = c n` (even `D = n / 10 ≪ n / 2`!), `binomSum n D / binomSum (n - k) D ≥ (1 + c)^k = 2^{\Omega(c k)}`! -/
theorem binomSum_exp_ratio_sub_k :
    ∀ (k n D : Nat), D + k ≤ n →
      (n + D) ^ k * binomSum (n - k) D ≤ n ^ k * binomSum n D
  | 0, n, D, _ => by simp
  | k + 1, n, 0, _ => by
    have h0 : ∀ a : Nat, binomSum a 0 = 1 := fun a => by
      have hR1 : List.range 1 = [0] := rfl
      unfold binomSum; rw [hR1]; simp [listSum, natBinom]
    simp [h0]
  | k + 1, n, D + 1, hBound => by
    have hInd := binomSum_exp_ratio_sub_k k (n - 1) (D + 1) (by omega)
    have hStep := binomSum_one_step_growth (n - 1) (D + 1) (by omega)
    have hN1 : n - 1 + 1 = n := by omega
    rw [hN1] at hStep
    have hSub : n - 1 - k = n - (k + 1) := by omega
    rw [hSub] at hInd
    have hRatio1 : (n + (D + 1)) * (n - 1) ≤ n * (n - 1 + (D + 1)) := by
      have hL : (n + (D + 1)) * (n - 1) = (n - 1 + (D + 1)) * (n - 1) + (n - 1) := by
        rw [show n + (D + 1) = (n - 1 + (D + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hR : n * (n - 1 + (D + 1)) = (n - 1) * (n - 1 + (D + 1)) + (n - 1 + (D + 1)) := by
        calc n * (n - 1 + (D + 1)) = ((n - 1) + 1) * (n - 1 + (D + 1)) := by rw [hN1]
          _ = (n - 1) * (n - 1 + (D + 1)) + (n - 1 + (D + 1)) := by rw [Nat.add_mul, Nat.one_mul]
      rw [hL, hR, Nat.mul_comm (n - 1) (n - 1 + (D + 1))]; omega
    have hPowRatio : ∀ e : Nat, (n + (D + 1)) ^ e * (n - 1) ^ e ≤ n ^ e * (n - 1 + (D + 1)) ^ e := by
      intro e; induction e with
      | zero => simp
      | succ e ihe =>
        simp only [Nat.pow_succ]
        calc (n + (D + 1)) ^ e * (n + (D + 1)) * ((n - 1) ^ e * (n - 1))
            = ((n + (D + 1)) ^ e * (n - 1) ^ e) * ((n + (D + 1)) * (n - 1)) := by ac_rfl
          _ ≤ (n ^ e * (n - 1 + (D + 1)) ^ e) * (n * (n - 1 + (D + 1))) := Nat.mul_le_mul ihe hRatio1
          _ = n ^ e * n * ((n - 1 + (D + 1)) ^ e * (n - 1 + (D + 1))) := by ac_rfl
    have hPos : 0 < (n - 1 + (D + 1)) ^ k := pow_pos_of_pos (by omega)
    have hChain : (n - 1 + (D + 1)) ^ k * ((n + (D + 1)) ^ (k + 1) * binomSum (n - (k + 1)) (D + 1)) ≤
                  (n - 1 + (D + 1)) ^ k * (n ^ (k + 1) * binomSum n (D + 1)) := by
      calc (n - 1 + (D + 1)) ^ k * ((n + (D + 1)) ^ (k + 1) * binomSum (n - (k + 1)) (D + 1))
          = (n + (D + 1)) ^ k * (n + (D + 1)) * ((n - 1 + (D + 1)) ^ k * binomSum (n - (k + 1)) (D + 1)) := by
            rw [Nat.pow_succ]; ac_rfl
        _ ≤ (n + (D + 1)) ^ k * (n + (D + 1)) * ((n - 1) ^ k * binomSum (n - 1) (D + 1)) :=
            Nat.mul_le_mul_left _ hInd
        _ = ((n + (D + 1)) ^ k * (n - 1) ^ k) * ((n + (D + 1)) * binomSum (n - 1) (D + 1)) := by ac_rfl
        _ ≤ (n ^ k * (n - 1 + (D + 1)) ^ k) * (n * binomSum n (D + 1)) :=
            Nat.mul_le_mul (hPowRatio k) hStep
        _ = (n - 1 + (D + 1)) ^ k * (n ^ (k + 1) * binomSum n (D + 1)) := by
            rw [Nat.pow_succ]; ac_rfl
    exact Nat.le_of_mul_le_mul_left hChain hPos

/-- Integer list summation. -/
def listIntSum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: rest => f a + listIntSum f rest

theorem listIntSum_map {α β : Type} (f : β → Int) (g : α → β) (xs : List α) :
    listIntSum f (xs.map g) = listIntSum (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, listIntSum, ih]

theorem listIntSum_congr {α : Type} (f g : α → Int) (xs : List α)
    (h : ∀ a ∈ xs, f a = g a) : listIntSum f xs = listIntSum g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [listIntSum, h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]

def addF3 (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

def negF3 (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩

def subF3 (a b : Fin 3) : Fin 3 := addF3 a (negF3 b)

def mulF3 (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by omega)⟩

theorem addF3_comm (a b : Fin 3) : addF3 a b = addF3 b a := by revert a b; decide

theorem addF3_assoc (a b c : Fin 3) : addF3 (addF3 a b) c = addF3 a (addF3 b c) := by revert a b c; decide

theorem addF3_zero_left (a : Fin 3) : addF3 0 a = a := by revert a; decide

theorem addF3_zero_right (a : Fin 3) : addF3 a 0 = a := by revert a; decide

theorem subF3_self (a : Fin 3) : subF3 a a = 0 := by revert a; decide

theorem subF3_add_cancel (a b : Fin 3) : addF3 (subF3 a b) b = a := by revert a b; decide

theorem addF3_sub_cancel (a b : Fin 3) : subF3 (addF3 a b) b = a := by revert a b; decide

theorem negF3_add (a b : Fin 3) : negF3 (addF3 a b) = addF3 (negF3 a) (negF3 b) := by revert a b; decide

theorem mulF3_comm (a b : Fin 3) : mulF3 a b = mulF3 b a := by revert a b; decide

theorem mulF3_one_left (a : Fin 3) : mulF3 1 a = a := by revert a; decide

theorem mulF3_zero_left (a : Fin 3) : mulF3 0 a = 0 := by revert a; decide

theorem mulF3_add_left (a b c : Fin 3) : mulF3 (addF3 a b) c = addF3 (mulF3 a c) (mulF3 b c) := by revert a b c; decide

theorem mulF3_neg_left (a b : Fin 3) : mulF3 (negF3 a) b = negF3 (mulF3 a b) := by revert a b; decide

/-- The 4-element finite field `𝔽_4 = 𝔽_2[ω] / (ω^2 + ω + 1)` (`char 2`, `ω^3 = 1`). -/
inductive F4 where
  | zero
  | one
  | omega
  | omega2
  deriving DecidableEq, BEq

def F4.add : F4 → F4 → F4
  | .zero, x => x
  | x, .zero => x
  | .one, .one => .zero
  | .one, .omega => .omega2
  | .one, .omega2 => .omega
  | .omega, .one => .omega2
  | .omega, .omega => .zero
  | .omega, .omega2 => .one
  | .omega2, .one => .omega
  | .omega2, .omega => .one
  | .omega2, .omega2 => .zero

def F4.mul : F4 → F4 → F4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, x => x
  | x, .one => x
  | .omega, .omega => .omega2
  | .omega, .omega2 => .one
  | .omega2, .omega => .one
  | .omega2, .omega2 => .omega

def powOmega (a : Fin 3) : F4 :=
  if a.val = 0 then .one else if a.val = 1 then .omega else .omega2

def boolToF4 (b : Bool) : F4 := if b then .one else .zero

theorem F4.add_comm (a b : F4) : F4.add a b = F4.add b a := by cases a <;> cases b <;> rfl

theorem F4.add_assoc (a b c : F4) : F4.add (F4.add a b) c = F4.add a (F4.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem F4.add_zero_left (a : F4) : F4.add .zero a = a := by cases a <;> rfl

theorem F4.add_zero_right (a : F4) : F4.add a .zero = a := by cases a <;> rfl

theorem F4.mul_comm (a b : F4) : F4.mul a b = F4.mul b a := by cases a <;> cases b <;> rfl

theorem F4.mul_assoc (a b c : F4) : F4.mul (F4.mul a b) c = F4.mul a (F4.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem F4.mul_one_left (a : F4) : F4.mul .one a = a := by cases a <;> rfl

theorem F4.mul_one_right (a : F4) : F4.mul a .one = a := by cases a <;> rfl

theorem F4.mul_zero_left (a : F4) : F4.mul .zero a = .zero := by cases a <;> rfl

theorem F4.mul_zero_right (a : F4) : F4.mul a .zero = .zero := by cases a <;> rfl

theorem F4.mul_add_left (a b c : F4) : F4.mul (F4.add a b) c = F4.add (F4.mul a c) (F4.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem F4.mul_add_right (a b c : F4) : F4.mul a (F4.add b c) = F4.add (F4.mul a b) (F4.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem powOmega_add (a b : Fin 3) : powOmega (addF3 a b) = F4.mul (powOmega a) (powOmega b) := by
  revert a b; decide

theorem powOmega_sum_all (d : Fin 3) :
    F4.add (powOmega (mulF3 0 d)) (F4.add (powOmega (mulF3 1 d)) (powOmega (mulF3 2 d))) =
    if d == 0 then .one else .zero := by revert d; decide

theorem F4.mul_powOmega_fix_zero (d : Fin 3) (hd : d ≠ 0) (s : F4)
    (hFix : F4.mul (powOmega d) s = s) : s = .zero := by
  rcases d with ⟨v, hv⟩
  match v with
  | 0 => exact absurd rfl hd
  | 1 => cases s <;> cases hFix <;> rfl
  | 2 => cases s <;> cases hFix <;> rfl

theorem boolToF4_xor (a b : Bool) : boolToF4 (xor a b) = F4.add (boolToF4 a) (boolToF4 b) := by
  cases a <;> cases b <;> rfl

theorem boolToF4_and (a b : Bool) : boolToF4 (a && b) = F4.mul (boolToF4 a) (boolToF4 b) := by
  cases a <;> cases b <;> rfl

def listSumF4 {α : Type} (f : α → F4) : List α → F4
  | [] => .zero
  | x :: xs => F4.add (f x) (listSumF4 f xs)

def listSumF3 {α : Type} (f : α → Fin 3) : List α → Fin 3
  | [] => 0
  | x :: xs => addF3 (f x) (listSumF3 f xs)

theorem listSumF4_append {α : Type} (f : α → F4) (xs ys : List α) :
    listSumF4 f (xs ++ ys) = F4.add (listSumF4 f xs) (listSumF4 f ys) := by
  induction xs with
  | nil => simp [listSumF4, F4.add_zero_left]
  | cons x rest ih => simp only [List.cons_append, listSumF4, ih, F4.add_assoc]

theorem listSumF4_map {α β : Type} (f : β → F4) (g : α → β) (xs : List α) :
    listSumF4 f (xs.map g) = listSumF4 (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, listSumF4, ih]

theorem listSumF4_add {α : Type} (f g : α → F4) (xs : List α) :
    listSumF4 (fun x => F4.add (f x) (g x)) xs = F4.add (listSumF4 f xs) (listSumF4 g xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumF4, ih]
    rw [F4.add_assoc, ← F4.add_assoc (g x), F4.add_comm (g x) (listSumF4 f rest), F4.add_assoc, ← F4.add_assoc]

theorem listSumF4_mul_left {α : Type} (c : F4) (f : α → F4) (xs : List α) :
    listSumF4 (fun x => F4.mul c (f x)) xs = F4.mul c (listSumF4 f xs) := by
  induction xs with
  | nil => exact (F4.mul_zero_right c).symm
  | cons _ _ ih => simp only [listSumF4, ih, F4.mul_add_right]

theorem listSumF4_mul_right {α : Type} (f : α → F4) (c : F4) (xs : List α) :
    listSumF4 (fun x => F4.mul (f x) c) xs = F4.mul (listSumF4 f xs) c := by
  induction xs with
  | nil => exact (F4.mul_zero_left c).symm
  | cons _ _ ih => simp only [listSumF4, ih, F4.mul_add_left]

theorem listSumF4_swap {α β : Type} (f : α → β → F4) (xs : List α) (ys : List β) :
    listSumF4 (fun x => listSumF4 (fun y => f x y) ys) xs =
    listSumF4 (fun y => listSumF4 (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp only [listSumF4, F4.add_zero_left]; exact ih
  | cons _ _ ih => simp only [listSumF4, ih]; rw [← listSumF4_add]

theorem listSumF4_congr {α : Type} (f g : α → F4) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : listSumF4 f xs = listSumF4 g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumF4, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSumF4_zero_of_all {α : Type} (f : α → F4) (xs : List α)
    (h : ∀ x ∈ xs, f x = .zero) : listSumF4 f xs = .zero := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumF4, h x (List.Mem.head _), F4.add_zero_left]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

theorem listSumF4_ite_unique {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (hNd : xs.Nodup) (a : α) (ha : a ∈ xs) (v : F4) :
    listSumF4 (fun x => if x == a then v else .zero) xs = v := by
  induction xs with
  | nil => nomatch ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hNd
    simp only [listSumF4]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte]
      have hRest0 : listSumF4 (fun y => if y == x then v else .zero) rest = .zero := by
        refine listSumF4_zero_of_all _ rest (fun y hy => ?_)
        have hne : y ≠ x := fun h => hNd.1 (h ▸ hy)
        have hbf : (y == x) = false := by
          cases hb : (y == x) with | false => rfl | true => exact absurd (eq_of_beq hb) hne
        simp [hbf]
      rw [hRest0, F4.add_zero_right]
    · have hbf : (x == a) = false := by
        cases hb : (x == a) with | false => rfl | true => exact absurd (eq_of_beq hb) hxa
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, F4.add_zero_left]
      cases ha with
      | head => exact absurd rfl hxa
      | tail _ hTail => exact ih hNd.2 hTail

theorem listSumF3_map {α β : Type} (f : β → Fin 3) (g : α → β) (xs : List α) :
    listSumF3 f (xs.map g) = listSumF3 (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, listSumF3, ih]

theorem listSumF3_add {α : Type} (f g : α → Fin 3) (xs : List α) :
    listSumF3 (fun x => addF3 (f x) (g x)) xs = addF3 (listSumF3 f xs) (listSumF3 g xs) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumF3, ih]
    rw [addF3_assoc, ← addF3_assoc (g x), addF3_comm (g x) (listSumF3 f rest), addF3_assoc, ← addF3_assoc]

theorem listSumF3_swap {α β : Type} (f : α → β → Fin 3) (xs : List α) (ys : List β) :
    listSumF3 (fun x => listSumF3 (fun y => f x y) ys) xs =
    listSumF3 (fun y => listSumF3 (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp only [listSumF3, addF3_zero_left]; exact ih
  | cons _ _ ih => simp only [listSumF3, ih]; rw [← listSumF3_add]

theorem listSumF3_congr {α : Type} (f g : α → Fin 3) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : listSumF3 f xs = listSumF3 g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumF3, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSumF3_zero_of_all {α : Type} (f : α → Fin 3) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) : listSumF3 f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumF3, h x (List.Mem.head _), addF3_zero_left]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

theorem listSumF3_ite_unique {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (hNd : xs.Nodup) (a : α) (ha : a ∈ xs) (v : Fin 3) :
    listSumF3 (fun x => if x == a then v else 0) xs = v := by
  induction xs with
  | nil => nomatch ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hNd
    simp only [listSumF3]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte]
      have hRest0 : listSumF3 (fun y => if y == x then v else 0) rest = 0 := by
        refine listSumF3_zero_of_all _ rest (fun y hy => ?_)
        have hne : y ≠ x := fun h => hNd.1 (h ▸ hy)
        have hbf : (y == x) = false := by
          cases hb : (y == x) with | false => rfl | true => exact absurd (eq_of_beq hb) hne
        simp [hbf]
      rw [hRest0, addF3_zero_right]
    · have hbf : (x == a) = false := by
        cases hb : (x == a) with | false => rfl | true => exact absurd (eq_of_beq hb) hxa
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, addF3_zero_left]
      cases ha with
      | head => exact absurd rfl hxa
      | tail _ hTail => exact ih hNd.2 hTail

abbrev Exp3 (m : Nat) := Fin m → Fin 3

def beqExp3 {m : Nat} (a b : Exp3 m) : Bool :=
  (List.finRange m).all (fun i => a i == b i)

theorem beqExp3_eq_true_iff {m : Nat} (a b : Exp3 m) : beqExp3 a b = true ↔ a = b := by
  simp only [beqExp3, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h; funext i; exact h i (List.mem_finRange i)
  · intro h i _; rw [h]

instance {m : Nat} : BEq (Exp3 m) where beq := beqExp3

instance {m : Nat} : LawfulBEq (Exp3 m) where
  eq_of_beq := fun {a b} h => (beqExp3_eq_true_iff a b).mp h
  rfl := fun {a} => (beqExp3_eq_true_iff a a).mpr rfl

def zeroExp3 (m : Nat) : Exp3 m := fun _ => 0

def addExp3 {m : Nat} (a b : Exp3 m) : Exp3 m := fun i => addF3 (a i) (b i)

def negExp3 {m : Nat} (a : Exp3 m) : Exp3 m := fun i => negF3 (a i)

def subExp3 {m : Nat} (a b : Exp3 m) : Exp3 m := fun i => subF3 (a i) (b i)

def setExp3 {m : Nat} (a : Exp3 m) (i : Fin m) (val : Fin 3) : Exp3 m :=
  fun j => if j == i then val else a j

def unitExp3 {m : Nat} (i : Fin m) (val : Fin 3) : Exp3 m := setExp3 (zeroExp3 m) i val

def consExp3 {m : Nat} (r : Fin 3) (v : Exp3 m) : Exp3 (m + 1) := fun i => Fin.cases r v i

def allExp3 : (m : Nat) → List (Exp3 m)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
    (allExp3 m).map (consExp3 0) ++ (allExp3 m).map (consExp3 1) ++ (allExp3 m).map (consExp3 2)

def exp3Weight : ∀ {m : Nat}, Exp3 m → Nat
  | 0, _ => 0
  | _ + 1, a => (if a 0 == 0 then 0 else 1) + exp3Weight (fun j => a j.succ)

def dotF3 : ∀ {m : Nat}, Exp3 m → Exp3 m → Fin 3
  | 0, _, _ => 0
  | _ + 1, a, b => addF3 (mulF3 (a 0) (b 0)) (dotF3 (fun j => a j.succ) (fun j => b j.succ))

theorem addExp3_comm {m : Nat} (a b : Exp3 m) : addExp3 a b = addExp3 b a := by
  funext i; exact addF3_comm (a i) (b i)

theorem addExp3_assoc {m : Nat} (a b c : Exp3 m) : addExp3 (addExp3 a b) c = addExp3 a (addExp3 b c) := by
  funext i; exact addF3_assoc (a i) (b i) (c i)

theorem addExp3_zero_left {m : Nat} (a : Exp3 m) : addExp3 (zeroExp3 m) a = a := by
  funext i; exact addF3_zero_left (a i)

theorem addExp3_zero_right {m : Nat} (a : Exp3 m) : addExp3 a (zeroExp3 m) = a := by
  funext i; exact addF3_zero_right (a i)

theorem subExp3_self {m : Nat} (a : Exp3 m) : subExp3 a a = zeroExp3 m := by
  funext i; exact subF3_self (a i)

theorem subExp3_add_cancel {m : Nat} (a b : Exp3 m) : addExp3 (subExp3 a b) b = a := by
  funext i; exact subF3_add_cancel (a i) (b i)

theorem addExp3_sub_cancel {m : Nat} (a b : Exp3 m) : subExp3 (addExp3 a b) b = a := by
  funext i; exact addF3_sub_cancel (a i) (b i)

theorem subExp3_eq_add_neg {m : Nat} (a b : Exp3 m) : subExp3 a b = addExp3 a (negExp3 b) := rfl

theorem setExp3_self {m : Nat} (a : Exp3 m) (i : Fin m) (val : Fin 3) :
    setExp3 a i val i = val := by simp [setExp3]

theorem setExp3_ne {m : Nat} (a : Exp3 m) (i j : Fin m) (val : Fin 3) (hne : j ≠ i) :
    setExp3 a i val j = a j := by
  simp only [setExp3]
  have hb : (j == i) = false := by
    cases h : (j == i) with | false => rfl | true => exact absurd (eq_of_beq h) hne
  simp [hb]

theorem mem_allExp3 : ∀ {m : Nat} (v : Exp3 m), v ∈ allExp3 m
  | 0, v => by
    have hv : v = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    subst hv; exact List.Mem.head _
  | m + 1, v => by
    have hsplit : v = consExp3 (v 0) (fun j => v j.succ) := by
      funext i; refine Fin.cases ?_ ?_ i
      · simp [consExp3]
      · intro j; simp [consExp3]
    rw [hsplit]; simp only [allExp3, List.mem_append, List.mem_map]
    have hcases : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by
      have hlt := (v 0).isLt
      rcases (v 0) with ⟨val, hlt⟩
      match val with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; rfl
    rcases hcases with h0 | h1 | h2
    · rw [h0]; left; left; exact ⟨fun j => v j.succ, mem_allExp3 _, rfl⟩
    · rw [h1]; left; right; exact ⟨fun j => v j.succ, mem_allExp3 _, rfl⟩
    · rw [h2]; right; exact ⟨fun j => v j.succ, mem_allExp3 _, rfl⟩

theorem allExp3_nodup : ∀ (m : Nat), (allExp3 m).Nodup
  | 0 => by simp [allExp3]
  | m + 1 => by
    have ih := allExp3_nodup m
    have hInj : ∀ r : Fin 3, ∀ a b : Exp3 m, consExp3 r a = consExp3 r b → a = b := by
      intro r a b h; funext j; exact congrFun h j.succ
    have hNd : ∀ r : Fin 3, ((allExp3 m).map (consExp3 r)).Nodup :=
      fun r => list_nodup_map_of_inj (hInj r) ih
    have hDisj : ∀ r1 r2 : Fin 3, r1 ≠ r2 →
        ∀ x ∈ (allExp3 m).map (consExp3 r1), x ∉ (allExp3 m).map (consExp3 r2) := by
      intro r1 r2 hne x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨a, _, rfl⟩; rcases hx2 with ⟨b, _, hEq⟩
      have h0 := congrFun hEq 0
      simp only [consExp3] at h0
      exact hne h0.symm
    have hApp : ∀ {α : Type} (xs ys : List α), xs.Nodup → ys.Nodup →
        (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup := by
      intro α xs ys hxs hys hdisj
      induction xs with
      | nil => exact hys
      | cons a rest ihx =>
        rw [List.nodup_cons] at hxs
        rw [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, ihx hxs.2 (fun y hy => hdisj y (List.Mem.tail _ hy))⟩
        rw [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact hxs.1 h1
        · exact hdisj a (List.Mem.head _) h2
    simp only [allExp3]
    refine hApp _ _ (hApp _ _ (hNd 0) (hNd 1) (hDisj 0 1 (by decide))) (hNd 2) ?_
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with h0 | h1
    · exact hDisj 0 2 (by decide) x h0
    · exact hDisj 1 2 (by decide) x h1

theorem listSumF4_addExp3_shift :
    ∀ {m : Nat} (f : Exp3 m → F4) (v : Exp3 m),
      listSumF4 (fun x => f (addExp3 x v)) (allExp3 m) = listSumF4 f (allExp3 m)
  | 0, f, v => by
    simp only [allExp3, listSumF4]
    have heq : addExp3 (fun i => Fin.elim0 i) v = (fun i => Fin.elim0 i) := by
      funext i; exact Fin.elim0 i
    rw [heq]
  | m + 1, f, v => by
    simp only [allExp3, listSumF4_append, listSumF4_map]
    let vt : Exp3 m := fun j => v j.succ
    have hcons : ∀ (r : Fin 3) (x : Exp3 m),
        addExp3 (consExp3 r x) v = consExp3 (addF3 r (v 0)) (addExp3 x vt) := by
      intro r x; funext i; refine Fin.cases ?_ ?_ i
      · simp [addExp3, consExp3]
      · intro j; simp [addExp3, consExp3, vt]
    have hEq : ∀ r : Fin 3,
        (fun x => f (addExp3 (consExp3 r x) v)) =
        (fun x => f (consExp3 (addF3 r (v 0)) (addExp3 x vt))) :=
      fun r => funext (fun x => by rw [hcons r x])
    rw [hEq 0, hEq 1, hEq 2,
        listSumF4_addExp3_shift (fun x => f (consExp3 (addF3 0 (v 0)) x)) vt,
        listSumF4_addExp3_shift (fun x => f (consExp3 (addF3 1 (v 0)) x)) vt,
        listSumF4_addExp3_shift (fun x => f (consExp3 (addF3 2 (v 0)) x)) vt]
    have hv0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by
      rcases (v 0) with ⟨val, hlt⟩
      match val with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; rfl
    rcases hv0 with h0 | h1 | h2
    · rw [h0]; rfl
    · rw [h1]
      change F4.add (F4.add (listSumF4 (fun x => f (consExp3 1 x)) (allExp3 m))
                            (listSumF4 (fun x => f (consExp3 2 x)) (allExp3 m)))
                    (listSumF4 (fun x => f (consExp3 0 x)) (allExp3 m)) = _
      rw [F4.add_comm, ← F4.add_assoc]
    · rw [h2]
      change F4.add (F4.add (listSumF4 (fun x => f (consExp3 2 x)) (allExp3 m))
                            (listSumF4 (fun x => f (consExp3 0 x)) (allExp3 m)))
                    (listSumF4 (fun x => f (consExp3 1 x)) (allExp3 m)) = _
      rw [F4.add_assoc, F4.add_comm]

theorem dotF3_comm : ∀ {m : Nat} (a b : Exp3 m), dotF3 a b = dotF3 b a
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    simp only [dotF3, mulF3_comm (a 0) (b 0), dotF3_comm (fun j => a j.succ) (fun j => b j.succ)]

theorem dotF3_add_left : ∀ {m : Nat} (a b c : Exp3 m),
    dotF3 (addExp3 a b) c = addF3 (dotF3 a c) (dotF3 b c)
  | 0, _, _, _ => rfl
  | _ + 1, a, b, c => by
    simp only [dotF3, addExp3, mulF3_add_left]
    have ih := dotF3_add_left (fun j => a j.succ) (fun j => b j.succ) (fun j => c j.succ)
    change addF3 (addF3 (mulF3 (a 0) (c 0)) (mulF3 (b 0) (c 0)))
                 (dotF3 (addExp3 (fun j => a j.succ) (fun j => b j.succ)) (fun j => c j.succ)) = _
    rw [ih, addF3_assoc, ← addF3_assoc (mulF3 (b 0) (c 0)),
        addF3_comm (mulF3 (b 0) (c 0)) (dotF3 (fun j => a j.succ) (fun j => c j.succ)),
        addF3_assoc, ← addF3_assoc]

theorem dotF3_add_right {m : Nat} (a b c : Exp3 m) :
    dotF3 a (addExp3 b c) = addF3 (dotF3 a b) (dotF3 a c) := by
  rw [dotF3_comm, dotF3_add_left, dotF3_comm b a, dotF3_comm c a]

theorem dotF3_neg_left : ∀ {m : Nat} (a b : Exp3 m),
    dotF3 (negExp3 a) b = negF3 (dotF3 a b)
  | 0, _, _ => by simp [dotF3, negF3]
  | _ + 1, a, b => by
    simp only [dotF3, negExp3, mulF3_neg_left, negF3_add]
    congr 1; exact dotF3_neg_left (fun j => a j.succ) (fun j => b j.succ)

theorem dotF3_neg_right {m : Nat} (a b : Exp3 m) :
    dotF3 a (negExp3 b) = negF3 (dotF3 a b) := by
  rw [dotF3_comm, dotF3_neg_left, dotF3_comm]

theorem dotF3_sub_right {m : Nat} (a b c : Exp3 m) :
    dotF3 a (subExp3 b c) = subF3 (dotF3 a b) (dotF3 a c) := by
  rw [subExp3_eq_add_neg, dotF3_add_right, dotF3_neg_right]; rfl

theorem dotF3_zero_left : ∀ {m : Nat} (b : Exp3 m), dotF3 (zeroExp3 m) b = 0
  | 0, _ => rfl
  | _ + 1, b => by
    simp only [dotF3, zeroExp3, mulF3_zero_left, addF3_zero_left]
    exact dotF3_zero_left (fun j => b j.succ)

theorem dotF3_unitExp3_left : ∀ {m : Nat} (i : Fin m) (r : Fin 3) (b : Exp3 m),
    dotF3 (unitExp3 i r) b = mulF3 r (b i)
  | 0, i, _, _ => Fin.elim0 i
  | m + 1, i, r, b => by
    refine Fin.cases (motive := fun i => dotF3 (unitExp3 i r) b = mulF3 r (b i)) ?_ ?_ i
    · simp only [dotF3, unitExp3, setExp3_self]
      have hTl : (fun j : Fin m => setExp3 (zeroExp3 (m + 1)) 0 r j.succ) = zeroExp3 m := by
        funext j; rw [setExp3_ne _ 0 j.succ r (Fin.succ_ne_zero j)]; rfl
      rw [hTl, dotF3_zero_left, addF3_zero_right]
    · intro j
      simp only [dotF3, unitExp3]
      have h0 : setExp3 (zeroExp3 (m + 1)) j.succ r 0 = 0 :=
        setExp3_ne _ j.succ 0 r (Fin.succ_ne_zero j).symm
      have hTl : (fun k : Fin m => setExp3 (zeroExp3 (m + 1)) j.succ r k.succ) = unitExp3 j r := by
        funext k; by_cases hkj : k = j
        · subst hkj; simp [unitExp3, setExp3]
        · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          rw [setExp3_ne _ _ _ _ hne, unitExp3, setExp3_ne _ _ _ _ hkj]; rfl
      rw [h0, mulF3_zero_left, addF3_zero_left, hTl, dotF3_unitExp3_left j r (fun k => b k.succ)]

theorem dotF3_eq_listSumF3 : ∀ {m : Nat} (a b : Exp3 m),
    dotF3 a b = listSumF3 (fun e => mulF3 (a e) (b e)) (List.finRange m)
  | 0, _, _ => rfl
  | m + 1, a, b => by
    rw [List.finRange_succ]; simp only [dotF3, listSumF3, listSumF3_map]
    congr 1; exact dotF3_eq_listSumF3 (fun j => a j.succ) (fun j => b j.succ)

theorem listSumF4_powOmega_dotF3 :
    ∀ {m : Nat} (δ : Exp3 m),
      listSumF4 (fun α => powOmega (dotF3 α δ)) (allExp3 m) =
      if δ == zeroExp3 m then .one else .zero
  | 0, δ => by
    have hZ : δ = zeroExp3 0 := by funext i; exact Fin.elim0 i
    subst hZ; simp [allExp3, listSumF4, dotF3, powOmega, F4.add_zero_right]
  | m + 1, δ => by
    simp only [allExp3, listSumF4_append, listSumF4_map]
    let δt : Exp3 m := fun j => δ j.succ
    have hSplit : ∀ r : Fin 3,
        listSumF4 (fun α => powOmega (dotF3 (consExp3 r α) δ)) (allExp3 m) =
        F4.mul (powOmega (mulF3 r (δ 0))) (listSumF4 (fun α => powOmega (dotF3 α δt)) (allExp3 m)) := by
      intro r; rw [← listSumF4_mul_left]
      refine listSumF4_congr _ _ (allExp3 m) (fun α _ => ?_)
      simp only [dotF3, consExp3, powOmega_add]; rfl
    rw [hSplit 0, hSplit 1, hSplit 2, listSumF4_powOmega_dotF3 δt]
    rw [F4.add_assoc, ← F4.mul_add_left, ← F4.mul_add_left, powOmega_sum_all (δ 0)]
    have hIff : (δ == zeroExp3 (m + 1)) = ((δ 0 == 0) && (δt == zeroExp3 m)) := by
      cases hL : (δ == zeroExp3 (m + 1)) with
      | true =>
        have hEq := eq_of_beq hL
        have h0 : δ 0 = 0 := congrFun hEq 0
        have ht : δt = zeroExp3 m := by funext j; exact congrFun hEq j.succ
        simp [h0, ht]
      | false =>
        cases h0 : (δ 0 == 0) with
        | false => rfl
        | true =>
          cases ht : (δt == zeroExp3 m) with
          | false => rfl
          | true =>
            have hEq : δ = zeroExp3 (m + 1) := by
              funext i; refine Fin.cases (eq_of_beq h0) (fun j => congrFun (eq_of_beq ht) j) i
            rw [hEq, beq_self_eq_true] at hL; cases hL
    rw [hIff]
    cases (δ 0 == 0) <;> cases (δt == zeroExp3 m) <;> rfl

theorem exp3Weight_eq_countBool : ∀ {m : Nat} (a : Exp3 m),
    exp3Weight a = countBool (fun e => !(a e == 0)) (List.finRange m)
  | 0, _ => rfl
  | m + 1, a => by
    rw [List.finRange_succ]; simp only [exp3Weight, countBool, countBool_map]
    have ih := exp3Weight_eq_countBool (fun j : Fin m => a j.succ)
    rw [ih]
    have h0 : (if (a 0 == 0) = true then 0 else 1) = (if (!(a 0 == 0)) = true then 1 else 0) := by
      have hpt : ∀ b : Bool, (if b = true then 0 else 1) = (if (!b) = true then 1 else 0) := by decide
      exact hpt (a 0 == 0)
    rw [h0]

theorem exp3Weight_zero {m : Nat} : exp3Weight (zeroExp3 m) = 0 := by
  rw [exp3Weight_eq_countBool, countBool_eq_zero_iff]; intro e _; rfl

theorem exp3Weight_neg {m : Nat} (a : Exp3 m) : exp3Weight (negExp3 a) = exp3Weight a := by
  rw [exp3Weight_eq_countBool, exp3Weight_eq_countBool]
  refine countBool_eq_of_iff _ _ (List.finRange m) (fun e _ => ?_)
  have hpt : ∀ x : Fin 3, (!(negF3 x == 0)) = (!(x == 0)) := by decide
  exact hpt (a e)

theorem exp3Weight_add_le {m : Nat} (a b : Exp3 m) :
    exp3Weight (addExp3 a b) ≤ exp3Weight a + exp3Weight b := by
  rw [exp3Weight_eq_countBool, exp3Weight_eq_countBool, exp3Weight_eq_countBool]
  have hAux : ∀ xs : List (Fin m),
      countBool (fun e => !(addF3 (a e) (b e) == 0)) xs ≤
      countBool (fun e => !(a e == 0)) xs + countBool (fun e => !(b e == 0)) xs := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons e rest ih =>
      simp only [countBool]
      have hpt : ∀ x y : Fin 3,
          (if !(addF3 x y == 0) then 1 else 0) ≤
          (if !(x == 0) then 1 else 0) + (if !(y == 0) then 1 else 0) := by decide
      have := hpt (a e) (b e); omega
  exact hAux (List.finRange m)

theorem exp3Weight_sub_le {m : Nat} (a b : Exp3 m) :
    exp3Weight (subExp3 a b) ≤ exp3Weight a + exp3Weight b := by
  rw [subExp3_eq_add_neg]; have := exp3Weight_add_le a (negExp3 b); rwa [exp3Weight_neg] at this

theorem exp3Weight_unitExp3_le {m : Nat} (i : Fin m) (r : Fin 3) :
    exp3Weight (unitExp3 i r) ≤ 1 := by
  rw [exp3Weight_eq_countBool]
  have hLe : countBool (fun e => !(unitExp3 i r e == 0)) (List.finRange m) ≤
             countBool (fun e => i == e) (List.finRange m) := by
    refine countBool_le_of_imp _ _ (List.finRange m) (fun e _ he => ?_)
    by_cases hei : e = i
    · rw [hei]; simp
    · rw [unitExp3, setExp3_ne _ i e r hei] at he; simp [zeroExp3] at he
  rw [countBool_finRange_eq_one m i] at hLe; exact hLe

theorem exp3Weight_add_unitExp3_le {m : Nat} (a : Exp3 m) (i : Fin m) (r : Fin 3) :
    exp3Weight (addExp3 a (unitExp3 i r)) ≤ exp3Weight a + 1 :=
  Nat.le_trans (exp3Weight_add_le a (unitExp3 i r)) (Nat.add_le_add_left (exp3Weight_unitExp3_le i r) _)

theorem exp3Weight_sub_unitExp3_le {m : Nat} (a : Exp3 m) (i : Fin m) (r : Fin 3) :
    exp3Weight (subExp3 a (unitExp3 i r)) ≤ exp3Weight a + 1 :=
  Nat.le_trans (exp3Weight_sub_le a (unitExp3 i r)) (Nat.add_le_add_left (exp3Weight_unitExp3_le i r) _)

/-- Exact polynomials in `𝔽_4[z_0, ..., z_{m-1}] / ⟨z_e^3 - 1⟩`. -/
abbrev PolyF4 (m : Nat) := Exp3 m → F4

def polyF4Zero {m : Nat} : PolyF4 m := fun _ => .zero

def polyF4Add {m : Nat} (P Q : PolyF4 m) : PolyF4 m := fun α => F4.add (P α) (Q α)

def polyF4Scale {m : Nat} (c : F4) (P : PolyF4 m) : PolyF4 m := fun α => F4.mul c (P α)

def polyF4ShiftMul {m : Nat} (e : Fin m) (r : Fin 3) (P : PolyF4 m) : PolyF4 m :=
  fun β => P (subExp3 β (unitExp3 e r))

def polyF4WeightLe {m : Nat} (P : PolyF4 m) (D : Nat) : Prop :=
  ∀ α : Exp3 m, P α ≠ .zero → exp3Weight α ≤ D

def evalF4 {m : Nat} (P : PolyF4 m) (z : Exp3 m) : F4 :=
  listSumF4 (fun α => F4.mul (P α) (powOmega (dotF3 α z))) (allExp3 m)

def fourierF4 {m : Nat} (f : Exp3 m → F4) : PolyF4 m :=
  fun α => listSumF4 (fun z => F4.mul (f z) (powOmega (negF3 (dotF3 α z)))) (allExp3 m)

theorem evalF4_fourierF4 {m : Nat} (f : Exp3 m → F4) (z0 : Exp3 m) :
    evalF4 (fourierF4 f) z0 = f z0 := by
  unfold evalF4 fourierF4
  have h1 : listSumF4 (fun α => F4.mul (listSumF4 (fun z => F4.mul (f z) (powOmega (negF3 (dotF3 α z)))) (allExp3 m))
                                       (powOmega (dotF3 α z0))) (allExp3 m) =
            listSumF4 (fun α => listSumF4 (fun z => F4.mul (f z) (powOmega (dotF3 α (subExp3 z0 z)))) (allExp3 m))
                      (allExp3 m) := by
    refine listSumF4_congr _ _ (allExp3 m) (fun α _ => ?_)
    rw [← listSumF4_mul_right]
    refine listSumF4_congr _ _ (allExp3 m) (fun z _ => ?_)
    rw [F4.mul_assoc, ← powOmega_add, dotF3_sub_right, subF3, addF3_comm (dotF3 α z0)]
  rw [h1, listSumF4_swap]
  have h2 : listSumF4 (fun z => listSumF4 (fun α => F4.mul (f z) (powOmega (dotF3 α (subExp3 z0 z)))) (allExp3 m))
                      (allExp3 m) =
            listSumF4 (fun z => if z == z0 then f z0 else .zero) (allExp3 m) := by
    refine listSumF4_congr _ _ (allExp3 m) (fun z _ => ?_)
    rw [listSumF4_mul_left, listSumF4_powOmega_dotF3]
    by_cases hzz0 : z = z0
    · subst hzz0; rw [subExp3_self]; simp [F4.mul_one_right]
    · have hNe1 : (subExp3 z0 z == zeroExp3 m) = false := by
        cases hb : (subExp3 z0 z == zeroExp3 m) with
        | false => rfl
        | true =>
          have hSub := eq_of_beq hb
          have hEq : z0 = z := by
            have := congrArg (fun u => addExp3 u z) hSub
            rw [subExp3_add_cancel, addExp3_zero_left] at this; exact this
          exact absurd hEq.symm hzz0
      have hNe2 : (z == z0) = false := by
        cases hb : (z == z0) with | false => rfl | true => exact absurd (eq_of_beq hb) hzz0
      simp [hNe1, hNe2, F4.mul_zero_right]
  rw [h2, listSumF4_ite_unique (allExp3 m) (allExp3_nodup m) z0 (mem_allExp3 z0) (f z0)]

theorem fourierF4_evalF4 {m : Nat} (P : PolyF4 m) : fourierF4 (evalF4 P) = P := by
  funext α0
  unfold fourierF4 evalF4
  have h1 : listSumF4 (fun z => F4.mul (listSumF4 (fun α => F4.mul (P α) (powOmega (dotF3 α z))) (allExp3 m))
                                       (powOmega (negF3 (dotF3 α0 z)))) (allExp3 m) =
            listSumF4 (fun z => listSumF4 (fun α => F4.mul (P α) (powOmega (dotF3 z (subExp3 α α0)))) (allExp3 m))
                      (allExp3 m) := by
    refine listSumF4_congr _ _ (allExp3 m) (fun z _ => ?_)
    rw [← listSumF4_mul_right]
    refine listSumF4_congr _ _ (allExp3 m) (fun α _ => ?_)
    rw [F4.mul_assoc, ← powOmega_add, dotF3_sub_right, subF3, dotF3_comm z α, dotF3_comm z α0]
  rw [h1, listSumF4_swap]
  have h2 : listSumF4 (fun α => listSumF4 (fun z => F4.mul (P α) (powOmega (dotF3 z (subExp3 α α0)))) (allExp3 m))
                      (allExp3 m) =
            listSumF4 (fun α => if α == α0 then P α0 else .zero) (allExp3 m) := by
    refine listSumF4_congr _ _ (allExp3 m) (fun α _ => ?_)
    rw [listSumF4_mul_left, listSumF4_powOmega_dotF3]
    by_cases haa0 : α = α0
    · subst haa0; rw [subExp3_self]; simp [F4.mul_one_right]
    · have hNe1 : (subExp3 α α0 == zeroExp3 m) = false := by
        cases hb : (subExp3 α α0 == zeroExp3 m) with
        | false => rfl
        | true =>
          have hSub := eq_of_beq hb
          have hEq : α = α0 := by
            have := congrArg (fun u => addExp3 u α0) hSub
            rw [subExp3_add_cancel, addExp3_zero_left] at this; exact this
          exact absurd hEq haa0
      have hNe2 : (α == α0) = false := by
        cases hb : (α == α0) with | false => rfl | true => exact absurd (eq_of_beq hb) haa0
      simp [hNe1, hNe2, F4.mul_zero_right]
  rw [h2, listSumF4_ite_unique (allExp3 m) (allExp3_nodup m) α0 (mem_allExp3 α0) (P α0)]

theorem evalF4_inj {m : Nat} {P Q : PolyF4 m} (h : ∀ z : Exp3 m, evalF4 P z = evalF4 Q z) : P = Q := by
  rw [← fourierF4_evalF4 P, ← fourierF4_evalF4 Q]
  congr 1; funext z; exact h z

theorem evalF4_zero {m : Nat} (z : Exp3 m) : evalF4 (polyF4Zero (m := m)) z = .zero := by
  unfold evalF4 polyF4Zero
  exact listSumF4_zero_of_all _ _ (fun _ _ => F4.mul_zero_left _)

theorem evalF4_add {m : Nat} (P Q : PolyF4 m) (z : Exp3 m) :
    evalF4 (polyF4Add P Q) z = F4.add (evalF4 P z) (evalF4 Q z) := by
  unfold evalF4 polyF4Add
  rw [← listSumF4_add]
  refine listSumF4_congr _ _ (allExp3 m) (fun α _ => F4.mul_add_left _ _ _)

theorem evalF4_scale {m : Nat} (c : F4) (P : PolyF4 m) (z : Exp3 m) :
    evalF4 (polyF4Scale c P) z = F4.mul c (evalF4 P z) := by
  unfold evalF4 polyF4Scale
  rw [← listSumF4_mul_left]
  refine listSumF4_congr _ _ (allExp3 m) (fun α _ => F4.mul_assoc _ _ _)

theorem evalF4_polyF4ShiftMul {m : Nat} (e : Fin m) (r : Fin 3) (P : PolyF4 m) (z : Exp3 m) :
    evalF4 (polyF4ShiftMul e r P) z = F4.mul (powOmega (mulF3 r (z e))) (evalF4 P z) := by
  unfold evalF4 polyF4ShiftMul
  rw [← listSumF4_addExp3_shift (fun β => F4.mul (P (subExp3 β (unitExp3 e r))) (powOmega (dotF3 β z))) (unitExp3 e r)]
  rw [← listSumF4_mul_left]
  refine listSumF4_congr _ _ (allExp3 m) (fun α _ => ?_)
  rw [addExp3_sub_cancel, dotF3_add_left, dotF3_unitExp3_left, powOmega_add, F4.mul_comm (P α),
      F4.mul_assoc, F4.mul_comm (powOmega (dotF3 α z)), ← F4.mul_assoc]

theorem fourierF4_zero_of_indep {m : Nat} (f : Exp3 m → F4) (e : Fin m)
    (hIndep : ∀ z : Exp3 m, f (addExp3 z (unitExp3 e 1)) = f z)
    (α : Exp3 m) (hNe : α e ≠ 0) : fourierF4 f α = .zero := by
  have hFix : F4.mul (powOmega (negF3 (α e))) (fourierF4 f α) = fourierF4 f α := by
    unfold fourierF4
    rw [← listSumF4_mul_left]
    have hShift := listSumF4_addExp3_shift (fun z => F4.mul (f z) (powOmega (negF3 (dotF3 α z)))) (unitExp3 e 1)
    rw [← hShift]
    refine listSumF4_congr _ _ (allExp3 m) (fun z _ => ?_)
    rw [hIndep z, dotF3_add_right, dotF3_comm α (unitExp3 e 1), dotF3_unitExp3_left, mulF3_one_left,
        negF3_add, powOmega_add]
    rw [F4.mul_comm (powOmega (negF3 (dotF3 α z))) (powOmega (negF3 (α e))),
        ← F4.mul_assoc, F4.mul_comm (powOmega (negF3 (α e))) (f z), F4.mul_assoc]
  have hNegNe : negF3 (α e) ≠ 0 := by
    intro h0; apply hNe
    have hpt : ∀ x : Fin 3, negF3 x = 0 → x = 0 := by decide
    exact hpt (α e) h0
  exact F4.mul_powOmega_fix_zero (negF3 (α e)) hNegNe (fourierF4 f α) hFix

def edgeVarA {m : Nat} (e : Fin m) : Fin (2 * m) := ⟨2 * e.val, by omega⟩

def edgeVarB {m : Nat} (e : Fin m) : Fin (2 * m) := ⟨2 * e.val + 1, by omega⟩

def decode1Hot {m : Nat} (z : Exp3 m) : BitVecN (2 * m) := fun i =>
  let e : Fin m := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then z e == 1 else z e == 2

theorem decode1Hot_edgeVarA {m : Nat} (z : Exp3 m) (e : Fin m) :
    decode1Hot z (edgeVarA e) = (z e == 1) := by
  unfold decode1Hot edgeVarA
  have hMod : (2 * e.val) % 2 = 0 := by omega
  have hDiv : (2 * e.val) / 2 = e.val := by omega
  simp [hMod, hDiv]

theorem decode1Hot_edgeVarB {m : Nat} (z : Exp3 m) (e : Fin m) :
    decode1Hot z (edgeVarB e) = (z e == 2) := by
  unfold decode1Hot edgeVarB
  have hDiv : (2 * e.val + 1) / 2 = e.val := by omega
  simp [hDiv]

def embedF2ToF4 {m : Nat} (p : PolyF2 (2 * m)) : PolyF4 m :=
  fourierF4 (fun z => boolToF4 (polyEval p (decode1Hot z)))

theorem evalF4_embedF2ToF4 {m : Nat} (p : PolyF2 (2 * m)) (z : Exp3 m) :
    evalF4 (embedF2ToF4 p) z = boolToF4 (polyEval p (decode1Hot z)) :=
  evalF4_fourierF4 _ z

theorem embedF2ToF4_zero {m : Nat} : embedF2ToF4 (polyZero (n := 2 * m)) = polyF4Zero := by
  apply evalF4_inj; intro z; rw [evalF4_embedF2ToF4, polyEval_zero, evalF4_zero]; rfl

theorem embedF2ToF4_add {m : Nat} (p q : PolyF2 (2 * m)) :
    embedF2ToF4 (polyAdd p q) = polyF4Add (embedF2ToF4 p) (embedF2ToF4 q) := by
  apply evalF4_inj; intro z
  rw [evalF4_embedF2ToF4, evalF4_add, evalF4_embedF2ToF4, evalF4_embedF2ToF4, polyEval_add, boolToF4_xor]

theorem embedF2ToF4_listPolyAdd {m : Nat} (ps : List (PolyF2 (2 * m))) (α : Exp3 m) :
    embedF2ToF4 (listPolyAdd ps) α = listSumF4 (fun p => embedF2ToF4 p α) ps := by
  induction ps with
  | nil => rw [listPolyAdd, embedF2ToF4_zero]; rfl
  | cons p rest ih => simp only [listPolyAdd, embedF2ToF4_add, polyF4Add, listSumF4, ih]

theorem embedF2ToF4_mulVar_edgeA {m : Nat} (e : Fin m) (p : PolyF2 (2 * m)) :
    embedF2ToF4 (polyMulVar (edgeVarA e) p) =
    polyF4Add (embedF2ToF4 p)
      (polyF4Add (polyF4Scale .omega2 (polyF4ShiftMul e 1 (embedF2ToF4 p)))
                 (polyF4Scale .omega  (polyF4ShiftMul e 2 (embedF2ToF4 p)))) := by
  apply evalF4_inj; intro z
  rw [evalF4_embedF2ToF4, polyEval_mulVar, decode1Hot_edgeVarA, boolToF4_and,
      evalF4_add, evalF4_add, evalF4_scale, evalF4_scale,
      evalF4_polyF4ShiftMul, evalF4_polyF4ShiftMul, evalF4_embedF2ToF4]
  have h1 : ∀ x : F4,
      F4.add x (F4.add (F4.mul .omega2 (F4.mul (powOmega (mulF3 1 (z e))) x))
                       (F4.mul .omega  (F4.mul (powOmega (mulF3 2 (z e))) x))) =
      F4.mul (F4.add .one (F4.add (F4.mul .omega2 (powOmega (mulF3 1 (z e))))
                                  (F4.mul .omega  (powOmega (mulF3 2 (z e)))))) x := by
    intro x; rw [F4.mul_add_left, F4.mul_add_left, F4.mul_one_left, F4.mul_assoc, F4.mul_assoc]
  rw [h1]
  have hId : ∀ r : Fin 3,
      F4.add .one (F4.add (F4.mul .omega2 (powOmega (mulF3 1 r)))
                          (F4.mul .omega  (powOmega (mulF3 2 r)))) = boolToF4 (r == 1) := by decide
  rw [hId (z e)]

theorem embedF2ToF4_mulVar_edgeB {m : Nat} (e : Fin m) (p : PolyF2 (2 * m)) :
    embedF2ToF4 (polyMulVar (edgeVarB e) p) =
    polyF4Add (embedF2ToF4 p)
      (polyF4Add (polyF4Scale .omega  (polyF4ShiftMul e 1 (embedF2ToF4 p)))
                 (polyF4Scale .omega2 (polyF4ShiftMul e 2 (embedF2ToF4 p)))) := by
  apply evalF4_inj; intro z
  rw [evalF4_embedF2ToF4, polyEval_mulVar, decode1Hot_edgeVarB, boolToF4_and,
      evalF4_add, evalF4_add, evalF4_scale, evalF4_scale,
      evalF4_polyF4ShiftMul, evalF4_polyF4ShiftMul, evalF4_embedF2ToF4]
  have h1 : ∀ x : F4,
      F4.add x (F4.add (F4.mul .omega  (F4.mul (powOmega (mulF3 1 (z e))) x))
                       (F4.mul .omega2 (F4.mul (powOmega (mulF3 2 (z e))) x))) =
      F4.mul (F4.add .one (F4.add (F4.mul .omega  (powOmega (mulF3 1 (z e))))
                                  (F4.mul .omega2 (powOmega (mulF3 2 (z e)))))) x := by
    intro x; rw [F4.mul_add_left, F4.mul_add_left, F4.mul_one_left, F4.mul_assoc, F4.mul_assoc]
  rw [h1]
  have hId : ∀ r : Fin 3,
      F4.add .one (F4.add (F4.mul .omega  (powOmega (mulF3 1 r)))
                          (F4.mul .omega2 (powOmega (mulF3 2 r)))) = boolToF4 (r == 2) := by decide
  rw [hId (z e)]

theorem embedF2ToF4_exclusion_zero {m : Nat} (e : Fin m) :
    embedF2ToF4 (boolClausePoly [(edgeVarA e, false), (edgeVarB e, false)]) = polyF4Zero := by
  apply evalF4_inj; intro z
  rw [evalF4_embedF2ToF4, evalF4_zero, polyEval_boolClausePoly]
  simp only [evalBoolClause, List.any_cons, List.any_nil, Bool.or_false]
  rw [decode1Hot_edgeVarA, decode1Hot_edgeVarB]
  have hpt : ∀ r : Fin 3, boolToF4 (!((r == 1) == false || (r == 2) == false)) = .zero := by decide
  exact hpt (z e)

theorem embedF2ToF4_monomial_indep {m : Nat} (mask : BitVecN (2 * m)) (e : Fin m)
    (hA : mask (edgeVarA e) = false) (hB : mask (edgeVarB e) = false)
    (α : Exp3 m) (hNe : α e ≠ 0) :
    embedF2ToF4 (polyMonomial mask) α = .zero := by
  refine fourierF4_zero_of_indep _ e (fun z => ?_) α hNe
  congr 1; rw [polyEval_monomial, polyEval_monomial]
  have hIff : maskSubBool mask (decode1Hot (addExp3 z (unitExp3 e 1))) =
              maskSubBool mask (decode1Hot z) := by
    cases h1 : maskSubBool mask (decode1Hot z) with
    | true =>
      rw [maskSubBool_eq_true_iff] at h1 ⊢
      intro i hi
      have hEdgeNe : (⟨i.val / 2, by omega⟩ : Fin m) ≠ e := by
        intro hEq
        have hVal : i.val / 2 = e.val := congrArg Fin.val hEq
        by_cases hEven : i.val % 2 = 0
        · have hiEq : i = edgeVarA e := Fin.ext (by simp [edgeVarA]; omega)
          rw [hiEq, hA] at hi; cases hi
        · have hiEq : i = edgeVarB e := Fin.ext (by simp [edgeVarB]; omega)
          rw [hiEq, hB] at hi; cases hi
      have hZeq : addExp3 z (unitExp3 e 1) ⟨i.val / 2, by omega⟩ = z ⟨i.val / 2, by omega⟩ := by
        simp only [addExp3, unitExp3, setExp3_ne _ e _ 1 hEdgeNe, zeroExp3, addF3_zero_right]
      have hDec : decode1Hot (addExp3 z (unitExp3 e 1)) i = decode1Hot z i := by
        simp only [decode1Hot, hZeq]
      rw [hDec]; exact h1 i hi
    | false =>
      cases h2 : maskSubBool mask (decode1Hot (addExp3 z (unitExp3 e 1))) with
      | false => rfl
      | true =>
        rw [maskSubBool_eq_true_iff] at h2
        have h1' : maskSubBool mask (decode1Hot z) = true := by
          rw [maskSubBool_eq_true_iff]; intro i hi
          have hEdgeNe : (⟨i.val / 2, by omega⟩ : Fin m) ≠ e := by
            intro hEq
            have hVal : i.val / 2 = e.val := congrArg Fin.val hEq
            by_cases hEven : i.val % 2 = 0
            · have hiEq : i = edgeVarA e := Fin.ext (by simp [edgeVarA]; omega)
              rw [hiEq, hA] at hi; cases hi
            · have hiEq : i = edgeVarB e := Fin.ext (by simp [edgeVarB]; omega)
              rw [hiEq, hB] at hi; cases hi
          have hZeq : addExp3 z (unitExp3 e 1) ⟨i.val / 2, by omega⟩ = z ⟨i.val / 2, by omega⟩ := by
            simp only [addExp3, unitExp3, setExp3_ne _ e _ 1 hEdgeNe, zeroExp3, addF3_zero_right]
          have hDec : decode1Hot (addExp3 z (unitExp3 e 1)) i = decode1Hot z i := by
            simp only [decode1Hot, hZeq]
          rw [← hDec]; exact h2 i hi
        rw [h1'] at h1; cases h1
  exact hIff

theorem countBool_touched_edges_le_maskWeight {m : Nat} (mask : BitVecN (2 * m)) :
    countBool (fun e : Fin m => mask (edgeVarA e) || mask (edgeVarB e)) (List.finRange m) ≤
    maskWeight mask := by
  have hMW : ∀ {k : Nat} (v : BitVecN k), maskWeight v = countBool (fun i => v i) (List.finRange k) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro v; rw [List.finRange_succ]; simp only [maskWeight, countBool, countBool_map, ih]
  rw [hMW mask]
  have hMapVal : ∀ r : Nat, (List.finRange r).map Fin.val = List.range r := by
    intro r; apply List.ext_getElem <;> simp
  have hL : countBool (fun e : Fin m => mask (edgeVarA e) || mask (edgeVarB e)) (List.finRange m) =
            countBool (fun j => if h : j < m then mask ⟨2 * j, by omega⟩ || mask ⟨2 * j + 1, by omega⟩ else false) (List.range m) := by
    rw [← hMapVal m, countBool_map]
    refine countBool_eq_of_iff _ _ (List.finRange m) (fun e _ => ?_)
    simp [edgeVarA, edgeVarB, e.isLt]
  have hR : countBool (fun i : Fin (2 * m) => mask i) (List.finRange (2 * m)) =
            countBool (fun j => if h : j < 2 * m then mask ⟨j, h⟩ else false) (List.range (2 * m)) := by
    rw [← hMapVal (2 * m), countBool_map]
    refine countBool_eq_of_iff _ _ (List.finRange (2 * m)) (fun i _ => ?_)
    simp [i.isLt]
  rw [hL, hR]
  have hStepG : ∀ k : Nat, k ≤ m →
      countBool (fun j => if h : j < m then mask ⟨2 * j, by omega⟩ || mask ⟨2 * j + 1, by omega⟩ else false) (List.range k) ≤
      countBool (fun j => if h : j < 2 * m then mask ⟨j, h⟩ else false) (List.range (2 * k)) := by
    intro k; induction k with
    | zero => intro _; exact Nat.le_refl 0
    | succ k ih =>
      intro hk
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [List.range_succ, countBool_append, h2k, List.range_succ, List.range_succ,
          countBool_append, countBool_append]
      have hPrev := ih (by omega)
      simp only [countBool, Nat.add_zero]
      have hk1 : k < m := by omega
      have hk2 : 2 * k < 2 * m := by omega
      have hk3 : 2 * k + 1 < 2 * m := by omega
      simp only [hk1, hk2, hk3, ↓reduceDIte]
      have hPair : ∀ a b : Bool, (if (a || b) = true then 1 else 0) ≤
          (if a = true then 1 else 0) + (if b = true then 1 else 0) := by decide
      have := hPair (mask ⟨2 * k, hk2⟩) (mask ⟨2 * k + 1, hk3⟩)
      omega
  exact hStepG m (Nat.le_refl m)

theorem embedF2ToF4_weightLe {m D : Nat} {p : PolyF2 (2 * m)} (hDeg : polyDegLe p D) :
    polyF4WeightLe (embedF2ToF4 p) D := by
  intro α hNe
  rw [poly_eq_sum_monomials p, embedF2ToF4_listPolyAdd, listSumF4_map] at hNe
  have hEx : ∃ mask ∈ allBitVecs (2 * m),
      embedF2ToF4 (if p mask then polyMonomial mask else polyZero) α ≠ .zero := by
    apply Classical.byContradiction; intro hNo
    apply hNe; refine listSumF4_zero_of_all _ _ (fun mask hm => ?_)
    apply Classical.byContradiction; intro hN; exact hNo ⟨mask, hm, hN⟩
  rcases hEx with ⟨mask, _, hMaskNe⟩
  have hpm : p mask = true := by
    cases hp : p mask with
    | true => rfl
    | false => simp [hp, embedF2ToF4_zero, polyF4Zero] at hMaskNe
  simp only [hpm, ↓reduceIte] at hMaskNe
  have hSub : ∀ e : Fin m, !(α e == 0) = true →
      (mask (edgeVarA e) || mask (edgeVarB e)) = true := by
    intro e he
    have hαNe : α e ≠ 0 := by
      intro h0; rw [h0] at he; simp at he
    cases hA : mask (edgeVarA e) with
    | true => rfl
    | false =>
      cases hB : mask (edgeVarB e) with
      | true => rfl
      | false => exact absurd (embedF2ToF4_monomial_indep mask e hA hB α hαNe) hMaskNe
  rw [exp3Weight_eq_countBool]
  exact Nat.le_trans
    (countBool_le_of_imp _ _ (List.finRange m) (fun e _ he => hSub e he))
    (Nat.le_trans (countBool_touched_edges_le_maskWeight mask) (hDeg mask hpm))

theorem embedF2ToF4_chord_support {m : Nat} (T : Fin m → Bool) {p : PolyF2 (2 * m)}
    (hSupp : ∀ mask : BitVecN (2 * m), p mask = true →
      ∀ e : Fin m, T e = true → mask (edgeVarA e) = false ∧ mask (edgeVarB e) = false)
    (α : Exp3 m) (e : Fin m) (hTe : T e = true) (hNe : α e ≠ 0) :
    embedF2ToF4 p α = .zero := by
  rw [poly_eq_sum_monomials p, embedF2ToF4_listPolyAdd, listSumF4_map]
  refine listSumF4_zero_of_all _ _ (fun mask _ => ?_)
  cases hp : p mask with
  | false => simp [embedF2ToF4_zero, polyF4Zero]
  | true =>
    simp only [↓reduceIte]
    have ⟨hA, hB⟩ := hSupp mask hp e hTe
    exact embedF2ToF4_monomial_indep mask e hA hB α hNe

/-- Directed graph `G = (V, E)` with vertex `Mod_3` charges `charge : Fin nV → Fin 3`. -/
structure Mod3DirGraph (nV mE : Nat) where
  src : Fin mE → Fin nV
  dst : Fin mE → Fin nV
  no_loop : ∀ e : Fin mE, src e ≠ dst e
  charge : Fin nV → Fin 3

/-- Signed incidence vector `∂v ∈ Exp3 mE`: `+1` on outgoing edges (`src e = v`),
    `2 ≡ -1 (mod 3)` on incoming edges (`dst e = v`), `0` on non-incident edges. -/
def dirInc {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) : Exp3 mE := fun e =>
  if G.src e == v then 1 else if G.dst e == v then 2 else 0

def isInc3 {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) (e : Fin mE) : Bool :=
  (G.src e == v) || (G.dst e == v)

def vertexDeg3 {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) : Nat :=
  countBool (isInc3 G v) (List.finRange mE)

theorem dirInc_eq_zero_iff {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) (e : Fin mE) :
    dirInc G v e = 0 ↔ isInc3 G v e = false := by
  unfold dirInc isInc3
  cases hs : (G.src e == v) with
  | true => simp
  | false =>
    cases hd : (G.dst e == v) with
    | true => simp
    | false => simp

/-- Literals forbidding a single edge state `r ∈ Fin 3` in 1-hot encoding:
    `r = 0` → `a_e ∨ b_e` (falsified iff `(0,0)`);
    `r = 1` → `¬a_e` (falsified iff `a_e = 1`);
    `r = 2` → `¬b_e` (falsified iff `b_e = 1`). -/
def mod3EdgeLits {mE : Nat} (e : Fin mE) (r : Fin 3) : List (BoolLit (2 * mE)) :=
  if r.val = 0 then [(edgeVarA e, true), (edgeVarB e, true)]
  else if r.val = 1 then [(edgeVarA e, false)]
  else [(edgeVarB e, false)]

theorem mod3EdgeLits_length_le {mE : Nat} (e : Fin mE) (r : Fin 3) :
    (mod3EdgeLits e r).length ≤ 2 := by
  unfold mod3EdgeLits
  split
  · exact Nat.le_refl 2
  · split <;> simp

theorem evalBoolClause_mod3EdgeLits_decode1Hot {mE : Nat} (e : Fin mE) (r : Fin 3) (z : Exp3 mE) :
    evalBoolClause (mod3EdgeLits e r) (decode1Hot z) = !(z e == r) := by
  unfold mod3EdgeLits evalBoolClause
  have hA := decode1Hot_edgeVarA z e
  have hB := decode1Hot_edgeVarB z e
  have hpt : ∀ (ze r : Fin 3),
      (if r.val = 0 then ((ze == 1) == true || (ze == 2) == true)
       else if r.val = 1 then ((ze == 1) == false)
       else ((ze == 2) == false)) = !(ze == r) := by decide
  split
  · rename_i h0
    simp only [List.any_cons, List.any_nil, Bool.or_false, hA, hB]
    have := hpt (z e) r; simp only [h0, ↓reduceIte] at this; exact this
  · split
    · rename_i h0 h1
      simp only [List.any_cons, List.any_nil, Bool.or_false, hA]
      have := hpt (z e) r; simp only [h1, ↓reduceIte] at this; exact this
    · rename_i h0 h1
      simp only [List.any_cons, List.any_nil, Bool.or_false, hB]
      have := hpt (z e) r; simp only [h0, h1, ↓reduceIte] at this; exact this

/-- Explicit CNF clause forbidding assignment `r0` on edges incident to vertex `v`. -/
def mod3VertexClause {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) (r0 : Exp3 mE) :
    BoolClause (2 * mE) :=
  ((List.finRange mE).filter (isInc3 G v)).flatMap (fun e => mod3EdgeLits e (r0 e))

theorem mod3VertexClause_length_le {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) (r0 : Exp3 mE) :
    (mod3VertexClause G v r0).length ≤ 2 * vertexDeg3 G v := by
  unfold mod3VertexClause vertexDeg3
  have hLenFlat : ∀ xs : List (Fin mE),
      (xs.flatMap (fun e => mod3EdgeLits e (r0 e))).length ≤ 2 * xs.length := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl 0
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := mod3EdgeLits_length_le e (r0 e)
      omega
  have hFiltLen : ∀ xs : List (Fin mE), (xs.filter (isInc3 G v)).length = countBool (isInc3 G v) xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.filter_cons, countBool]
      cases isInc3 G v e <;> simp [ih] <;> omega
  have := hLenFlat ((List.finRange mE).filter (isInc3 G v))
  rw [hFiltLen] at this; exact this

theorem evalBoolClause_flatMap_any {n : Nat} {α : Type} (xs : List α)
    (f : α → BoolClause n) (a : BitVecN n) :
    evalBoolClause (xs.flatMap f) a = xs.any (fun x => evalBoolClause (f x) a) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, evalBoolClause, List.any_append, List.any_cons]
    exact congrArg (evalBoolClause (f x) a || ·) ih

theorem evalBoolClause_mod3VertexClause_decode1Hot {nV mE : Nat} (G : Mod3DirGraph nV mE)
    (v : Fin nV) (r0 z : Exp3 mE) :
    evalBoolClause (mod3VertexClause G v r0) (decode1Hot z) =
    !((List.finRange mE).all (fun e => !(isInc3 G v e) || (z e == r0 e))) := by
  unfold mod3VertexClause
  rw [evalBoolClause_flatMap_any]
  have hAux : ∀ xs : List (Fin mE),
      (xs.filter (isInc3 G v)).any (fun e => evalBoolClause (mod3EdgeLits e (r0 e)) (decode1Hot z)) =
      !(xs.all (fun e => !(isInc3 G v e) || (z e == r0 e))) := by
    intro xs; induction xs with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.filter_cons, List.all_cons]
      cases hi : isInc3 G v e with
      | false => simp [ih]
      | true =>
        simp only [↓reduceIte, List.any_cons, Bool.not_true, Bool.false_or]
        rw [evalBoolClause_mod3EdgeLits_decode1Hot, ih]
        cases (z e == r0 e) <;> cases (rest.all fun e => !isInc3 G v e || (z e == r0 e)) <;> rfl
  exact hAux (List.finRange mE)

/-- Explicit 1-hot `Mod_3`-Tseitin CNF on directed graph `G = (V, E)` (`2 * mE` Boolean variables):
    - `mE` width-2 exclusion clauses `¬a_e ∨ ¬b_e` enforcing `z_e ∈ {1, ω, ω^2}`,
    - for each vertex `v`, all forbidden incident `Mod_3` assignments `r0` (`⟨∂v, r0⟩ ≠ charge v`). -/
def mod3ExclusionClauses (mE : Nat) : List (BoolClause (2 * mE)) :=
  (List.finRange mE).map (fun e => [(edgeVarA e, false), (edgeVarB e, false)])

def mod3VertexClauses {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) : List (BoolClause (2 * mE)) :=
  ((allExp3 mE).filter (fun r0 =>
      (List.finRange mE).all (fun e => isInc3 G v e || (r0 e == 0)) &&
      (dotF3 (dirInc G v) r0 != G.charge v))).map (mod3VertexClause G v)

def mod3TseitinCNF {nV mE : Nat} (G : Mod3DirGraph nV mE) : List (BoolClause (2 * mE)) :=
  mod3ExclusionClauses mE ++ (List.finRange nV).flatMap (mod3VertexClauses G)

theorem mod3TseitinCNF_width_le {nV mE d : Nat} (G : Mod3DirGraph nV mE)
    (hMaxDeg : ∀ v : Fin nV, vertexDeg3 G v ≤ d) (hd : 1 ≤ d) :
    ∀ C ∈ mod3TseitinCNF G, C.length ≤ 2 * d := by
  intro C hC
  unfold mod3TseitinCNF at hC
  rw [List.mem_append] at hC
  rcases hC with hEx | hVert
  · unfold mod3ExclusionClauses at hEx
    simp only [List.mem_map] at hEx
    rcases hEx with ⟨e, _, rfl⟩
    simp only [List.length_cons, List.length_nil]; omega
  · simp only [List.mem_flatMap] at hVert
    rcases hVert with ⟨v, _, hCv⟩
    unfold mod3VertexClauses at hCv
    simp only [List.mem_map] at hCv
    rcases hCv with ⟨r0, _, rfl⟩
    exact Nat.le_trans (mod3VertexClause_length_le G v r0) (Nat.mul_le_mul_left 2 (hMaxDeg v))

/-- **EXACT VERTEX-CLAUSE FOURIER SUPPORT & EIGENVALUE SHIFT (`embed_mod3VertexClause_props`):**
    For EVERY vertex `v` and EVERY `r0` supported on `inc(v)`, the `𝔽_4` image
    `Q := embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0))` satisfies:
    1. `Q α = 0` whenever `α` has ANY nonzero coordinate outside `inc(v)` (hence `polyF4WeightLe Q (vertexDeg3 G v)`),
    2. Exact shift eigenvalue under `+ ∂v`:
       `Q (addExp3 α (dirInc G v)) = F4.mul (powOmega (negF3 (dotF3 (dirInc G v) r0))) (Q α)`! -/
theorem embed_mod3VertexClause_support {nV mE : Nat} (G : Mod3DirGraph nV mE)
    (v : Fin nV) (r0 : Exp3 mE) (α : Exp3 mE) (e : Fin mE)
    (hOut : isInc3 G v e = false) (hNe : α e ≠ 0) :
    embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0)) α = .zero := by
  refine fourierF4_zero_of_indep _ e (fun z => ?_) α hNe
  congr 1; rw [polyEval_boolClausePoly, polyEval_boolClausePoly,
               evalBoolClause_mod3VertexClause_decode1Hot, evalBoolClause_mod3VertexClause_decode1Hot]
  congr 1
  have hAllEq : ∀ xs : List (Fin mE),
      xs.all (fun e' => !isInc3 G v e' || (addExp3 z (unitExp3 e 1) e' == r0 e')) =
      xs.all (fun e' => !isInc3 G v e' || (z e' == r0 e')) := by
    intro xs; induction xs with
    | nil => rfl
    | cons e' rest ih =>
      simp only [List.all_cons, ih]
      by_cases hee : e' = e
      · subst hee; simp [hOut]
      · have hZ : addExp3 z (unitExp3 e 1) e' = z e' := by
          simp only [addExp3, unitExp3, setExp3_ne _ e e' 1 hee, zeroExp3, addF3_zero_right]
        rw [hZ]
  exact congrArg Bool.not (hAllEq (List.finRange mE))

theorem embed_mod3VertexClause_weightLe {nV mE : Nat} (G : Mod3DirGraph nV mE)
    (v : Fin nV) (r0 : Exp3 mE) :
    polyF4WeightLe (embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0))) (vertexDeg3 G v) := by
  intro α hNe
  rw [exp3Weight_eq_countBool, vertexDeg3]
  refine countBool_le_of_imp _ _ (List.finRange mE) (fun e _ he => ?_)
  cases hi : isInc3 G v e with
  | true => rfl
  | false =>
    have hαNe : α e ≠ 0 := by intro h0; rw [h0] at he; simp at he
    exact absurd (embed_mod3VertexClause_support G v r0 α e hi hαNe) hNe

theorem embed_mod3VertexClause_shift {nV mE : Nat} (G : Mod3DirGraph nV mE)
    (v : Fin nV) (r0 : Exp3 mE) (α : Exp3 mE) :
    embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0)) (addExp3 α (dirInc G v)) =
    F4.mul (powOmega (negF3 (dotF3 (dirInc G v) r0)))
           (embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0)) α) := by
  unfold embedF2ToF4 fourierF4
  rw [← listSumF4_mul_left]
  refine listSumF4_congr _ _ (allExp3 mE) (fun z _ => ?_)
  dsimp only
  rw [polyEval_boolClausePoly, evalBoolClause_mod3VertexClause_decode1Hot, Bool.not_not]
  cases hMatch : (List.finRange mE).all (fun e => !isInc3 G v e || (z e == r0 e)) with
  | false => simp [boolToF4, F4.mul_zero_left, F4.mul_zero_right]
  | true =>
    simp only [boolToF4, ↓reduceIte, F4.mul_one_left]
    have hDot : dotF3 (dirInc G v) z = dotF3 (dirInc G v) r0 := by
      rw [dotF3_eq_listSumF3, dotF3_eq_listSumF3]
      refine listSumF3_congr _ _ (List.finRange mE) (fun e _ => ?_)
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hMatch
      rcases hMatch e (List.mem_finRange e) with hOut | hEq
      · rw [(dirInc_eq_zero_iff G v e).mpr hOut, mulF3_zero_left, mulF3_zero_left]
      · rw [eq_of_beq hEq]
    rw [dotF3_add_left, negF3_add, powOmega_add, hDot, F4.mul_comm (powOmega (negF3 (dotF3 α z)))]

/-- **SEMANTIC UNSATISFIABILITY OF `mod3TseitinCNF G` (`mod3TseitinCNF_unsat`):**
    Whenever the total graph charge `∑_{v ∈ V} charge v ≠ 0 (mod 3)`, NO Boolean assignment
    `a : BitVecN (2 * mE)` satisfies every clause of `mod3TseitinCNF G`! -/
theorem mod3TseitinCNF_unsat {nV mE : Nat} (G : Mod3DirGraph nV mE)
    (hOdd : listSumF3 G.charge (List.finRange nV) ≠ 0) :
    ∀ a : BitVecN (2 * mE), ∃ C ∈ mod3TseitinCNF G, evalBoolClause C a = false := by
  intro a
  by_cases hExcl : ∃ e : Fin mE, a (edgeVarA e) = true ∧ a (edgeVarB e) = true
  · rcases hExcl with ⟨e, hA, hB⟩
    refine ⟨[(edgeVarA e, false), (edgeVarB e, false)], ?_, ?_⟩
    · unfold mod3TseitinCNF mod3ExclusionClauses
      rw [List.mem_append]; left; exact List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
    · simp [evalBoolClause, hA, hB]
  · let z : Exp3 mE := fun e => if a (edgeVarA e) then 1 else if a (edgeVarB e) then 2 else 0
    have hDec : decode1Hot z = a := by
      funext i
      let e : Fin mE := ⟨i.val / 2, by omega⟩
      have hNotBoth : ¬ (a (edgeVarA e) = true ∧ a (edgeVarB e) = true) := fun h => hExcl ⟨e, h⟩
      by_cases hEven : i.val % 2 = 0
      · have hiEq : i = edgeVarA e := Fin.ext (by simp [edgeVarA, e]; omega)
        rw [hiEq, decode1Hot_edgeVarA]
        dsimp only [z]
        cases hA : a (edgeVarA e) with
        | true => rfl
        | false =>
          cases hB : a (edgeVarB e) with
          | true => rfl
          | false => rfl
      · have hiEq : i = edgeVarB e := Fin.ext (by simp [edgeVarB, e]; omega)
        rw [hiEq, decode1Hot_edgeVarB]
        dsimp only [z]
        cases hA : a (edgeVarA e) with
        | true =>
          cases hB : a (edgeVarB e) with
          | true => exact absurd ⟨hA, hB⟩ hNotBoth
          | false => rfl
        | false =>
          cases hB : a (edgeVarB e) with
          | true => rfl
          | false => rfl
    -- Handshaking mod 3: ∑_v dotF3 (dirInc G v) z = 0
    have hHand : listSumF3 (fun v => dotF3 (dirInc G v) z) (List.finRange nV) = 0 := by
      have h1 : listSumF3 (fun v => dotF3 (dirInc G v) z) (List.finRange nV) =
                listSumF3 (fun v => listSumF3 (fun e => mulF3 (dirInc G v e) (z e)) (List.finRange mE))
                          (List.finRange nV) :=
        listSumF3_congr _ _ _ (fun v _ => dotF3_eq_listSumF3 (dirInc G v) z)
      rw [h1, listSumF3_swap]
      refine listSumF3_zero_of_all _ _ (fun e _ => ?_)
      have hSplit : listSumF3 (fun v => mulF3 (dirInc G v e) (z e)) (List.finRange nV) =
          addF3 (listSumF3 (fun v => if v == G.src e then z e else 0) (List.finRange nV))
                (listSumF3 (fun v => if v == G.dst e then mulF3 2 (z e) else 0) (List.finRange nV)) := by
        rw [← listSumF3_add]
        refine listSumF3_congr _ _ (List.finRange nV) (fun v _ => ?_)
        unfold dirInc
        by_cases hs : G.src e = v
        · have hd : G.dst e ≠ v := fun h => G.no_loop e (hs.trans h.symm)
          have hbs1 : (G.src e == v) = true := by rw [hs]; simp
          have hbs2 : (v == G.src e) = true := by rw [hs]; simp
          have hbd2 : (v == G.dst e) = false := by
            cases hb : (v == G.dst e) with | false => rfl | true => exact absurd (eq_of_beq hb).symm hd
          simp [hbs1, hbs2, hbd2, mulF3_one_left, addF3_zero_right]
        · have hbs1 : (G.src e == v) = false := by
            cases hb : (G.src e == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hs
          have hbs2 : (v == G.src e) = false := by
            cases hb : (v == G.src e) with | false => rfl | true => exact absurd (eq_of_beq hb).symm hs
          by_cases hd : G.dst e = v
          · have hbd1 : (G.dst e == v) = true := by rw [hd]; simp
            have hbd2 : (v == G.dst e) = true := by rw [hd]; simp
            simp [hbs1, hbs2, hbd1, hbd2, addF3_zero_left]
          · have hbd1 : (G.dst e == v) = false := by
              cases hb : (G.dst e == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hd
            have hbd2 : (v == G.dst e) = false := by
              cases hb : (v == G.dst e) with | false => rfl | true => exact absurd (eq_of_beq hb).symm hd
            simp [hbs1, hbs2, hbd1, hbd2, mulF3_zero_left, addF3_zero_left]
      rw [hSplit,
          listSumF3_ite_unique (List.finRange nV) (List.nodup_finRange nV) (G.src e) (List.mem_finRange _) (z e),
          listSumF3_ite_unique (List.finRange nV) (List.nodup_finRange nV) (G.dst e) (List.mem_finRange _) (mulF3 2 (z e))]
      have hpt : ∀ r : Fin 3, addF3 r (mulF3 2 r) = 0 := by decide
      exact hpt (z e)
    -- Therefore some vertex v has dotF3 (dirInc G v) z ≠ G.charge v
    have hBadV : ∃ v : Fin nV, dotF3 (dirInc G v) z ≠ G.charge v := by
      apply Classical.byContradiction; intro hAll
      apply hOdd
      rw [← hHand]
      refine listSumF3_congr _ _ (List.finRange nV) (fun v _ => ?_)
      apply Classical.byContradiction; intro hNe; exact hAll ⟨v, Ne.symm hNe⟩
    rcases hBadV with ⟨v, hBad⟩
    let r0 : Exp3 mE := fun e => if isInc3 G v e then z e else 0
    have hDotEq : dotF3 (dirInc G v) r0 = dotF3 (dirInc G v) z := by
      rw [dotF3_eq_listSumF3, dotF3_eq_listSumF3]
      refine listSumF3_congr _ _ (List.finRange mE) (fun e _ => ?_)
      dsimp only [r0]
      cases hi : isInc3 G v e with
      | true => rfl
      | false => simp [(dirInc_eq_zero_iff G v e).mpr hi, mulF3_zero_left]
    refine ⟨mod3VertexClause G v r0, ?_, ?_⟩
    · unfold mod3TseitinCNF
      rw [List.mem_append]; right
      rw [List.mem_flatMap]; refine ⟨v, List.mem_finRange v, ?_⟩
      unfold mod3VertexClauses
      rw [List.mem_map]; refine ⟨r0, ?_, rfl⟩
      rw [List.mem_filter]; refine ⟨mem_allExp3 r0, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
      refine ⟨fun e _ => ?_, ?_⟩
      · dsimp only [r0]; cases isInc3 G v e <;> simp
      · rw [hDotEq]
        cases hb : (dotF3 (dirInc G v) z != G.charge v) with
        | true => rfl
        | false =>
          have hEq : dotF3 (dirInc G v) z = G.charge v := by
            simp only [bne, Bool.not_eq_false'] at hb; exact eq_of_beq hb
          exact absurd hEq hBad
    · rw [← hDec, evalBoolClause_mod3VertexClause_decode1Hot]
      have hAllT : (List.finRange mE).all (fun e => !isInc3 G v e || (z e == r0 e)) = true := by
        rw [List.all_eq_true]; intro e _
        dsimp only [r0]; cases isInc3 G v e <;> simp
      rw [hAllT]; rfl

/-- Graph coboundary `δu ∈ Exp3 mE` of vertex potential `u : Exp3 nV`:
    `(coboundary G u) e = u (src e) - u (dst e) (mod 3)`. -/
def coboundary {nV mE : Nat} (G : Mod3DirGraph nV mE) (u : Exp3 nV) : Exp3 mE :=
  fun e => subF3 (u (G.src e)) (u (G.dst e))

theorem coboundary_zero {nV mE : Nat} (G : Mod3DirGraph nV mE) :
    coboundary G (zeroExp3 nV) = zeroExp3 mE := by
  funext e; exact subF3_self 0

theorem coboundary_add {nV mE : Nat} (G : Mod3DirGraph nV mE) (u1 u2 : Exp3 nV) :
    coboundary G (addExp3 u1 u2) = addExp3 (coboundary G u1) (coboundary G u2) := by
  funext e; unfold coboundary addExp3
  have hpt : ∀ a1 b1 a2 b2 : Fin 3,
      subF3 (addF3 a1 a2) (addF3 b1 b2) = addF3 (subF3 a1 b1) (subF3 a2 b2) := by decide
  exact hpt (u1 (G.src e)) (u1 (G.dst e)) (u2 (G.src e)) (u2 (G.dst e))

theorem coboundary_neg {nV mE : Nat} (G : Mod3DirGraph nV mE) (u : Exp3 nV) :
    coboundary G (negExp3 u) = negExp3 (coboundary G u) := by
  funext e; unfold coboundary negExp3
  have hpt : ∀ a b : Fin 3, subF3 (negF3 a) (negF3 b) = negF3 (subF3 a b) := by decide
  exact hpt (u (G.src e)) (u (G.dst e))

theorem coboundary_sub {nV mE : Nat} (G : Mod3DirGraph nV mE) (u1 u2 : Exp3 nV) :
    coboundary G (subExp3 u1 u2) = subExp3 (coboundary G u1) (coboundary G u2) := by
  rw [subExp3_eq_add_neg, coboundary_add, coboundary_neg]; rfl

theorem coboundary_unit {nV mE : Nat} (G : Mod3DirGraph nV mE) (v : Fin nV) :
    coboundary G (unitExp3 v 1) = dirInc G v := by
  funext e; unfold coboundary unitExp3 dirInc
  by_cases hs : G.src e = v
  · have hd : G.dst e ≠ v := fun h => G.no_loop e (hs.trans h.symm)
    rw [hs, setExp3_self, setExp3_ne _ v (G.dst e) 1 hd]
    simp only [zeroExp3, beq_self_eq_true, ↓reduceIte]; decide
  · have hbs : (G.src e == v) = false := by
      cases hb : (G.src e == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hs
    rw [setExp3_ne _ v (G.src e) 1 hs, hbs]
    by_cases hd : G.dst e = v
    · rw [hd, setExp3_self]; simp only [zeroExp3, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]; decide
    · have hbd : (G.dst e == v) = false := by
        cases hb : (G.dst e == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hd
      rw [setExp3_ne _ v (G.dst e) 1 hd, hbd]; simp only [zeroExp3, Bool.false_eq_true, ↓reduceIte]; decide

/-- Exact algebraic characterization of connectedness of an edge subgraph `T : Fin mE → Bool`:
    every `Fin 3`-valued potential constant across all edges in `T` is globally constant. -/
def SubgraphConnected {nV mE : Nat} (G : Mod3DirGraph nV mE) (T : Fin mE → Bool) : Prop :=
  ∀ u : Exp3 nV, (∀ e : Fin mE, T e = true → u (G.src e) = u (G.dst e)) →
    ∀ x y : Fin nV, u x = u y

def GraphConnected {nV mE : Nat} (G : Mod3DirGraph nV mE) : Prop :=
  SubgraphConnected G (fun _ => true)

theorem graphConnected_of_subgraphConnected {nV mE : Nat} (G : Mod3DirGraph nV mE)
    (T : Fin mE → Bool) (hT : SubgraphConnected G T) : GraphConnected G :=
  fun u hu => hT u (fun e _ => hu e rfl)

theorem coboundary_eq_zero_const {nV mE : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (u : Exp3 nV) (h0 : coboundary G u = zeroExp3 mE) :
    ∀ x y : Fin nV, u x = u y := by
  refine hConn u (fun e _ => ?_)
  have he := congrFun h0 e
  unfold coboundary zeroExp3 at he
  have hpt : ∀ a b : Fin 3, subF3 a b = 0 → a = b := by decide
  exact hpt (u (G.src e)) (u (G.dst e)) he

/-- **UNIQUE SMALL-SUPPORT COBOUNDARY WITNESS (`coboundary_unique_small_supp`):**
    On any connected graph `G`, if `2 * K < nV`, `exp3Weight u1 ≤ K`, `exp3Weight u2 ≤ K`,
    and `coboundary G u1 = coboundary G u2`, then `u1 = u2`! -/
theorem coboundary_unique_small_supp {nV mE K : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (h2K : 2 * K < nV)
    (u1 u2 : Exp3 nV) (h1 : exp3Weight u1 ≤ K) (h2 : exp3Weight u2 ≤ K)
    (hEq : coboundary G u1 = coboundary G u2) : u1 = u2 := by
  let u := subExp3 u1 u2
  have hCob0 : coboundary G u = zeroExp3 mE := by
    dsimp only [u]; rw [coboundary_sub, hEq, subExp3_self]
  have hConst := coboundary_eq_zero_const G hConn u hCob0
  have hWtLe : exp3Weight u ≤ 2 * K := by
    dsimp only [u]; have := exp3Weight_sub_le u1 u2; omega
  have hU0 : ∀ x : Fin nV, u x = 0 := by
    intro x
    by_cases hx0 : u x = 0
    · exact hx0
    · exfalso
      have hAllNe : ∀ y : Fin nV, !(u y == 0) = true := by
        intro y
        have hy : u y ≠ 0 := by rw [← hConst x y]; exact hx0
        cases hb : (u y == 0) with
        | false => rfl
        | true => exact absurd (eq_of_beq hb) hy
      have hWtN : exp3Weight u = nV := by
        rw [exp3Weight_eq_countBool]
        have hCnt : countBool (fun y => !(u y == 0)) (List.finRange nV) =
                    countBool (fun _ => true) (List.finRange nV) :=
          countBool_eq_of_iff _ _ _ (fun y _ => hAllNe y)
        rw [hCnt, countBool_eq_listSum]
        have h1s : listSum (fun _ : Fin nV => if true then 1 else 0) (List.finRange nV) =
                   listSum (fun _ : Fin nV => 1) (List.finRange nV) := rfl
        rw [h1s, listSum_const, List.length_finRange, Nat.mul_one]
      omega
  funext x
  have hx := hU0 x
  dsimp only [u, subExp3] at hx
  have hpt : ∀ a b : Fin 3, subF3 a b = 0 → a = b := by decide
  exact hpt (u1 x) (u2 x) hx

/-- Edge cut size of vertex subset `S : BitVecN nV` in `G`. -/
def cutSize3 {nV mE : Nat} (G : Mod3DirGraph nV mE) (S : BitVecN nV) : Nat :=
  countBool (fun e : Fin mE => xor (S (G.src e)) (S (G.dst e))) (List.finRange mE)

/-- **SMALL-SET EDGE EXPANSION (`BoundaryExpander G K B`):**
    Every vertex set `S` with `K < |S| ≤ 2 * K` has strictly more than `B` boundary edges! -/
def BoundaryExpander {nV mE : Nat} (G : Mod3DirGraph nV mE) (K B : Nat) : Prop :=
  ∀ S : BitVecN nV, K < maskWeight S → maskWeight S ≤ 2 * K → B < cutSize3 G S

theorem cutSize3_supp_le_coboundary {nV mE : Nat} (G : Mod3DirGraph nV mE) (u : Exp3 nV) :
    let S : BitVecN nV := fun v => !(u v == 0)
    maskWeight S = exp3Weight u ∧ cutSize3 G S ≤ exp3Weight (coboundary G u) := by
  let S : BitVecN nV := fun v => !(u v == 0)
  refine ⟨?_, ?_⟩
  · rw [maskWeight_eq_countBool_finRange, exp3Weight_eq_countBool]
  · unfold cutSize3
    rw [exp3Weight_eq_countBool]
    refine countBool_le_of_imp _ _ (List.finRange mE) (fun e _ he => ?_)
    dsimp only [S] at he
    unfold coboundary
    have hpt : ∀ a b : Fin 3, xor (!(a == 0)) (!(b == 0)) = true → !(subF3 a b == 0) = true := by decide
    exact hpt (u (G.src e)) (u (G.dst e)) he

theorem small_supp_closure_of_expander {nV mE K B : Nat} (G : Mod3DirGraph nV mE)
    (hExp : BoundaryExpander G K B) (u : Exp3 nV)
    (hU2K : exp3Weight u ≤ 2 * K) (hCobLe : exp3Weight (coboundary G u) ≤ B) :
    exp3Weight u ≤ K := by
  by_cases hle : exp3Weight u ≤ K
  · exact hle
  · exfalso
    have ⟨hWt, hCut⟩ := cutSize3_supp_le_coboundary G u
    have hGt := hExp (fun v => !(u v == 0)) (by omega) (by omega)
    omega

/-- Unique relative `𝔽_4` phase `ω^{⟨u, charge⟩}` when `β = γ + coboundary u` with `|supp(u)| ≤ K`,
    else `0`. Uniqueness is guaranteed by `coboundary_unique_small_supp`. -/
def mod3Phase {nV mE : Nat} (G : Mod3DirGraph nV mE) (K : Nat) (γ β : Exp3 mE) : F4 :=
  listSumF4 (fun u =>
    if decide (exp3Weight u ≤ K) && (addExp3 γ (coboundary G u) == β)
    then powOmega (dotF3 u G.charge)
    else .zero) (allExp3 nV)

theorem mod3Phase_eq_of_witness {nV mE K : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (h2K : 2 * K < nV) (γ β : Exp3 mE)
    (u0 : Exp3 nV) (hu0 : exp3Weight u0 ≤ K) (hEq : addExp3 γ (coboundary G u0) = β) :
    mod3Phase G K γ β = powOmega (dotF3 u0 G.charge) := by
  unfold mod3Phase
  have hMatch : listSumF4 (fun u =>
      if decide (exp3Weight u ≤ K) && (addExp3 γ (coboundary G u) == β)
      then powOmega (dotF3 u G.charge) else .zero) (allExp3 nV) =
    listSumF4 (fun u => if u == u0 then powOmega (dotF3 u0 G.charge) else .zero) (allExp3 nV) := by
    refine listSumF4_congr _ _ (allExp3 nV) (fun u _ => ?_)
    by_cases hu : u = u0
    · subst hu; simp [hu0, hEq]
    · have hNe : (u == u0) = false := by
        cases hb : (u == u0) with | false => rfl | true => exact absurd (eq_of_beq hb) hu
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      cases hc : (decide (exp3Weight u ≤ K) && (addExp3 γ (coboundary G u) == β)) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hCobEq : coboundary G u = coboundary G u0 := by
          have h1 : addExp3 γ (coboundary G u) = addExp3 γ (coboundary G u0) := hc.2.trans hEq.symm
          have h2 := congrArg (fun x => subExp3 x γ) h1
          rw [addExp3_comm γ (coboundary G u), addExp3_sub_cancel,
              addExp3_comm γ (coboundary G u0), addExp3_sub_cancel] at h2
          exact h2
        exact absurd (coboundary_unique_small_supp G hConn h2K u u0 hc.1 hu0 hCobEq) hu
  rw [hMatch, listSumF4_ite_unique (allExp3 nV) (allExp3_nodup nV) u0 (mem_allExp3 u0)]

theorem mod3Phase_eq_zero_of_no_witness {nV mE K : Nat} (G : Mod3DirGraph nV mE) (γ β : Exp3 mE)
    (hNo : ∀ u : Exp3 nV, exp3Weight u ≤ K → addExp3 γ (coboundary G u) ≠ β) :
    mod3Phase G K γ β = .zero := by
  unfold mod3Phase
  refine listSumF4_zero_of_all _ _ (fun u _ => ?_)
  cases hc : (decide (exp3Weight u ≤ K) && (addExp3 γ (coboundary G u) == β)) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact absurd hc.2 (hNo u hc.1)

theorem mod3Phase_shift_cancel {nV mE K : Nat} (G : Mod3DirGraph nV mE) (γ β δ : Exp3 mE) :
    mod3Phase G K γ (addExp3 β δ) = mod3Phase G K (subExp3 γ δ) β := by
  unfold mod3Phase
  refine listSumF4_congr _ _ (allExp3 nV) (fun u _ => ?_)
  have hIff : (addExp3 γ (coboundary G u) == addExp3 β δ) =
              (addExp3 (subExp3 γ δ) (coboundary G u) == β) := by
    have hEqIff : addExp3 γ (coboundary G u) = addExp3 β δ ↔
                  addExp3 (subExp3 γ δ) (coboundary G u) = β := by
      constructor
      · intro h
        have h1 := congrArg (fun x => subExp3 x δ) h
        rw [addExp3_sub_cancel] at h1
        rw [← h1]; funext e; unfold addExp3 subExp3
        have hpt : ∀ a b c : Fin 3, addF3 (subF3 a c) b = subF3 (addF3 a b) c := by decide
        exact hpt (γ e) (coboundary G u e) (δ e)
      · intro h
        rw [← h]; funext e; unfold addExp3 subExp3
        have hpt : ∀ a b c : Fin 3, addF3 a b = addF3 (addF3 (subF3 a c) b) c := by decide
        exact hpt (γ e) (coboundary G u e) (δ e)
    cases h1 : (addExp3 γ (coboundary G u) == addExp3 β δ) with
    | true => simp [hEqIff.mp (eq_of_beq h1)]
    | false =>
      cases h2 : (addExp3 (subExp3 γ δ) (coboundary G u) == β) with
      | false => rfl
      | true =>
        have := hEqIff.mpr (eq_of_beq h2)
        rw [this, beq_self_eq_true] at h1; cases h1
  rw [hIff]

/-- **TRANSITIVITY & COCYCLE IDENTITY OF `mod3Phase` ON `S_{D+1}` (`mod3Phase_cocycle`):**
    If `η, β0, β` all have `exp3Weight ≤ D + 1`, and `β0 = η + coboundary u0` with `|supp(u0)| ≤ K`,
    then **`mod3Phase G K η β = F4.mul (powOmega (dotF3 u0 G.charge)) (mod3Phase G K β0 β)`**!! -/
theorem mod3Phase_cocycle {nV mE K D : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (h2K : 2 * K < nV)
    (hExp : BoundaryExpander G K (2 * (D + 1)))
    (η β0 β : Exp3 mE)
    (hη : exp3Weight η ≤ D + 1) (hβ0 : exp3Weight β0 ≤ D + 1) (hβ : exp3Weight β ≤ D + 1)
    (u0 : Exp3 nV) (hu0 : exp3Weight u0 ≤ K) (hLink : addExp3 η (coboundary G u0) = β0) :
    mod3Phase G K η β = F4.mul (powOmega (dotF3 u0 G.charge)) (mod3Phase G K β0 β) := by
  by_cases hEx : ∃ u : Exp3 nV, exp3Weight u ≤ K ∧ addExp3 β0 (coboundary G u) = β
  · rcases hEx with ⟨u, hu, hEq⟩
    let uTot := addExp3 u0 u
    have hEqTot : addExp3 η (coboundary G uTot) = β := by
      dsimp only [uTot]; rw [coboundary_add, ← addExp3_assoc, hLink, hEq]
    have hCobLe : exp3Weight (coboundary G uTot) ≤ 2 * (D + 1) := by
      have hSub : coboundary G uTot = subExp3 β η := by
        rw [← hEqTot, addExp3_comm η, addExp3_sub_cancel]
      rw [hSub]; have := exp3Weight_sub_le β η; omega
    have huTotK : exp3Weight uTot ≤ K :=
      small_supp_closure_of_expander G hExp uTot
        (Nat.le_trans (exp3Weight_add_le u0 u) (by omega)) hCobLe
    rw [mod3Phase_eq_of_witness G hConn h2K η β uTot huTotK hEqTot,
        mod3Phase_eq_of_witness G hConn h2K β0 β u hu hEq,
        ← powOmega_add, ← dotF3_add_left]
  · have hRHS : mod3Phase G K β0 β = .zero :=
      mod3Phase_eq_zero_of_no_witness G β0 β (fun u hu hEq => hEx ⟨u, hu, hEq⟩)
    have hLHS : mod3Phase G K η β = .zero := by
      refine mod3Phase_eq_zero_of_no_witness G η β (fun u1 hu1 hEq1 => ?_)
      let u2 := subExp3 u1 u0
      have hEq2 : addExp3 β0 (coboundary G u2) = β := by
        rw [← hLink, addExp3_assoc, ← coboundary_add]
        have hAdd : addExp3 u0 u2 = u1 := by
          dsimp only [u2]; rw [addExp3_comm, subExp3_add_cancel]
        rw [hAdd, hEq1]
      have hCob2 : exp3Weight (coboundary G u2) ≤ 2 * (D + 1) := by
        have hSub : coboundary G u2 = subExp3 β β0 := by
          rw [← hEq2, addExp3_comm β0, addExp3_sub_cancel]
        rw [hSub]; have := exp3Weight_sub_le β β0; omega
      exact hEx ⟨u2, small_supp_closure_of_expander G hExp u2 (Nat.le_trans (exp3Weight_sub_le u1 u0) (by omega)) hCob2, hEq2⟩
    rw [hLHS, hRHS, F4.mul_zero_right]

theorem mod3Phase_right_step {nV mE K D : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (h2K : 2 * K < nV)
    (hExp : BoundaryExpander G K (2 * (D + 1)))
    (γ β : Exp3 mE) (hγ : exp3Weight γ ≤ D + 1) (hβ : exp3Weight β ≤ D + 1)
    (u0 : Exp3 nV) (hu0 : exp3Weight u0 ≤ K)
    (hβ' : exp3Weight (addExp3 β (coboundary G u0)) ≤ D + 1) :
    mod3Phase G K γ (addExp3 β (coboundary G u0)) =
    F4.mul (powOmega (dotF3 u0 G.charge)) (mod3Phase G K γ β) := by
  let β' := addExp3 β (coboundary G u0)
  by_cases hEx : ∃ u : Exp3 nV, exp3Weight u ≤ K ∧ addExp3 γ (coboundary G u) = β
  · rcases hEx with ⟨u, hu, hEq⟩
    let uTot := addExp3 u u0
    have hEqTot : addExp3 γ (coboundary G uTot) = β' := by
      dsimp only [uTot, β']; rw [coboundary_add, ← addExp3_assoc, hEq]
    have hCobLe : exp3Weight (coboundary G uTot) ≤ 2 * (D + 1) := by
      have hSub : coboundary G uTot = subExp3 β' γ := by
        rw [← hEqTot, addExp3_comm γ, addExp3_sub_cancel]
      rw [hSub]; have := exp3Weight_sub_le β' γ; dsimp only [β'] at *; omega
    have huTotK : exp3Weight uTot ≤ K :=
      small_supp_closure_of_expander G hExp uTot
        (Nat.le_trans (exp3Weight_add_le u u0) (by omega)) hCobLe
    rw [mod3Phase_eq_of_witness G hConn h2K γ β' uTot huTotK hEqTot,
        mod3Phase_eq_of_witness G hConn h2K γ β u hu hEq,
        ← powOmega_add, ← dotF3_add_left]
    dsimp only [uTot]; rw [addExp3_comm u u0]
  · have hRHS : mod3Phase G K γ β = .zero :=
      mod3Phase_eq_zero_of_no_witness G γ β (fun u hu hEq => hEx ⟨u, hu, hEq⟩)
    have hLHS : mod3Phase G K γ β' = .zero := by
      refine mod3Phase_eq_zero_of_no_witness G γ β' (fun u1 hu1 hEq1 => ?_)
      let u2 := subExp3 u1 u0
      have hEq2 : addExp3 γ (coboundary G u2) = β := by
        have h1 : addExp3 (addExp3 γ (coboundary G u2)) (coboundary G u0) = β' := by
          rw [addExp3_assoc, ← coboundary_add]
          dsimp only [u2]; rw [subExp3_add_cancel]; exact hEq1
        have h2 := congrArg (fun x => subExp3 x (coboundary G u0)) h1
        rw [addExp3_sub_cancel] at h2
        dsimp only [β'] at h2; rw [addExp3_sub_cancel] at h2; exact h2
      have hCob2 : exp3Weight (coboundary G u2) ≤ 2 * (D + 1) := by
        have hSub : coboundary G u2 = subExp3 β γ := by
          rw [← hEq2, addExp3_comm γ, addExp3_sub_cancel]
        rw [hSub]; have := exp3Weight_sub_le β γ; omega
      exact hEx ⟨u2, small_supp_closure_of_expander G hExp u2 (Nat.le_trans (exp3Weight_sub_le u1 u0) (by omega)) hCob2, hEq2⟩
    rw [hLHS, hRHS, F4.mul_zero_right]

/-- **GRIGORIEV–BGIP DEGREE-`D` `𝔽_4` PSEUDO-IDEAL FUNCTIONAL `mod3PseudoL G K D γ P`:**
    Sums `P β · mod3Phase G K γ β` over all `β ∈ S_{D+1}`. -/
def mod3PseudoL {nV mE : Nat} (G : Mod3DirGraph nV mE) (K D : Nat) (γ : Exp3 mE) (P : PolyF4 mE) : F4 :=
  listSumF4 (fun β => if decide (exp3Weight β ≤ D + 1) then F4.mul (P β) (mod3Phase G K γ β) else .zero)
            (allExp3 mE)

theorem mod3PseudoL_zero {nV mE : Nat} (G : Mod3DirGraph nV mE) (K D : Nat) (γ : Exp3 mE) :
    mod3PseudoL G K D γ polyF4Zero = .zero := by
  unfold mod3PseudoL polyF4Zero
  refine listSumF4_zero_of_all _ _ (fun β _ => ?_)
  cases decide (exp3Weight β ≤ D + 1) <;> simp [F4.mul_zero_left]

theorem mod3PseudoL_add {nV mE : Nat} (G : Mod3DirGraph nV mE) (K D : Nat) (γ : Exp3 mE)
    (P Q : PolyF4 mE) :
    mod3PseudoL G K D γ (polyF4Add P Q) =
    F4.add (mod3PseudoL G K D γ P) (mod3PseudoL G K D γ Q) := by
  unfold mod3PseudoL polyF4Add
  rw [← listSumF4_add]
  refine listSumF4_congr _ _ (allExp3 mE) (fun β _ => ?_)
  cases decide (exp3Weight β ≤ D + 1) <;> simp [F4.mul_add_left, F4.add_zero_left]

theorem mod3PseudoL_scale {nV mE : Nat} (G : Mod3DirGraph nV mE) (K D : Nat) (γ : Exp3 mE)
    (c : F4) (P : PolyF4 mE) :
    mod3PseudoL G K D γ (polyF4Scale c P) = F4.mul c (mod3PseudoL G K D γ P) := by
  unfold mod3PseudoL polyF4Scale
  rw [← listSumF4_mul_left]
  refine listSumF4_congr _ _ (allExp3 mE) (fun β _ => ?_)
  cases decide (exp3Weight β ≤ D + 1) <;> simp [F4.mul_assoc, F4.mul_zero_right]

/-- If `P` is supported on `S_D` and `L_γ(P) = 0` for all `γ ∈ S_D`, then `L_η(P) = 0` for ALL `η ∈ S_{D+1}`! -/
theorem mod3PseudoL_extend_to_succ {nV mE K D : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (h2K : 2 * K < nV)
    (hExp : BoundaryExpander G K (2 * (D + 1)))
    (P : PolyF4 mE) (hWt : polyF4WeightLe P D)
    (hVanD : ∀ γ : Exp3 mE, exp3Weight γ ≤ D → mod3PseudoL G K D γ P = .zero)
    (η : Exp3 mE) (hη : exp3Weight η ≤ D + 1) :
    mod3PseudoL G K D η P = .zero := by
  by_cases hHit : ∃ β0 : Exp3 mE, exp3Weight β0 ≤ D ∧
      ∃ u0 : Exp3 nV, exp3Weight u0 ≤ K ∧ addExp3 η (coboundary G u0) = β0
  · rcases hHit with ⟨β0, hβ0, u0, hu0, hLink⟩
    have hEq : mod3PseudoL G K D η P =
               F4.mul (powOmega (dotF3 u0 G.charge)) (mod3PseudoL G K D β0 P) := by
      unfold mod3PseudoL
      rw [← listSumF4_mul_left]
      refine listSumF4_congr _ _ (allExp3 mE) (fun β _ => ?_)
      cases hDec : decide (exp3Weight β ≤ D + 1) with
      | false => simp [F4.mul_zero_right]
      | true =>
        simp only [↓reduceIte]
        have hβLe : exp3Weight β ≤ D + 1 := of_decide_eq_true hDec
        rw [mod3Phase_cocycle G hConn h2K hExp η β0 β hη (by omega) hβLe u0 hu0 hLink,
            F4.mul_comm (P β), F4.mul_assoc, F4.mul_comm (mod3Phase G K β0 β)]
    rw [hEq, hVanD β0 hβ0, F4.mul_zero_right]
  · unfold mod3PseudoL
    refine listSumF4_zero_of_all _ _ (fun β _ => ?_)
    cases hDec : decide (exp3Weight β ≤ D + 1) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      by_cases hP0 : P β = .zero
      · rw [hP0, F4.mul_zero_left]
      · have hβD : exp3Weight β ≤ D := hWt β hP0
        have hPh0 : mod3Phase G K η β = .zero :=
          mod3Phase_eq_zero_of_no_witness G η β (fun u hu hEq => hHit ⟨β, hβD, u, hu, hEq⟩)
        rw [hPh0, F4.mul_zero_right]

/-- Exact shift-multiplication law: for `P` supported on `S_D` and `γ ∈ S_D`,
    `L_γ(z_e^r · P) = L_{γ - r·e}(P)`! -/
theorem mod3PseudoL_shiftMul {nV mE K D : Nat} (G : Mod3DirGraph nV mE)
    (P : PolyF4 mE) (hWt : polyF4WeightLe P D)
    (e : Fin mE) (r : Fin 3) (γ : Exp3 mE) :
    mod3PseudoL G K D γ (polyF4ShiftMul e r P) =
    mod3PseudoL G K D (subExp3 γ (unitExp3 e r)) P := by
  unfold mod3PseudoL polyF4ShiftMul
  rw [← listSumF4_addExp3_shift
        (fun β => if decide (exp3Weight β ≤ D + 1)
                  then F4.mul (P (subExp3 β (unitExp3 e r))) (mod3Phase G K γ β) else .zero)
        (unitExp3 e r)]
  refine listSumF4_congr _ _ (allExp3 mE) (fun β _ => ?_)
  rw [addExp3_sub_cancel, mod3Phase_shift_cancel]
  by_cases hP0 : P β = .zero
  · rw [hP0]
    cases decide (exp3Weight (addExp3 β (unitExp3 e r)) ≤ D + 1) <;>
    cases decide (exp3Weight β ≤ D + 1) <;> simp [F4.mul_zero_left]
  · have hβD : exp3Weight β ≤ D := hWt β hP0
    have h1 : exp3Weight (addExp3 β (unitExp3 e r)) ≤ D + 1 :=
      Nat.le_trans (exp3Weight_add_unitExp3_le β e r) (by omega)
    have h2 : exp3Weight β ≤ D + 1 := by omega
    simp [h1, h2]

/-- Every forbidden vertex clause `mod3VertexClause G v r0` (`deg(v) ≤ D`, `⟨∂v, r0⟩ ≠ charge v`)
    is annihilated by `mod3PseudoL G K D γ` for ALL `γ ∈ S_D`! -/
theorem mod3PseudoL_vertexClause_zero {nV mE K D : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (hK1 : 1 ≤ K) (h2K : 2 * K < nV)
    (hExp : BoundaryExpander G K (2 * (D + 1)))
    (v : Fin nV) (hDeg : vertexDeg3 G v ≤ D)
    (r0 : Exp3 mE) (hForb : dotF3 (dirInc G v) r0 ≠ G.charge v)
    (γ : Exp3 mE) (hγ : exp3Weight γ ≤ D) :
    mod3PseudoL G K D γ (embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0))) = .zero := by
  let Q := embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0))
  let S := mod3PseudoL G K D γ Q
  let d : Fin 3 := subF3 (G.charge v) (dotF3 (dirInc G v) r0)
  have hdNe : d ≠ 0 := by
    intro h0; apply hForb
    have hpt : ∀ a b : Fin 3, subF3 a b = 0 → b = a := by decide
    exact hpt (G.charge v) (dotF3 (dirInc G v) r0) h0
  have hFix : F4.mul (powOmega d) S = S := by
    dsimp only [S, mod3PseudoL]
    rw [← listSumF4_mul_left,
        ← listSumF4_addExp3_shift
          (fun β => if decide (exp3Weight β ≤ D + 1) then F4.mul (Q β) (mod3Phase G K γ β) else .zero)
          (dirInc G v)]
    refine listSumF4_congr _ _ (allExp3 mE) (fun β _ => ?_)
    have hShiftQ := embed_mod3VertexClause_shift G v r0 β
    by_cases hQ0 : Q β = .zero
    · have hQ'0 : Q (addExp3 β (dirInc G v)) = .zero := by
        change embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0)) (addExp3 β (dirInc G v)) = .zero
        rw [hShiftQ]; change F4.mul _ (Q β) = .zero; rw [hQ0, F4.mul_zero_right]
      rw [hQ0, hQ'0]
      cases decide (exp3Weight β ≤ D + 1) <;>
      cases decide (exp3Weight (addExp3 β (dirInc G v)) ≤ D + 1) <;>
      simp [F4.mul_zero_left, F4.mul_zero_right]
    · have hSupp : ∀ e : Fin mE, isInc3 G v e = false → β e = 0 := by
        intro e hOut
        apply Classical.byContradiction; intro hNe
        exact hQ0 (embed_mod3VertexClause_support G v r0 β e hOut hNe)
      have hSupp' : ∀ e : Fin mE, isInc3 G v e = false → addExp3 β (dirInc G v) e = 0 := by
        intro e hOut
        unfold addExp3
        rw [hSupp e hOut, (dirInc_eq_zero_iff G v e).mpr hOut, addF3_zero_left]
      have hβD : exp3Weight β ≤ D :=
        Nat.le_trans (embed_mod3VertexClause_weightLe G v r0 β hQ0) hDeg
      have hβ'D : exp3Weight (addExp3 β (dirInc G v)) ≤ D := by
        rw [exp3Weight_eq_countBool]
        have hLe : countBool (fun e => !(addExp3 β (dirInc G v) e == 0)) (List.finRange mE) ≤
                   vertexDeg3 G v := by
          unfold vertexDeg3
          refine countBool_le_of_imp _ _ (List.finRange mE) (fun e _ he => ?_)
          cases hi : isInc3 G v e with
          | true => rfl
          | false => rw [hSupp' e hi] at he; simp at he
        exact Nat.le_trans hLe hDeg
      have h1 : exp3Weight β ≤ D + 1 := by omega
      have h2 : exp3Weight (addExp3 β (dirInc G v)) ≤ D + 1 := by omega
      simp only [h1, h2, decide_true, ↓reduceIte]
      have hStep := mod3Phase_right_step G hConn h2K hExp γ β (by omega) h1
                      (unitExp3 v 1) (Nat.le_trans (exp3Weight_unitExp3_le v 1) hK1)
                      (by rw [coboundary_unit]; exact h2)
      rw [coboundary_unit, dotF3_unitExp3_left, mulF3_one_left] at hStep
      rw [hStep]
      change F4.mul (powOmega d) (F4.mul (Q β) (mod3Phase G K γ β)) =
             F4.mul (embedF2ToF4 (boolClausePoly (mod3VertexClause G v r0)) (addExp3 β (dirInc G v)))
                    (F4.mul (powOmega (G.charge v)) (mod3Phase G K γ β))
      rw [hShiftQ]
      change F4.mul (powOmega (subF3 (G.charge v) (dotF3 (dirInc G v) r0))) (F4.mul (Q β) (mod3Phase G K γ β)) =
             F4.mul (F4.mul (powOmega (negF3 (dotF3 (dirInc G v) r0))) (Q β))
                    (F4.mul (powOmega (G.charge v)) (mod3Phase G K γ β))
      rw [subF3, powOmega_add]
      have hAC : ∀ a b c x : F4,
          F4.mul (F4.mul a b) (F4.mul c x) = F4.mul (F4.mul b c) (F4.mul a x) := by
        intro a b c x; cases a <;> cases b <;> cases c <;> cases x <;> rfl
      exact hAC _ _ _ _
  exact F4.mul_powOmega_fix_zero d hdNe S hFix

/-- **`PC / 𝔽_2` SOUNDNESS ENGINE FOR `mod3TseitinCNF G` (`mod3_tseitin_pc_deriv_vanishes`):**
    For EVERY `p : PolyF2 (2 * mE)` derivable in `PCDeriv (cnfPolys (mod3TseitinCNF G)) D`,
    and EVERY `γ ∈ Exp3 mE` with `exp3Weight γ ≤ D`,
      **`mod3PseudoL G K D γ (embedF2ToF4 p) = F4.zero`**!! -/
theorem mod3_tseitin_pc_deriv_vanishes {nV mE K D : Nat} (G : Mod3DirGraph nV mE)
    (hConn : GraphConnected G) (hK1 : 1 ≤ K) (h2K : 2 * K < nV)
    (hExp : BoundaryExpander G K (2 * (D + 1)))
    (hMaxDeg : ∀ v : Fin nV, vertexDeg3 G v ≤ D)
    {p : PolyF2 (2 * mE)} (hDer : PCDeriv (cnfPolys (mod3TseitinCNF G)) D p) :
    ∀ γ : Exp3 mE, exp3Weight γ ≤ D → mod3PseudoL G K D γ (embedF2ToF4 p) = .zero := by
  induction hDer with
  | zeroStep =>
    intro γ _; rw [embedF2ToF4_zero]; exact mod3PseudoL_zero G K D γ
  | @axiomStep p hMem _ =>
    intro γ hγ
    unfold cnfPolys at hMem
    simp only [List.mem_map] at hMem
    rcases hMem with ⟨C, hC, rfl⟩
    unfold mod3TseitinCNF at hC
    rw [List.mem_append] at hC
    rcases hC with hEx | hVert
    · unfold mod3ExclusionClauses at hEx
      simp only [List.mem_map] at hEx
      rcases hEx with ⟨e, _, rfl⟩
      rw [embedF2ToF4_exclusion_zero]; exact mod3PseudoL_zero G K D γ
    · simp only [List.mem_flatMap] at hVert
      rcases hVert with ⟨v, _, hCv⟩
      unfold mod3VertexClauses at hCv
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true] at hCv
      rcases hCv with ⟨r0, ⟨_, _, hNeB⟩, rfl⟩
      have hForb : dotF3 (dirInc G v) r0 ≠ G.charge v := by
        intro hEq; rw [hEq] at hNeB; simp at hNeB
      exact mod3PseudoL_vertexClause_zero G hConn hK1 h2K hExp v (hMaxDeg v) r0 hForb γ hγ
  | @addStep p q _ _ ih1 ih2 =>
    intro γ hγ
    rw [embedF2ToF4_add, mod3PseudoL_add, ih1 γ hγ, ih2 γ hγ]; rfl
  | @mulVarStep i p hp _ ih =>
    intro γ hγ
    have hWtP : polyF4WeightLe (embedF2ToF4 p) D := embedF2ToF4_weightLe (pcDeriv_degLe hp)
    let e : Fin mE := ⟨i.val / 2, by omega⟩
    have hVan1 : mod3PseudoL G K D (subExp3 γ (unitExp3 e 1)) (embedF2ToF4 p) = .zero :=
      mod3PseudoL_extend_to_succ G hConn h2K hExp (embedF2ToF4 p) hWtP ih _
        (Nat.le_trans (exp3Weight_sub_unitExp3_le γ e 1) (by omega))
    have hVan2 : mod3PseudoL G K D (subExp3 γ (unitExp3 e 2)) (embedF2ToF4 p) = .zero :=
      mod3PseudoL_extend_to_succ G hConn h2K hExp (embedF2ToF4 p) hWtP ih _
        (Nat.le_trans (exp3Weight_sub_unitExp3_le γ e 2) (by omega))
    by_cases hEven : i.val % 2 = 0
    · have hiEq : i = edgeVarA e := Fin.ext (by simp [edgeVarA, e]; omega)
      rw [hiEq, embedF2ToF4_mulVar_edgeA, mod3PseudoL_add, mod3PseudoL_add,
          mod3PseudoL_scale, mod3PseudoL_scale,
          mod3PseudoL_shiftMul G _ hWtP e 1 γ, mod3PseudoL_shiftMul G _ hWtP e 2 γ,
          ih γ hγ, hVan1, hVan2]
      rfl
    · have hiEq : i = edgeVarB e := Fin.ext (by simp [edgeVarB, e]; omega)
      rw [hiEq, embedF2ToF4_mulVar_edgeB, mod3PseudoL_add, mod3PseudoL_add,
          mod3PseudoL_scale, mod3PseudoL_scale,
          mod3PseudoL_shiftMul G _ hWtP e 1 γ, mod3PseudoL_shiftMul G _ hWtP e 2 γ,
          ih γ hγ, hVan1, hVan2]
      rfl

/-- Explicit chord monomial masks: at most one of `{a_e, b_e}` per chord edge `e ∈ chords`,
    total weight `≤ d`. Exact cardinality `= ∑_{j=0}^d \binom{chords.length}{j} 2^j`! -/
def chordMasks {mE : Nat} : List (Fin mE) → Nat → List (BitVecN (2 * mE))
  | [], _ => [zeroVec (2 * mE)]
  | _ :: _, 0 => [zeroVec (2 * mE)]
  | e :: rest, d + 1 =>
    chordMasks rest (d + 1) ++
    (chordMasks rest d).map (fun m => setBit m (edgeVarA e) true) ++
    (chordMasks rest d).map (fun m => setBit m (edgeVarB e) true)

def weightedBinomSum (k d : Nat) : Nat :=
  listSum (fun j => natBinom k j * 2 ^ j) (List.range (d + 1))

theorem weightedBinomSum_zero_left (d : Nat) : weightedBinomSum 0 d = 1 := by
  unfold weightedBinomSum
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, listSum_append, ih]
    simp [listSum, natBinom]

theorem weightedBinomSum_zero_right (k : Nat) : weightedBinomSum k 0 = 1 := by
  unfold weightedBinomSum
  have hR1 : List.range 1 = [0] := rfl
  rw [hR1]; simp [listSum, natBinom]

theorem weightedBinomSum_succ_left (k d : Nat) :
    weightedBinomSum (k + 1) (d + 1) = weightedBinomSum k (d + 1) + 2 * weightedBinomSum k d := by
  unfold weightedBinomSum
  induction d with
  | zero =>
    have hR2 : List.range 2 = [0, 1] := rfl
    have hR1 : List.range 1 = [0] := rfl
    rw [hR2, hR1]; simp [listSum, natBinom]; omega
  | succ d ih =>
    rw [List.range_succ, listSum_append, ih]
    have hR2 : List.range (d + 1 + 1) = List.range (d + 1) ++ [d + 1] := List.range_succ
    rw [listSum_append, hR2, listSum_append]
    simp only [listSum, Nat.add_zero]
    have hPas : natBinom (k + 1) (d + 2) = natBinom k (d + 1) + natBinom k (d + 2) := rfl
    have hPow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
    rw [hPas, Nat.add_mul, hPow]
    have hAssoc : natBinom k (d + 1) * (2 * 2 ^ (d + 1)) = 2 * (natBinom k (d + 1) * 2 ^ (d + 1)) := by ac_rfl
    rw [hAssoc]; omega

theorem chordMasks_length {mE : Nat} (chords : List (Fin mE)) (d : Nat) :
    (chordMasks chords d).length = weightedBinomSum chords.length d := by
  induction chords generalizing d with
  | nil => simp [chordMasks, weightedBinomSum_zero_left]
  | cons e rest ih =>
    cases d with
    | zero => simp [chordMasks, weightedBinomSum_zero_right]
    | succ d =>
      simp only [chordMasks, List.length_append, List.length_map, List.length_cons, ih]
      rw [weightedBinomSum_succ_left]; omega

theorem chordMasks_props {mE : Nat} (chords : List (Fin mE)) (hNd : chords.Nodup) (d : Nat) :
    ∀ mask ∈ chordMasks chords d,
      maskWeight mask ≤ d ∧
      (∀ e : Fin mE, e ∉ chords → mask (edgeVarA e) = false ∧ mask (edgeVarB e) = false) ∧
      (∀ e : Fin mE, ¬ (mask (edgeVarA e) = true ∧ mask (edgeVarB e) = true)) := by
  induction chords generalizing d with
  | nil =>
    intro mask hm
    simp only [chordMasks, List.mem_singleton] at hm; subst hm
    exact ⟨by rw [maskWeight_zero]; omega, fun _ _ => ⟨rfl, rfl⟩, fun _ ⟨h, _⟩ => by cases h⟩
  | cons e0 rest ih =>
    rw [List.nodup_cons] at hNd
    cases d with
    | zero =>
      intro mask hm
      simp only [chordMasks, List.mem_singleton] at hm; subst hm
      exact ⟨by rw [maskWeight_zero]; exact Nat.le_refl 0, fun _ _ => ⟨rfl, rfl⟩, fun _ ⟨h, _⟩ => by cases h⟩
    | succ d =>
      intro mask hm
      simp only [chordMasks, List.mem_append, List.mem_map] at hm
      rcases hm with (h0 | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
      · rcases ih hNd.2 (d + 1) mask h0 with ⟨hWt, hOut, hExcl⟩
        exact ⟨hWt, fun e he => hOut e (fun h => he (List.Mem.tail _ h)), hExcl⟩
      · rcases ih hNd.2 d m hm with ⟨hWt, hOut, hExcl⟩
        refine ⟨Nat.le_trans (maskWeight_setBit_true_le m (edgeVarA e0)) (by omega), ?_, ?_⟩
        · intro e he
          have hNe : e ≠ e0 := fun h => he (h ▸ List.Mem.head _)
          have hNeA : edgeVarA e ≠ edgeVarA e0 := fun h => hNe (Fin.ext (by
            have hv := congrArg Fin.val h; simp [edgeVarA] at hv; omega))
          have hNeB : edgeVarB e ≠ edgeVarA e0 := fun h => by
            have hv := congrArg Fin.val h; simp [edgeVarA, edgeVarB] at hv; omega
          rw [setBit_ne _ _ _ _ hNeA, setBit_ne _ _ _ _ hNeB]
          exact hOut e (fun h => he (List.Mem.tail _ h))
        · intro e ⟨hA, hB⟩
          by_cases hee : e = e0
          · subst hee
            have hNeBA : edgeVarB e ≠ edgeVarA e := fun h => by
              have hv := congrArg Fin.val h; simp [edgeVarA, edgeVarB] at hv
            rw [setBit_ne _ _ _ _ hNeBA] at hB
            have hF := (hOut e hNd.1).2; rw [hF] at hB; cases hB
          · have hNeA : edgeVarA e ≠ edgeVarA e0 := fun h => hee (Fin.ext (by
              have hv := congrArg Fin.val h; simp [edgeVarA] at hv; omega))
            have hNeB : edgeVarB e ≠ edgeVarA e0 := fun h => by
              have hv := congrArg Fin.val h; simp [edgeVarA, edgeVarB] at hv; omega
            rw [setBit_ne _ _ _ _ hNeA] at hA
            rw [setBit_ne _ _ _ _ hNeB] at hB
            exact hExcl e ⟨hA, hB⟩
      · rcases ih hNd.2 d m hm with ⟨hWt, hOut, hExcl⟩
        refine ⟨Nat.le_trans (maskWeight_setBit_true_le m (edgeVarB e0)) (by omega), ?_, ?_⟩
        · intro e he
          have hNe : e ≠ e0 := fun h => he (h ▸ List.Mem.head _)
          have hNeA : edgeVarA e ≠ edgeVarB e0 := fun h => by
            have hv := congrArg Fin.val h; simp [edgeVarA, edgeVarB] at hv; omega
          have hNeB : edgeVarB e ≠ edgeVarB e0 := fun h => hNe (Fin.ext (by
            have hv := congrArg Fin.val h; simp [edgeVarB] at hv; omega))
          rw [setBit_ne _ _ _ _ hNeA, setBit_ne _ _ _ _ hNeB]
          exact hOut e (fun h => he (List.Mem.tail _ h))
        · intro e ⟨hA, hB⟩
          by_cases hee : e = e0
          · subst hee
            have hNeAB : edgeVarA e ≠ edgeVarB e := fun h => by
              have hv := congrArg Fin.val h; simp [edgeVarA, edgeVarB] at hv
            rw [setBit_ne _ _ _ _ hNeAB] at hA
            have hF := (hOut e hNd.1).1; rw [hF] at hA; cases hA
          · have hNeA : edgeVarA e ≠ edgeVarB e0 := fun h => by
              have hv := congrArg Fin.val h; simp [edgeVarA, edgeVarB] at hv; omega
            have hNeB : edgeVarB e ≠ edgeVarB e0 := fun h => hee (Fin.ext (by
              have hv := congrArg Fin.val h; simp [edgeVarB] at hv; omega))
            rw [setBit_ne _ _ _ _ hNeA] at hA
            rw [setBit_ne _ _ _ _ hNeB] at hB
            exact hExcl e ⟨hA, hB⟩

theorem chordMasks_nodup {mE : Nat} (chords : List (Fin mE)) (hNd : chords.Nodup) (d : Nat) :
    (chordMasks chords d).Nodup := by
  have hApp : ∀ {α : Type} (xs ys : List α), xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, x ∉ ys) → (xs ++ ys).Nodup := by
    intro α xs ys hxs hys hdisj
    induction xs with
    | nil => exact hys
    | cons a rest ihx =>
      rw [List.nodup_cons] at hxs
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ?_, ihx hxs.2 (fun y hy => hdisj y (List.Mem.tail _ hy))⟩
      rw [List.mem_append] at hm
      rcases hm with h1 | h2
      · exact hxs.1 h1
      · exact hdisj a (List.Mem.head _) h2
  induction chords generalizing d with
  | nil => simp [chordMasks]
  | cons e0 rest ih =>
    rw [List.nodup_cons] at hNd
    cases d with
    | zero => simp [chordMasks]
    | succ d =>
      simp only [chordMasks]
      have hRestD1 := ih hNd.2 (d + 1)
      have hRestD  := ih hNd.2 d
      have hInjA : ∀ a ∈ chordMasks rest d, ∀ b ∈ chordMasks rest d,
          setBit a (edgeVarA e0) true = setBit b (edgeVarA e0) true → a = b := by
        intro a ha b hb hEq
        funext i
        by_cases hi : i = edgeVarA e0
        · rw [hi, ((chordMasks_props rest hNd.2 d a ha).2.1 e0 hNd.1).1,
                  ((chordMasks_props rest hNd.2 d b hb).2.1 e0 hNd.1).1]
        · have h := congrFun hEq i
          rw [setBit_ne _ _ _ _ hi, setBit_ne _ _ _ _ hi] at h; exact h
      have hInjB : ∀ a ∈ chordMasks rest d, ∀ b ∈ chordMasks rest d,
          setBit a (edgeVarB e0) true = setBit b (edgeVarB e0) true → a = b := by
        intro a ha b hb hEq
        funext i
        by_cases hi : i = edgeVarB e0
        · rw [hi, ((chordMasks_props rest hNd.2 d a ha).2.1 e0 hNd.1).2,
                  ((chordMasks_props rest hNd.2 d b hb).2.1 e0 hNd.1).2]
        · have h := congrFun hEq i
          rw [setBit_ne _ _ _ _ hi, setBit_ne _ _ _ _ hi] at h; exact h
      have hMapNd : ∀ (f : BitVecN (2 * mE) → BitVecN (2 * mE)) (xs : List (BitVecN (2 * mE))),
          xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup := by
        intro f xs hxs hInj
        induction xs with
        | nil => simp
        | cons a tl iht =>
          rw [List.nodup_cons] at hxs
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, iht hxs.2 (fun x hx y hy h => hInj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) h)⟩
          simp only [List.mem_map] at hm
          rcases hm with ⟨b, hb, hfb⟩
          have hab := hInj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
          rw [hab] at hb; exact hxs.1 hb
      have hNdA := hMapNd _ _ hRestD hInjA
      have hNdB := hMapNd _ _ hRestD hInjB
      have hDisj0A : ∀ x ∈ chordMasks rest (d + 1),
          x ∉ (chordMasks rest d).map (fun m => setBit m (edgeVarA e0) true) := by
        intro x hx hA
        simp only [List.mem_map] at hA; rcases hA with ⟨m, _, rfl⟩
        have h1 := ((chordMasks_props rest hNd.2 (d + 1) _ hx).2.1 e0 hNd.1).1
        rw [setBit_self] at h1; cases h1
      have hDisj01B : ∀ x ∈ chordMasks rest (d + 1) ++ (chordMasks rest d).map (fun m => setBit m (edgeVarA e0) true),
          x ∉ (chordMasks rest d).map (fun m => setBit m (edgeVarB e0) true) := by
        intro x hx hB
        simp only [List.mem_map] at hB; rcases hB with ⟨m, _, rfl⟩
        rw [List.mem_append] at hx
        rcases hx with h0 | hA
        · have h1 := ((chordMasks_props rest hNd.2 (d + 1) _ h0).2.1 e0 hNd.1).2
          rw [setBit_self] at h1; cases h1
        · simp only [List.mem_map] at hA; rcases hA with ⟨m2, hm2, hEq⟩
          have h1 := congrFun hEq (edgeVarB e0)
          have hNeBA : edgeVarB e0 ≠ edgeVarA e0 := fun h => by
            have hv := congrArg Fin.val h; simp [edgeVarA, edgeVarB] at hv
          rw [setBit_self, setBit_ne _ _ _ _ hNeBA] at h1
          have hF := ((chordMasks_props rest hNd.2 d m2 hm2).2.1 e0 hNd.1).2
          rw [hF] at h1; cases h1
      exact hApp _ _ (hApp _ _ hRestD1 hNdA hDisj0A) hNdB hDisj01B

theorem polyLinComb_monomials_coeff {n : Nat} (masks : List (BitVecN n)) (hNd : masks.Nodup)
    (c : BitVecN masks.length) (m : BitVecN n) :
    polyLinComb (masks.map polyMonomial)
      (fun i => c ⟨i.val, by have h := i.isLt; simp only [List.length_map] at h; exact h⟩) m =
    (List.finRange masks.length).any (fun i => c i && (masks.get i == m)) := by
  -- Evaluate pointwise on mask m via listXor
  have hEvalMask : ∀ (ps : List (PolyF2 n)) (m : BitVecN n),
      listPolyAdd ps m = listXor (ps.map (fun p => p m)) := by
    intro ps m; induction ps with
    | nil => rfl
    | cons p rest ih => simp only [listPolyAdd, polyAdd, List.map_cons, listXor, ih]
  unfold polyLinComb
  rw [hEvalMask, List.map_map]
  have hLen : (masks.map polyMonomial).length = masks.length := List.length_map ..
  have hReidx : ∀ (a b : Nat) (hab : a = b) (f : Fin a → Bool) (g : Fin b → Bool),
      (∀ i : Fin a, f i = g ⟨i.val, by omega⟩) →
      (List.finRange a).map f = (List.finRange b).map g := by
    intro a b hab; subst hab; intro f g hfg; exact List.map_congr_left (fun i _ => hfg i)
  have hMapEq : ((List.finRange (masks.map polyMonomial).length).map
      ((fun p => p m) ∘ fun i =>
        if c ⟨i.val, by have h := i.isLt; simp only [List.length_map] at h; exact h⟩ = true
        then (masks.map polyMonomial).get i else polyZero)) =
      (List.finRange masks.length).map (fun i => if masks.get i == m then c i else false) := by
    refine hReidx _ _ hLen _ _ (fun i => ?_)
    simp only [Function.comp_apply]
    have hGet : (masks.map polyMonomial).get i = polyMonomial (masks.get ⟨i.val, by omega⟩) := by
      simp [List.get_eq_getElem]
    rw [hGet]
    cases hc : c ⟨i.val, by omega⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, polyZero]
      cases (masks.get ⟨i.val, by omega⟩ == m) <;> rfl
    | true =>
      simp only [↓reduceIte, polyMonomial]
      have hSymm : (m == masks.get ⟨i.val, by omega⟩) = (masks.get ⟨i.val, by omega⟩ == m) := by
        cases h1 : (m == masks.get ⟨i.val, by omega⟩) with
        | true => rw [eq_of_beq h1]; simp
        | false =>
          cases h2 : (masks.get ⟨i.val, by omega⟩ == m) with
          | false => rfl
          | true => rw [eq_of_beq h2, beq_self_eq_true] at h1; cases h1
      rw [hSymm]
      cases (masks.get ⟨i.val, by omega⟩ == m) <;> rfl
  rw [hMapEq]
  by_cases hMem : m ∈ masks
  · have hEx : ∃ j : Fin masks.length, masks.get j = m := by
      have hAux : ∀ (xs : List (BitVecN n)), m ∈ xs → ∃ j : Fin xs.length, xs.get j = m := by
        intro xs hm; induction xs with
        | nil => nomatch hm
        | cons a rest ih =>
          cases hm with
          | head => exact ⟨⟨0, by simp⟩, rfl⟩
          | tail _ ht =>
            rcases ih ht with ⟨j, hj⟩
            exact ⟨⟨j.val + 1, by simp⟩, hj⟩
      exact hAux masks hMem
    rcases hEx with ⟨j, hj⟩
    have hInjIdx : ∀ i : Fin masks.length, (masks.get i == m) = (i == j) := by
      intro i
      cases h1 : (i == j) with
      | true => rw [eq_of_beq h1, hj]; simp
      | false =>
        cases h2 : (masks.get i == m) with
        | false => rfl
        | true =>
          have hEqM : masks.get i = masks.get j := (eq_of_beq h2).trans hj.symm
          have hGetInj : ∀ (xs : List (BitVecN n)), xs.Nodup →
              ∀ p q : Fin xs.length, xs.get p = xs.get q → p = q := by
            intro xs hxs; induction xs with
            | nil => intro p; exact Fin.elim0 p
            | cons a rest ih =>
              rw [List.nodup_cons] at hxs
              intro p q hpq
              cases p with | mk pv hpv =>
              cases q with | mk qv hqv =>
              cases pv with
              | zero =>
                cases qv with
                | zero => rfl
                | succ qv' =>
                  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hpq
                  exact absurd (hpq ▸ List.getElem_mem (by simp at hqv; omega)) hxs.1
              | succ pv' =>
                cases qv with
                | zero =>
                  simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hpq
                  exact absurd (hpq.symm ▸ List.getElem_mem (by simp at hpv; omega)) hxs.1
                | succ qv' =>
                  have hSub := ih hxs.2 ⟨pv', by simp at hpv; omega⟩ ⟨qv', by simp at hqv; omega⟩ hpq
                  have hV := congrArg Fin.val hSub; exact Fin.ext (by simp at hV ⊢; omega)
          have hij := hGetInj masks hNd i j hEqM
          rw [hij, beq_self_eq_true] at h1; cases h1
    have hMap2 : (List.finRange masks.length).map (fun i => if masks.get i == m then c i else false) =
                 (List.finRange masks.length).map (fun i => if i == j then c i else false) :=
      List.map_congr_left (fun i _ => by rw [hInjIdx i])
    rw [hMap2]
    have hCnt1 : countBool (fun i : Fin masks.length => i == j) (List.finRange masks.length) = 1 := by
      have hEq : (fun i : Fin masks.length => i == j) = (fun i => j == i) := by
        funext i; cases h1 : (i == j) with
        | true => rw [eq_of_beq h1]; simp
        | false => cases h2 : (j == i) with | false => rfl | true => rw [eq_of_beq h2] at h1; simp at h1
      rw [hEq]; exact countBool_finRange_eq_one masks.length j
    rw [listXor_ite_unique (List.finRange masks.length) j c hCnt1]
    symm
    cases hcj : c j with
    | true =>
      rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, by rw [hcj, hj]; simp⟩
    | false =>
      cases hAny : (List.finRange masks.length).any (fun i => c i && (masks.get i == m)) with
      | false => rfl
      | true =>
        rw [List.any_eq_true] at hAny
        rcases hAny with ⟨i, _, hi⟩
        simp only [Bool.and_eq_true, hInjIdx i, beq_iff_eq] at hi
        rw [hi.2] at hi; rw [hcj] at hi; cases hi.1
  · have hAllF : ∀ i : Fin masks.length, (masks.get i == m) = false := by
      intro i
      cases hb : (masks.get i == m) with
      | false => rfl
      | true => exact absurd (eq_of_beq hb ▸ List.get_mem masks i) hMem
    have hMap0 : (List.finRange masks.length).map (fun i => if masks.get i == m then c i else false) =
                 (List.finRange masks.length).map (fun _ => false) :=
      List.map_congr_left (fun i _ => by rw [hAllF i]; rfl)
    rw [hMap0, listXor_const_false]
    symm
    cases hAny : (List.finRange masks.length).any (fun i => c i && (masks.get i == m)) with
    | false => rfl
    | true =>
      rw [List.any_eq_true] at hAny
      rcases hAny with ⟨i, _, hi⟩
      rw [hAllF i, Bool.and_false] at hi; cases hi

/-- Minimal-weight nonzero mask extraction for any nonzero Boolean polynomial `p`. -/
theorem exists_min_weight_mask {n : Nat} (p : PolyF2 n) (m1 : BitVecN n) (hm1 : p m1 = true) :
    ∃ m0 : BitVecN n, p m0 = true ∧ ∀ m : BitVecN n, p m = true → maskWeight m0 ≤ maskWeight m := by
  have hRec : ∀ (k : Nat), (∃ m : BitVecN n, p m = true ∧ maskWeight m ≤ k) →
      ∃ m0 : BitVecN n, p m0 = true ∧ ∀ m : BitVecN n, p m = true → maskWeight m0 ≤ maskWeight m := by
    intro k; induction k with
    | zero =>
      intro ⟨m, hm, h0⟩
      exact ⟨m, hm, fun _ _ => by omega⟩
    | succ k ih =>
      intro ⟨m, hm, hle⟩
      by_cases hLower : ∃ m' : BitVecN n, p m' = true ∧ maskWeight m' ≤ k
      · exact ih hLower
      · refine ⟨m, hm, fun m' hm' => ?_⟩
        by_cases hlt : maskWeight m' ≤ k
        · exact absurd ⟨m', hm', hlt⟩ hLower
        · omega
  exact hRec (maskWeight m1) ⟨m1, hm1, Nat.le_refl _⟩

theorem maskWeight_lt_of_proper_submask :
    ∀ {n : Nat} (a b : BitVecN n), maskSubBool a b = true → a ≠ b → maskWeight a < maskWeight b
  | 0, a, b, _, hne => by
    exfalso; apply hne; funext i; exact Fin.elim0 i
  | n + 1, a, b, hsub, hne => by
    have hSubAll := (maskSubBool_eq_true_iff a b).mp hsub
    have hSubTl : maskSubBool (fun j : Fin n => a j.succ) (fun j : Fin n => b j.succ) = true :=
      (maskSubBool_eq_true_iff _ _).mpr (fun j hj => hSubAll j.succ hj)
    have hLeTl : maskWeight (fun j : Fin n => a j.succ) ≤ maskWeight (fun j : Fin n => b j.succ) := by
      by_cases hEqTl : (fun j : Fin n => a j.succ) = (fun j : Fin n => b j.succ)
      · rw [hEqTl]; exact Nat.le_refl _
      · exact Nat.le_of_lt (maskWeight_lt_of_proper_submask _ _ hSubTl hEqTl)
    simp only [maskWeight]
    cases ha0 : a 0 with
    | true =>
      have hb0 : b 0 = true := hSubAll 0 ha0
      rw [hb0]
      have hNeTl : (fun j : Fin n => a j.succ) ≠ (fun j : Fin n => b j.succ) := by
        intro hEq; apply hne; funext i
        refine Fin.cases (by rw [ha0, hb0]) (fun j => congrFun hEq j) i
      have hLtTl := maskWeight_lt_of_proper_submask _ _ hSubTl hNeTl
      omega
    | false =>
      cases hb0 : b 0 with
      | true => simp; omega
      | false =>
        have hNeTl : (fun j : Fin n => a j.succ) ≠ (fun j : Fin n => b j.succ) := by
          intro hEq; apply hne; funext i
          refine Fin.cases (by rw [ha0, hb0]) (fun j => congrFun hEq j) i
        have hLtTl := maskWeight_lt_of_proper_submask _ _ hSubTl hNeTl
        simp; omega

/-- **EXPLICIT CHORD-BASIS LINEAR INDEPENDENCE MOD `PC_D`
    (`mod3_tseitin_chord_linIndepMod`):**
    On ANY connected small-set edge-expander `G` with spanning tree `T`, the explicit chord basis
    `U := (chordMasks chords D_M).map polyMonomial` of exact size
      **`U.length = weightedBinomSum chords.length D_M = ∑_{j=0}^{D_M} \binom{m_c}{j} 2^j`**
    is UNCONDITIONALLY `𝔽_2`-linearly independent modulo `PCDeriv (cnfPolys (mod3TseitinCNF G)) D`!! -/
theorem mod3_tseitin_chord_linIndepMod {nV mE K D D_M : Nat} (G : Mod3DirGraph nV mE)
    (T : Fin mE → Bool) (hTConn : SubgraphConnected G T)
    (hK1 : 1 ≤ K) (h2K : 2 * K < nV)
    (hExp : BoundaryExpander G K (2 * (D + 1)))
    (hMaxDeg : ∀ v : Fin nV, vertexDeg3 G v ≤ D)
    (hDMD : D_M ≤ D) :
    let chords := (List.finRange mE).filter (fun e => !(T e))
    let U := (chordMasks chords D_M).map polyMonomial
    U.length = weightedBinomSum chords.length D_M ∧
    (∀ u ∈ U, polyDegLe u D_M) ∧
    PolyLinIndepMod (cnfPolys (mod3TseitinCNF G)) D U := by
  let chords := (List.finRange mE).filter (fun e => !(T e))
  let masks := chordMasks chords D_M
  let U := masks.map polyMonomial
  have hChordsNd : chords.Nodup := list_nodup_filter (fun e => !(T e)) (List.nodup_finRange mE)
  have hMasksNd : masks.Nodup := chordMasks_nodup chords hChordsNd D_M
  have hConn : GraphConnected G := graphConnected_of_subgraphConnected G T hTConn
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_map, chordMasks_length]
  · intro u hu
    simp only [List.mem_map] at hu
    rcases hu with ⟨m, hm, rfl⟩
    exact polyDegLe_monomial m (chordMasks_props chords hChordsNd D_M m hm).1
  · intro c hcNe hDer
    let p := polyLinComb U c
    let c' : BitVecN masks.length := fun i => c ⟨i.val, by rw [List.length_map]; exact i.isLt⟩
    have hpEq : p = polyLinComb (masks.map polyMonomial)
        (fun i => c' ⟨i.val, by have h := i.isLt; simp only [List.length_map] at h; exact h⟩) := rfl
    have hExC : ∃ j : Fin masks.length, c' j = true := by
      apply Classical.byContradiction; intro hNo
      apply hcNe; funext i
      let j : Fin masks.length := ⟨i.val, by have h := i.isLt; simp only [List.length_map] at h; exact h⟩
      cases hci : c i with
      | false => rfl
      | true => exact absurd ⟨j, hci⟩ hNo
    rcases hExC with ⟨j0, hj0⟩
    have hpm1 : p (masks.get j0) = true := by
      rw [hpEq, polyLinComb_monomials_coeff masks hMasksNd c' (masks.get j0), List.any_eq_true]
      exact ⟨j0, List.mem_finRange j0, by simp [hj0]⟩
    -- All nonzero masks of p belong to `masks`
    have hSuppInMasks : ∀ m : BitVecN (2 * mE), p m = true → m ∈ masks := by
      intro m hpm
      rw [hpEq, polyLinComb_monomials_coeff masks hMasksNd c' m, List.any_eq_true] at hpm
      rcases hpm with ⟨i, _, hi⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      rw [← hi.2]; exact List.get_mem masks i
    -- Minimal-weight mask m0 in support of p
    rcases exists_min_weight_mask p (masks.get j0) hpm1 with ⟨m0, hm0, hMin⟩
    have hm0In : m0 ∈ masks := hSuppInMasks m0 hm0
    have hExcl0 := (chordMasks_props chords hChordsNd D_M m0 hm0In).2.2
    -- Construct z0 with decode1Hot z0 = m0
    let z0 : Exp3 mE := fun e => if m0 (edgeVarA e) then 1 else if m0 (edgeVarB e) then 2 else 0
    have hDec0 : decode1Hot z0 = m0 := by
      funext i
      let e : Fin mE := ⟨i.val / 2, by omega⟩
      by_cases hEven : i.val % 2 = 0
      · have hiEq : i = edgeVarA e := Fin.ext (by simp [edgeVarA, e]; omega)
        rw [hiEq, decode1Hot_edgeVarA]; dsimp only [z0]
        cases hA : m0 (edgeVarA e) with
        | true => rfl
        | false => cases m0 (edgeVarB e) <;> rfl
      · have hiEq : i = edgeVarB e := Fin.ext (by simp [edgeVarB, e]; omega)
        rw [hiEq, decode1Hot_edgeVarB]; dsimp only [z0]
        cases hA : m0 (edgeVarA e) with
        | true =>
          cases hB : m0 (edgeVarB e) with
          | true => exact absurd ⟨hA, hB⟩ (hExcl0 e)
          | false => rfl
        | false => cases m0 (edgeVarB e) <;> rfl
    -- Evaluate polyEval p m0 = true (by minimality of m0!)
    have hEvalTrue : polyEval p (decode1Hot z0) = true := by
      rw [hDec0]; unfold polyEval
      have hSingle : (allBitVecs (2 * mE)).map (fun m => p m && maskSubBool m m0) =
                     (allBitVecs (2 * mE)).map (fun m => (m == m0) && true) := by
        refine List.map_congr_left (fun m _ => ?_)
        by_cases hmm : m = m0
        · subst hmm; simp [hm0, maskSubBool_self]
        · have hNeB : (m == m0) = false := by
            cases hb : (m == m0) with | false => rfl | true => exact absurd (eq_of_beq hb) hmm
          simp only [hNeB, Bool.false_and]
          cases hpm : p m with
          | false => rfl
          | true =>
            cases hSub : maskSubBool m m0 with
            | false => rfl
            | true =>
              have hLt := maskWeight_lt_of_proper_submask m m0 hSub hmm
              have hGe := hMin m hpm
              omega
      rw [hSingle, listXor_allBitVecs_eq_single]
    -- Therefore embedF2ToF4 p is nonzero at some chord exponent α*!
    have hExAlpha : ∃ αStar : Exp3 mE, embedF2ToF4 p αStar ≠ .zero := by
      apply Classical.byContradiction; intro hAll0
      have hZero : embedF2ToF4 p = polyF4Zero := by
        funext α; apply Classical.byContradiction; intro hNe; exact hAll0 ⟨α, hNe⟩
      have hE := evalF4_embedF2ToF4 p z0
      rw [hZero, evalF4_zero, hEvalTrue] at hE
      cases hE
    rcases hExAlpha with ⟨αStar, hAlphaNe⟩
    -- Support & weight properties of embedF2ToF4 p
    have hDegP : polyDegLe p D_M :=
      polyDegLe_polyLinComb U c (fun u hu => by
        simp only [U, List.mem_map] at hu; rcases hu with ⟨m, hm, rfl⟩
        exact polyDegLe_monomial m (chordMasks_props chords hChordsNd D_M m hm).1)
    have hWtP : polyF4WeightLe (embedF2ToF4 p) D_M := embedF2ToF4_weightLe hDegP
    have hAlphaWt : exp3Weight αStar ≤ D := Nat.le_trans (hWtP αStar hAlphaNe) hDMD
    have hSuppTree : ∀ mask : BitVecN (2 * mE), p mask = true →
        ∀ e : Fin mE, T e = true → mask (edgeVarA e) = false ∧ mask (edgeVarB e) = false := by
      intro mask hpm e hTe
      have hNotChord : e ∉ chords := by
        intro hMem; simp only [chords, List.mem_filter, hTe, Bool.not_true] at hMem; cases hMem.2
      exact (chordMasks_props chords hChordsNd D_M mask (hSuppInMasks mask hpm)).2.1 e hNotChord
    have hAlphaChord : ∀ e : Fin mE, T e = true → αStar e = 0 := by
      intro e hTe
      apply Classical.byContradiction; intro hNe
      exact hAlphaNe (embedF2ToF4_chord_support T hSuppTree αStar e hTe hNe)
    -- Compute mod3PseudoL G K D αStar (embedF2ToF4 p) = embedF2ToF4 p αStar ≠ 0!
    have hLVal : mod3PseudoL G K D αStar (embedF2ToF4 p) = embedF2ToF4 p αStar := by
      unfold mod3PseudoL
      have hMatch : listSumF4 (fun β => if decide (exp3Weight β ≤ D + 1)
            then F4.mul (embedF2ToF4 p β) (mod3Phase G K αStar β) else .zero) (allExp3 mE) =
          listSumF4 (fun β => if β == αStar then embedF2ToF4 p αStar else .zero) (allExp3 mE) := by
        refine listSumF4_congr _ _ (allExp3 mE) (fun β _ => ?_)
        by_cases hba : β = αStar
        · subst hba
          have hLe : exp3Weight β ≤ D + 1 := by omega
          have hPh1 : mod3Phase G K β β = .one := by
            have h0 := mod3Phase_eq_of_witness G hConn h2K β β (zeroExp3 nV)
              (by rw [exp3Weight_zero]; omega) (by rw [coboundary_zero, addExp3_zero_right])
            rw [h0, dotF3_zero_left]; rfl
          simp [hLe, hPh1, F4.mul_one_right]
        · have hNeB : (β == αStar) = false := by
            cases hb : (β == αStar) with | false => rfl | true => exact absurd (eq_of_beq hb) hba
          simp only [hNeB, Bool.false_eq_true, ↓reduceIte]
          cases hDec : decide (exp3Weight β ≤ D + 1) with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            by_cases hP0 : embedF2ToF4 p β = .zero
            · rw [hP0, F4.mul_zero_left]
            · -- β is also chord-supported, so β ≠ αStar implies mod3Phase G K αStar β = 0!
              have hBetaChord : ∀ e : Fin mE, T e = true → β e = 0 := by
                intro e hTe
                apply Classical.byContradiction; intro hNe
                exact hP0 (embedF2ToF4_chord_support T hSuppTree β e hTe hNe)
              have hPh0 : mod3Phase G K αStar β = .zero := by
                refine mod3Phase_eq_zero_of_no_witness G αStar β (fun u hu hEq => ?_)
                have hConst : ∀ x y : Fin nV, u x = u y := by
                  refine hTConn u (fun e hTe => ?_)
                  have he := congrFun hEq e
                  rw [addExp3, hAlphaChord e hTe, hBetaChord e hTe, addF3_zero_left] at he
                  unfold coboundary at he
                  have hpt : ∀ a b : Fin 3, subF3 a b = 0 → a = b := by decide
                  exact hpt (u (G.src e)) (u (G.dst e)) he
                have hu0 : u = zeroExp3 nV := by
                  funext x
                  by_cases hx : u x = 0
                  · exact hx
                  · exfalso
                    have hAllNe : ∀ y : Fin nV, (!(u y == 0)) = true := by
                      intro y; have hy : u y ≠ 0 := by rw [← hConst x y]; exact hx
                      cases hb : (u y == 0) with | false => rfl | true => exact absurd (eq_of_beq hb) hy
                    have hWtN : exp3Weight u = nV := by
                      rw [exp3Weight_eq_countBool]
                      have hCnt : countBool (fun y => !(u y == 0)) (List.finRange nV) =
                                  countBool (fun _ => true) (List.finRange nV) :=
                        countBool_eq_of_iff _ _ (List.finRange nV) (fun y _ => hAllNe y)
                      rw [hCnt, countBool_eq_listSum]
                      have h1s : listSum (fun _ : Fin nV => if true then 1 else 0) (List.finRange nV) =
                                 listSum (fun _ : Fin nV => 1) (List.finRange nV) := rfl
                      rw [h1s, listSum_const, List.length_finRange, Nat.mul_one]
                    omega
                rw [hu0, coboundary_zero, addExp3_zero_right] at hEq
                exact hba hEq.symm
              rw [hPh0, F4.mul_zero_right]
      rw [hMatch, listSumF4_ite_unique (allExp3 mE) (allExp3_nodup mE) αStar (mem_allExp3 αStar)]
    have hZero := mod3_tseitin_pc_deriv_vanishes G hConn hK1 h2K hExp hMaxDeg hDer αStar hAlphaWt
    rw [hLVal] at hZero
    exact hAlphaNe hZero

/-- **PURE-`Nat` CHORD-BASIS BINOMIAL DOMINANCE (`natBinom_mul_pow2_ge_natBinom_sub`):**
    For ALL `m_c, D_M, j : Nat` with `j ≤ D_M ≤ m_c`:
      **`natBinom (2 * m_c - D_M) j ≤ natBinom m_c j * 2 ^ j`**!!
    Proved in 10 lines of pure `Nat` arithmetic via `natBinom_absorption`. -/
theorem natBinom_mul_pow2_ge_natBinom_sub (m_c D_M : Nat) (hDM : D_M ≤ m_c) :
    ∀ j : Nat, j ≤ D_M → natBinom (2 * m_c - D_M) j ≤ natBinom m_c j * 2 ^ j
  | 0, _ => by simp [natBinom]
  | j + 1, hj => by
    have ih := natBinom_mul_pow2_ge_natBinom_sub m_c D_M hDM j (by omega)
    have hAbsL := natBinom_absorption (2 * m_c - D_M) j
    have hAbsR := natBinom_absorption m_c j
    have hFactor : 2 * m_c - D_M - j ≤ 2 * (m_c - j) := by omega
    have hStep : (j + 1) * natBinom (2 * m_c - D_M) (j + 1) ≤
                 (j + 1) * (natBinom m_c (j + 1) * 2 ^ (j + 1)) := by
      rw [hAbsL]
      have h1 : (2 * m_c - D_M - j) * natBinom (2 * m_c - D_M) j ≤
                (2 * (m_c - j)) * (natBinom m_c j * 2 ^ j) :=
        Nat.mul_le_mul hFactor ih
      have h2 : (2 * (m_c - j)) * (natBinom m_c j * 2 ^ j) =
                ((m_c - j) * natBinom m_c j) * (2 ^ j * 2) := by ac_rfl
      rw [h2, ← hAbsR, ← Nat.pow_succ] at h1
      have h3 : (j + 1) * natBinom m_c (j + 1) * 2 ^ (j + 1) =
                (j + 1) * (natBinom m_c (j + 1) * 2 ^ (j + 1)) := by ac_rfl
      rwa [h3] at h1
    exact Nat.le_of_mul_le_mul_left hStep (by omega)

theorem binomSum_le_weightedBinomSum (m_c D_M : Nat) (hDM : D_M ≤ m_c) :
    binomSum (2 * m_c - D_M) D_M ≤ weightedBinomSum m_c D_M := by
  unfold binomSum weightedBinomSum
  refine listSum_le_of_pointwise _ _ (List.range (D_M + 1)) (fun j hj => ?_)
  have hjLt : j < D_M + 1 := List.mem_range.mp hj
  exact natBinom_mul_pow2_ge_natBinom_sub m_c D_M hDM j (by omega)

theorem binomSum_pos (m D : Nat) : 0 < binomSum m D := by
  unfold binomSum
  have hAux : ∀ k : Nat, 0 < listSum (fun j => natBinom m j) (List.range (k + 1)) := by
    intro k; induction k with
    | zero =>
      have hR1 : List.range 1 = [0] := rfl
      rw [hR1]; simp [listSum, natBinom]
    | succ k ih =>
      rw [List.range_succ, listSum_append]; omega
  exact hAux D

/-- **End-to-end `Mod_3`-Tseitin size lower bound for `Π_3^⊕(t) ∪ Σ_3^⊕(t)`
    (`mod3_tseitin_bipolar_depth3_exponential_zero_gap`):**
    Combines the Grigoriev--BGIP `𝔽_4` pseudo-ideal and chord basis with common-multiplier collapse.
    For EVERY directed graph `G : Mod3DirGraph nV mE` with spanning tree `T` (`m_c` chords),
    small-set edge expansion `BoundaryExpander G K (2 * (D + 1))` (`1 ≤ K`, `2 * K < nV`),
    max degree `d` (`1 ≤ d`, `d ≤ D`), and parameters `D_M, t, δ, D` satisfying:
      `D_M + 3 * (t * δ) ≤ D`, `D_M + t * δ + 2 * d ≤ D`,
      `D_M ≤ m_c`, `2 * mE - (δ + 1) ≤ 2 * m_c - D_M`, and `D_M + gap ≤ 2 * m_c - D_M`
      (where `gap := (2 * m_c - D_M) - (2 * mE - (δ + 1))`):
    EVERY completely unrestricted `SemanticDagProof (cnfPolys (mod3TseitinCNF G))`
    whose lines are arbitrary mixes of `Π_3^⊕(t)` (`CNF ∘ XOR`) and `Σ_3^⊕(t)` (`DNF ∘ XOR`)
    with top fan-in `≤ t` and ARBITRARY bottom fan-in satisfies the EXPLICIT EXPONENTIAL
    LOWER BOUND (with ZERO `PolyLinIndepMod` or `|U|` assumptions left open!!):
      **`(2 * m_c)^gap ≤ pf.size * t * (2 * m_c - D_M)^gap`**! -/
theorem mod3_tseitin_bipolar_depth3_exponential_zero_gap {nV mE K d D_M t δ D : Nat}
    (G : Mod3DirGraph nV mE)
    (T : Fin mE → Bool) (hTConn : SubgraphConnected G T)
    (hK1 : 1 ≤ K) (h2K : 2 * K < nV)
    (hExp : BoundaryExpander G K (2 * (D + 1)))
    (hd1 : 1 ≤ d) (hMaxDeg : ∀ v : Fin nV, vertexDeg3 G v ≤ d) (hdD : d ≤ D)
    (hD3 : D_M + 3 * (t * δ) ≤ D)
    (hDw : D_M + t * δ + 2 * d ≤ D)
    (hDMmc : D_M ≤ ((List.finRange mE).filter (fun e => !(T e))).length)
    (hGapFit : D_M + (((2 * ((List.finRange mE).filter (fun e => !(T e))).length - D_M) -
                      (2 * mE - (δ + 1)))) ≤
               2 * ((List.finRange mE).filter (fun e => !(T e))).length - D_M)
    (hGapPos : 2 * mE - (δ + 1) ≤ 2 * ((List.finRange mE).filter (fun e => !(T e))).length - D_M)
    (pf : SemanticDagProof (cnfPolys (mod3TseitinCNF G)))
    (rep : Fin pf.lines.length → BipolarDepth3Line (2 * mE))
    (hRepEval : ∀ k, pf.lines.get k = (rep k).eval)
    (hRepFanIn : ∀ k, (rep k).topFanIn ≤ t) :
    let m_c := ((List.finRange mE).filter (fun e => !(T e))).length
    let gap := (2 * m_c - D_M) - (2 * mE - (δ + 1))
    (2 * m_c) ^ gap ≤ pf.size * t * (2 * m_c - D_M) ^ gap := by
  let chords := (List.finRange mE).filter (fun e => !(T e))
  let m_c := chords.length
  let gap := (2 * m_c - D_M) - (2 * mE - (δ + 1))
  let U := (chordMasks chords D_M).map polyMonomial
  have hChord := mod3_tseitin_chord_linIndepMod G T hTConn hK1 h2K hExp
    (fun v => Nat.le_trans (hMaxDeg v) hdD) (by omega : D_M ≤ D)
  have hULen : U.length = weightedBinomSum m_c D_M := hChord.1
  have hUDeg : ∀ u ∈ U, polyDegLe u D_M := hChord.2.1
  have hUIndep : PolyLinIndepMod (cnfPolys (mod3TseitinCNF G)) D U := hChord.2.2
  have hWidth : ∀ C ∈ mod3TseitinCNF G, C.length ≤ 2 * d :=
    mod3TseitinCNF_width_le G hMaxDeg hd1
  have hBip := bipolar_depth3_bounded_topfanin_rank_bound hWidth hD3 hDw U hUDeg hUIndep pf rep hRepEval hRepFanIn
  have hDom : binomSum (2 * m_c - D_M) D_M ≤ U.length := by
    rw [hULen]; exact binomSum_le_weightedBinomSum m_c D_M hDMmc
  have hExpRatio := binomSum_exp_ratio_sub_k gap (2 * m_c - D_M) D_M hGapFit
  have hBaseEq : (2 * m_c - D_M) + D_M = 2 * m_c := by dsimp only [m_c, chords]; omega
  have hSubEq : (2 * m_c - D_M) - gap = 2 * mE - (δ + 1) := by dsimp only [gap, m_c, chords]; omega
  rw [hBaseEq, hSubEq] at hExpRatio
  have hChain : (2 * m_c) ^ gap * binomSum (2 * mE - (δ + 1)) D_M ≤
                (pf.size * t * (2 * m_c - D_M) ^ gap) * binomSum (2 * mE - (δ + 1)) D_M := by
    calc (2 * m_c) ^ gap * binomSum (2 * mE - (δ + 1)) D_M
        ≤ (2 * m_c - D_M) ^ gap * binomSum (2 * m_c - D_M) D_M := hExpRatio
      _ ≤ (2 * m_c - D_M) ^ gap * U.length := Nat.mul_le_mul_left _ hDom
      _ ≤ (2 * m_c - D_M) ^ gap * (pf.size * (t * binomSum (2 * mE - (δ + 1)) D_M)) :=
          Nat.mul_le_mul_left _ hBip
      _ = (pf.size * t * (2 * m_c - D_M) ^ gap) * binomSum (2 * mE - (δ + 1)) D_M := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hChain (binomSum_pos (2 * mE - (δ + 1)) D_M)

theorem listIntSum_finRange_split (nL nR : Nat) (f : Fin (nL + nR) → Int) :
    listIntSum f (List.finRange (nL + nR)) =
    listIntSum (fun i : Fin nL => f ⟨i.val, by omega⟩) (List.finRange nL) +
    listIntSum (fun j : Fin nR => f ⟨nL + j.val, by omega⟩) (List.finRange nR) := by
  induction nR with
  | zero =>
    simp only [Nat.add_zero, List.finRange_zero, listIntSum, Int.add_zero]; rfl
  | succ nR ih =>
    have hEq : nL + (nR + 1) = (nL + nR) + 1 := by omega
    have hLast : ∀ (k : Nat) (g : Fin (k + 1) → Int),
        listIntSum g (List.finRange (k + 1)) =
        listIntSum (fun i : Fin k => g ⟨i.val, by omega⟩) (List.finRange k) + g ⟨k, by omega⟩ := by
      intro k; induction k with
      | zero => intro g; simp [List.finRange_succ, listIntSum]
      | succ k ihk =>
        intro g
        rw [List.finRange_succ]
        simp only [listIntSum, listIntSum_map]
        rw [ihk (fun i : Fin (k + 1) => g i.succ), List.finRange_succ]
        simp only [listIntSum, listIntSum_map]
        have hEq1 : listIntSum (fun i : Fin k => g (⟨i.val, by omega⟩ : Fin (k + 1)).succ) (List.finRange k) =
                    listIntSum (fun a : Fin k => g ⟨a.succ.val, by omega⟩) (List.finRange k) :=
          listIntSum_congr _ _ (List.finRange k) (fun a _ => rfl)
        have hEq2 : g (⟨k, by omega⟩ : Fin (k + 1)).succ = g ⟨k + 1, by omega⟩ := rfl
        rw [hEq1, hEq2]; change g ⟨0, by omega⟩ + _ = g ⟨0, by omega⟩ + _ + g ⟨k + 1, by omega⟩
        omega
    have hL1 := hLast (nL + nR) (fun i => f ⟨i.val, by omega⟩)
    have hL2 := hLast nR (fun j => f ⟨nL + j.val, by omega⟩)
    have hCast : listIntSum f (List.finRange (nL + (nR + 1))) =
                 listIntSum (fun i : Fin ((nL + nR) + 1) => f ⟨i.val, by omega⟩) (List.finRange ((nL + nR) + 1)) := by
      have hAux : ∀ (a b : Nat) (hab : a = b) (g : Fin a → Int),
          listIntSum g (List.finRange a) = listIntSum (fun i : Fin b => g ⟨i.val, by omega⟩) (List.finRange b) := by
        intro a b hab; subst hab; intro g; rfl
      exact hAux (nL + (nR + 1)) ((nL + nR) + 1) hEq f
    rw [hCast, hL1, hL2, ih (fun i => f ⟨i.val, by omega⟩)]
    have hE1 : listIntSum (fun i : Fin nL => f ⟨(⟨i.val, by omega⟩ : Fin (nL + nR)).val, by omega⟩) (List.finRange nL) =
               listIntSum (fun i : Fin nL => f ⟨i.val, by omega⟩) (List.finRange nL) := rfl
    have hE2 : listIntSum (fun j : Fin nR => f ⟨(⟨nL + j.val, by omega⟩ : Fin (nL + nR)).val, by omega⟩) (List.finRange nR) =
               listIntSum (fun j : Fin nR => f ⟨nL + (⟨j.val, by omega⟩ : Fin (nR + 1)).val, by omega⟩) (List.finRange nR) := rfl
    have hE3 : f ⟨(⟨nL + nR, by omega⟩ : Fin ((nL + nR) + 1)).val, by omega⟩ =
               f ⟨nL + (⟨nR, by omega⟩ : Fin (nR + 1)).val, by omega⟩ := rfl
    rw [hE1, hE2, hE3]; omega

theorem listIntSum_natCast {α : Type} (f : α → Nat) (xs : List α) :
    listIntSum (fun a => (f a : Int)) xs = (listSum f xs : Int) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [listIntSum, listSum, ih]; omega

theorem listIntSum_neg {α : Type} (f : α → Int) (xs : List α) :
    listIntSum (fun a => -(f a)) xs = -(listIntSum f xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [listIntSum, ih]; omega

def pairToFin {a b : Nat} (p : Fin a × Fin b) : Fin (a * b) :=
  ⟨p.1.val * b + p.2.val, by
    have h1 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b p.1.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

def finToPair {a b : Nat} (hb : 0 < b) (i : Fin (a * b)) : Fin a × Fin b :=
  (⟨i.val / b, by
    by_cases hlt : i.val / b < a
    · exact hlt
    · exfalso
      have hge : a ≤ i.val / b := by omega
      have hmul : a * b ≤ (i.val / b) * b := Nat.mul_le_mul_right b hge
      have hdiv := Nat.div_add_mod i.val b
      rw [Nat.mul_comm] at hdiv; omega⟩,
   ⟨i.val % b, Nat.mod_lt i.val hb⟩)

theorem finToPair_pairToFin {a b : Nat} (hb : 0 < b) (p : Fin a × Fin b) :
    finToPair hb (pairToFin p) = p := by
  rcases p with ⟨u, i⟩
  apply Prod.ext
  · apply Fin.ext; dsimp only [finToPair, pairToFin]
    have h1 : (u.val * b + i.val) / b = u.val := by
      have hDiv : (i.val + b * u.val) / b = i.val / b + u.val := Nat.add_mul_div_left i.val u.val hb
      have hSmall : i.val / b = 0 := Nat.div_eq_of_lt i.isLt
      have hComm : u.val * b + i.val = i.val + b * u.val := by rw [Nat.mul_comm]; omega
      rw [hComm, hDiv, hSmall, Nat.zero_add]
    exact h1
  · apply Fin.ext; dsimp only [finToPair, pairToFin]
    have hMod : (i.val + b * u.val) % b = i.val % b := Nat.add_mul_mod_self_left i.val b u.val
    have hComm : u.val * b + i.val = i.val + b * u.val := by rw [Nat.mul_comm]; omega
    rw [hComm, hMod, Nat.mod_eq_of_lt i.isLt]

theorem pairToFin_finToPair {a b : Nat} (hb : 0 < b) (x : Fin (a * b)) :
    pairToFin (finToPair hb x) = x := by
  apply Fin.ext; dsimp only [pairToFin, finToPair]
  have h := Nat.div_add_mod x.val b
  rw [Nat.mul_comm] at h; exact h

theorem listIntSum_add {α : Type} (f g : α → Int) (xs : List α) :
    listIntSum (fun x => f x + g x) xs = listIntSum f xs + listIntSum g xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [listIntSum, ih]; omega

theorem listIntSum_sub {α : Type} (f g : α → Int) (xs : List α) :
    listIntSum (fun x => f x - g x) xs = listIntSum f xs - listIntSum g xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [listIntSum, ih]; omega

theorem listIntSum_mul_left {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    listIntSum (fun x => c * f x) xs = c * listIntSum f xs := by
  induction xs with
  | nil => simp [listIntSum]
  | cons _ _ ih => simp only [listIntSum, ih, Int.mul_add]

theorem listIntSum_mul_right {α : Type} (f : α → Int) (c : Int) (xs : List α) :
    listIntSum (fun x => f x * c) xs = listIntSum f xs * c := by
  induction xs with
  | nil => simp [listIntSum]
  | cons _ _ ih => simp only [listIntSum, ih, Int.add_mul]

theorem listIntSum_swap {α β : Type} (f : α → β → Int) (xs : List α) (ys : List β) :
    listIntSum (fun x => listIntSum (fun y => f x y) ys) xs =
    listIntSum (fun y => listIntSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ih => simp only [listIntSum, Int.zero_add]; exact ih
  | cons _ _ ih => simp only [listIntSum, ih]; rw [← listIntSum_add]

theorem listIntSum_const {α : Type} (c : Int) (xs : List α) :
    listIntSum (fun _ => c) xs = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [listIntSum]
  | cons _ _ ih => simp only [listIntSum, List.length_cons, ih]; rw [Int.natCast_add, Int.add_mul]; omega

theorem listIntSum_zero_of_all {α : Type} (f : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f x = 0) : listIntSum f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [listIntSum, h a (List.Mem.head _), Int.zero_add]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

theorem listIntSum_nonneg {α : Type} (f : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ listIntSum f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a rest ih =>
    simp only [listIntSum]
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem listIntSum_le_of_pointwise {α : Type} (f g : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : listIntSum f xs ≤ listIntSum g xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a rest ih =>
    simp only [listIntSum]
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem listIntSum_ite_unique {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (hNd : xs.Nodup) (a : α) (ha : a ∈ xs) (v : Int) :
    listIntSum (fun x => if x == a then v else 0) xs = v := by
  induction xs with
  | nil => nomatch ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hNd; simp only [listIntSum]
    by_cases hxa : x = a
    · subst hxa; simp only [beq_self_eq_true, ↓reduceIte]
      have hR0 : listIntSum (fun y => if y == x then v else 0) rest = 0 := by
        refine listIntSum_zero_of_all _ rest (fun y hy => ?_)
        have hne : y ≠ x := fun h => hNd.1 (h ▸ hy)
        have hbf : (y == x) = false := by cases hb : (y == x) with | false => rfl | true => exact absurd (eq_of_beq hb) hne
        simp [hbf]
      omega
    · have hbf : (x == a) = false := by cases hb : (x == a) with | false => rfl | true => exact absurd (eq_of_beq hb) hxa
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      cases ha with | head => exact absurd rfl hxa | tail _ ht => exact ih hNd.2 ht

/-- Exact invariance of `listIntSum` over `List.finRange M` under ANY involution `σ` (`σ (σ i) = i`)! -/
theorem listIntSum_finRange_invol {M : Nat} (σ : Fin M → Fin M) (hInv : ∀ i, σ (σ i) = i)
    (f : Fin M → Int) :
    listIntSum (fun i => f (σ i)) (List.finRange M) = listIntSum f (List.finRange M) := by
  have h1 : listIntSum (fun i => f (σ i)) (List.finRange M) =
            listIntSum (fun i => listIntSum (fun j => if j == σ i then f j else 0) (List.finRange M)) (List.finRange M) := by
    refine listIntSum_congr _ _ (List.finRange M) (fun i _ => ?_)
    have hEq : listIntSum (fun j => if j == σ i then f j else 0) (List.finRange M) =
               listIntSum (fun j => if j == σ i then f (σ i) else 0) (List.finRange M) :=
      listIntSum_congr _ _ (List.finRange M) (fun j _ => by
        cases hb : (j == σ i) with | false => rfl | true => rw [eq_of_beq hb])
    rw [hEq, listIntSum_ite_unique (List.finRange M) (List.nodup_finRange M) (σ i) (List.mem_finRange _) (f (σ i))]
  rw [h1, listIntSum_swap]
  refine listIntSum_congr _ _ (List.finRange M) (fun j _ => ?_)
  have h2 : listIntSum (fun i => if j == σ i then f j else 0) (List.finRange M) =
            listIntSum (fun i => if i == σ j then f j else 0) (List.finRange M) := by
    refine listIntSum_congr _ _ (List.finRange M) (fun i _ => ?_)
    have hIff : (j == σ i) = (i == σ j) := by
      cases hL : (j == σ i) with
      | true =>
        have hEq : j = σ i := eq_of_beq hL
        have hEq2 : i = σ j := by rw [hEq, hInv i]
        rw [hEq2]; simp
      | false =>
        cases hR : (i == σ j) with
        | false => rfl
        | true =>
          have hEq : i = σ j := eq_of_beq hR
          have hEq2 : j = σ i := by rw [hEq, hInv j]
          rw [hEq2, beq_self_eq_true] at hL; cases hL
    rw [hIff]
  rw [h2, listIntSum_ite_unique (List.finRange M) (List.nodup_finRange M) (σ j) (List.mem_finRange _) (f j)]

/-- Exact Fubini decomposition of `listIntSum` over `Fin (a * b)` into `Fin a × Fin b`. -/
theorem listIntSum_finRange_mul :
    ∀ (a b : Nat) (f : Fin (a * b) → Int),
      listIntSum f (List.finRange (a * b)) =
      listIntSum (fun u : Fin a => listIntSum (fun i : Fin b => f (pairToFin (u, i))) (List.finRange b))
                 (List.finRange a)
  | 0, b, f => by
    have hCast : ∀ (m : Nat), m = 0 → ∀ g : Fin m → Int, listIntSum g (List.finRange m) = 0 := by
      intro m hm; subst hm; intro _; rfl
    exact hCast (0 * b) (Nat.zero_mul b) f
  | a + 1, b, f => by
    have hMul : (a + 1) * b = b + a * b := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hCast : ∀ (m n : Nat) (hmn : m = n) (g : Fin m → Int),
        listIntSum g (List.finRange m) = listIntSum (fun i : Fin n => g ⟨i.val, by omega⟩) (List.finRange n) := by
      intro m n hmn; subst hmn; intro g; rfl
    rw [hCast ((a + 1) * b) (b + a * b) hMul f, listIntSum_finRange_split b (a * b)]
    rw [List.finRange_succ]; simp only [listIntSum, listIntSum_map]
    congr 1
    · refine listIntSum_congr _ _ (List.finRange b) (fun i _ => ?_)
      congr 1; apply Fin.ext; simp [pairToFin]
    · rw [listIntSum_finRange_mul a b (fun x => f ⟨b + x.val, by omega⟩)]
      refine listIntSum_congr _ _ (List.finRange a) (fun u _ =>
        listIntSum_congr _ _ (List.finRange b) (fun i _ => ?_))
      congr 1; apply Fin.ext; simp only [pairToFin, Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega

def sumInt {N : Nat} (f : Fin N → Int) : Int := listIntSum f (List.finRange N)

def innerInt {N : Nat} (f g : Fin N → Int) : Int := listIntSum (fun i => f i * g i) (List.finRange N)

def normSqInt {N : Nat} (f : Fin N → Int) : Int := innerInt f f

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hNeg : 0 ≤ -x := by omega
    have hEq : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [hEq]; exact Int.mul_nonneg hNeg hNeg

theorem normSqInt_nonneg {N : Nat} (f : Fin N → Int) : 0 ≤ normSqInt f :=
  listIntSum_nonneg _ _ (fun i _ => int_sq_nonneg (f i))

theorem innerInt_comm {N : Nat} (f g : Fin N → Int) : innerInt f g = innerInt g f :=
  listIntSum_congr _ _ _ (fun i _ => Int.mul_comm (f i) (g i))

theorem innerInt_add_left {N : Nat} (f1 f2 g : Fin N → Int) :
    innerInt (fun i => f1 i + f2 i) g = innerInt f1 g + innerInt f2 g := by
  unfold innerInt; rw [← listIntSum_add]
  exact listIntSum_congr _ _ _ (fun i _ => Int.add_mul (f1 i) (f2 i) (g i))

theorem innerInt_mul_left {N : Nat} (c : Int) (f g : Fin N → Int) :
    innerInt (fun i => c * f i) g = c * innerInt f g := by
  unfold innerInt; rw [← listIntSum_mul_left]
  exact listIntSum_congr _ _ _ (fun i _ => Int.mul_assoc c (f i) (g i))

theorem normSqInt_scale {N : Nat} (c : Int) (f : Fin N → Int) :
    normSqInt (fun i => c * f i) = c * c * normSqInt f := by
  unfold normSqInt; rw [innerInt_mul_left, innerInt_comm, innerInt_mul_left, innerInt_comm, Int.mul_assoc]

theorem normSqInt_add_of_ortho {N : Nat} (f g : Fin N → Int) (hO : innerInt f g = 0) :
    normSqInt (fun i => f i + g i) = normSqInt f + normSqInt g := by
  unfold normSqInt
  rw [innerInt_add_left, innerInt_comm f, innerInt_add_left,
      innerInt_comm g (fun i => f i + g i), innerInt_add_left,
      innerInt_comm g f, hO]
  omega

theorem normSqInt_add_le_two {N : Nat} (f g : Fin N → Int) :
    normSqInt (fun i => f i + g i) ≤ 2 * normSqInt f + 2 * normSqInt g := by
  unfold normSqInt innerInt
  rw [← listIntSum_mul_left, ← listIntSum_mul_left, ← listIntSum_add]
  refine listIntSum_le_of_pointwise _ _ (List.finRange N) (fun i _ => ?_)
  dsimp only
  have hDiff : 0 ≤ (f i - g i) * (f i - g i) := int_sq_nonneg (f i - g i)
  have hId : (f i + g i) * (f i + g i) + (f i - g i) * (f i - g i) =
             2 * (f i * f i) + 2 * (g i * g i) := by
    have h1 : (f i + g i) * (f i + g i) = f i * f i + f i * g i + g i * f i + g i * g i := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : (f i - g i) * (f i - g i) = f i * f i - f i * g i - g i * f i + g i * g i := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [h1, h2]; omega
  omega

/-- **EXACT PURE-`Int` CAUCHY–SCHWARZ INEQUALITY (`innerInt_sq_le`):**
    `innerInt f g ^ 2 ≤ normSqInt f * normSqInt g`! -/
theorem innerInt_sq_le {N : Nat} (f g : Fin N → Int) :
    innerInt f g * innerInt f g ≤ normSqInt f * normSqInt g := by
  have hNonneg : 0 ≤ listIntSum (fun i : Fin N =>
      listIntSum (fun j : Fin N => (f i * g j - f j * g i) * (f i * g j - f j * g i)) (List.finRange N))
      (List.finRange N) :=
    listIntSum_nonneg _ _ (fun i _ => listIntSum_nonneg _ _ (fun j _ => int_sq_nonneg _))
  have hExp : listIntSum (fun i : Fin N =>
      listIntSum (fun j : Fin N => (f i * g j - f j * g i) * (f i * g j - f j * g i)) (List.finRange N))
      (List.finRange N) = 2 * (normSqInt f * normSqInt g - innerInt f g * innerInt f g) := by
    have hPt : ∀ i j : Fin N,
        (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        ((f i * f i) * (g j * g j) + (f j * f j) * (g i * g i)) - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j
      have h1 : (f i * g j - f j * g i) * (f i * g j - f j * g i) =
          (f i * g j) * (f i * g j) - (f i * g j) * (f j * g i) -
          (f j * g i) * (f i * g j) + (f j * g i) * (f j * g i) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hA : (f i * g j) * (f i * g j) = (f i * f i) * (g j * g j) := by ac_rfl
      have hB : (f j * g i) * (f j * g i) = (f j * f j) * (g i * g i) := by ac_rfl
      have hC : (f i * g j) * (f j * g i) = (f i * g i) * (f j * g j) := by ac_rfl
      have hD : (f j * g i) * (f i * g j) = (f i * g i) * (f j * g j) := by ac_rfl
      rw [h1, hA, hB, hC, hD]; omega
    have hStep1 : listIntSum (fun i : Fin N =>
        listIntSum (fun j : Fin N => (f i * g j - f j * g i) * (f i * g j - f j * g i)) (List.finRange N)) (List.finRange N) =
      listIntSum (fun i : Fin N =>
        listIntSum (fun j : Fin N => ((f i * f i) * (g j * g j) + (f j * f j) * (g i * g i)) -
                                     2 * ((f i * g i) * (f j * g j))) (List.finRange N)) (List.finRange N) :=
      listIntSum_congr _ _ _ (fun i _ => listIntSum_congr _ _ _ (fun j _ => hPt i j))
    rw [hStep1]
    have hIn : ∀ i : Fin N,
        listIntSum (fun j : Fin N => ((f i * f i) * (g j * g j) + (f j * f j) * (g i * g i)) -
                                     2 * ((f i * g i) * (f j * g j))) (List.finRange N) =
        (f i * f i) * normSqInt g + normSqInt f * (g i * g i) - 2 * ((f i * g i) * innerInt f g) := by
      intro i
      rw [listIntSum_sub, listIntSum_add, listIntSum_mul_left, listIntSum_mul_right,
          listIntSum_mul_left, listIntSum_mul_left]
      rfl
    rw [listIntSum_congr _ _ _ (fun i _ => hIn i),
        listIntSum_sub, listIntSum_add, listIntSum_mul_right, listIntSum_mul_left,
        listIntSum_mul_left, listIntSum_mul_right]
    change normSqInt f * normSqInt g + normSqInt f * normSqInt g - 2 * (innerInt f g * innerInt f g) = _
    omega
  omega

theorem sumInt_sq_le_card_mul_normSq {N : Nat} (f : Fin N → Int) :
    sumInt f * sumInt f ≤ (N : Int) * normSqInt f := by
  have h := innerInt_sq_le (fun _ : Fin N => (1 : Int)) f
  have hIn : innerInt (fun _ : Fin N => (1 : Int)) f = sumInt f := by
    unfold innerInt sumInt; exact listIntSum_congr _ _ _ (fun i _ => Int.one_mul (f i))
  have hOne : normSqInt (fun _ : Fin N => (1 : Int)) = (N : Int) := by
    unfold normSqInt innerInt; rw [listIntSum_const, List.length_finRange]; omega
  rw [hIn, hOne] at h; exact h

/-- Regular graph on `N` vertices of degree `d` specified by its exact involution rotation map. -/
structure RotGraph (N d : Nat) where
  rot : Fin N × Fin d → Fin N × Fin d
  rot_invol : ∀ p : Fin N × Fin d, rot (rot p) = p

/-- Unnormalized adjacency operator `(A_G f)(u) = ∑_{e < d} f((rot (u, e)).1)`. -/
def adjOp {N d : Nat} (G : RotGraph N d) (f : Fin N → Int) : Fin N → Int :=
  fun u => listIntSum (fun e : Fin d => f (G.rot (u, e)).1) (List.finRange d)

/-- Pure-`Int` normalized `L^2` operator norm bound `λ(G) ≤ num / den` on mean-zero vectors:
    `den^2 * ‖A_G f‖_2^2 ≤ (num * d)^2 * ‖f‖_2^2`. -/
def L2NormBound {N d : Nat} (G : RotGraph N d) (num den : Nat) : Prop :=
  ∀ f : Fin N → Int, sumInt f = 0 →
    (den : Int) * (den : Int) * normSqInt (adjOp G f) ≤
    ((num * d : Nat) : Int) * ((num * d : Nat) : Int) * normSqInt f

theorem sumInt_adjOp {N d : Nat} (G : RotGraph N d) (hd : 0 < d) (f : Fin N → Int) :
    sumInt (adjOp G f) = (d : Int) * sumInt f := by
  unfold sumInt adjOp
  have hPrep : listIntSum (fun u : Fin N => listIntSum (fun e : Fin d => f (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) =
               listIntSum (fun u : Fin N => listIntSum (fun e : Fin d => f (G.rot (finToPair hd (pairToFin (u, e)))).1) (List.finRange d)) (List.finRange N) :=
    listIntSum_congr _ _ _ (fun u _ => listIntSum_congr _ _ _ (fun e _ => by rw [finToPair_pairToFin hd]))
  rw [hPrep, ← listIntSum_finRange_mul N d (fun x => f (G.rot (finToPair hd x)).1)]
  let σ : Fin (N * d) → Fin (N * d) := fun x => pairToFin (G.rot (finToPair hd x))
  have hInv : ∀ x : Fin (N * d), σ (σ x) = x := by
    intro x; dsimp only [σ]; rw [finToPair_pairToFin hd, G.rot_invol, pairToFin_finToPair hd]
  have hEq : listIntSum (fun x : Fin (N * d) => f (G.rot (finToPair hd x)).1) (List.finRange (N * d)) =
             listIntSum (fun x : Fin (N * d) => f (finToPair hd (σ x)).1) (List.finRange (N * d)) :=
    listIntSum_congr _ _ _ (fun x _ => by dsimp only [σ]; rw [finToPair_pairToFin hd])
  rw [hEq, listIntSum_finRange_invol σ hInv (fun x => f (finToPair hd x).1),
      listIntSum_finRange_mul N d]
  have hIn : ∀ u : Fin N,
      listIntSum (fun i : Fin d => f (finToPair hd (pairToFin (u, i))).1) (List.finRange d) =
      (d : Int) * f u := by
    intro u
    have h1 := listIntSum_congr (fun i : Fin d => f (finToPair hd (pairToFin (u, i))).1) (fun _ => f u)
      (List.finRange d) (fun i _ => by rw [finToPair_pairToFin hd])
    rw [h1, listIntSum_const, List.length_finRange]
  rw [listIntSum_congr _ _ _ (fun u _ => hIn u), listIntSum_mul_left]

/-- **GRAPH SQUARING `G.square : RotGraph N (d * d)`!** -/
def RotGraph.square {N d : Nat} (G : RotGraph N d) (hd : 0 < d) : RotGraph N (d * d) where
  rot := fun p =>
    let r1 := G.rot (p.1, (finToPair hd p.2).1)
    let r2 := G.rot (r1.1, (finToPair hd p.2).2)
    (r2.1, pairToFin (r2.2, r1.2))
  rot_invol := fun p => by
    rcases p with ⟨u, e⟩
    dsimp only
    rw [finToPair_pairToFin hd]
    have h2 : G.rot ((G.rot ((G.rot (u, (finToPair hd e).1)).1, (finToPair hd e).2)).1,
                     (G.rot ((G.rot (u, (finToPair hd e).1)).1, (finToPair hd e).2)).2) =
              ((G.rot (u, (finToPair hd e).1)).1, (finToPair hd e).2) := G.rot_invol _
    rw [h2]
    have h1 : G.rot ((G.rot (u, (finToPair hd e).1)).1, (G.rot (u, (finToPair hd e).1)).2) =
              (u, (finToPair hd e).1) := G.rot_invol _
    rw [h1, pairToFin_finToPair hd]

theorem adjOp_square {N d : Nat} (G : RotGraph N d) (hd : 0 < d) (f : Fin N → Int) :
    adjOp (G.square hd) f = adjOp G (adjOp G f) := by
  funext u; unfold adjOp
  rw [listIntSum_finRange_mul d d]
  refine listIntSum_congr _ _ (List.finRange d) (fun e1 _ =>
    listIntSum_congr _ _ (List.finRange d) (fun e2 _ => ?_))
  simp only [RotGraph.square, finToPair_pairToFin hd]

theorem L2NormBound_square {N d num den : Nat} (G : RotGraph N d) (hd : 0 < d)
    (hG : L2NormBound G num den) :
    L2NormBound (G.square hd) (num * num) (den * den) := by
  intro f hf0
  rw [adjOp_square G hd f]
  have hSum1 : sumInt (adjOp G f) = 0 := by rw [sumInt_adjOp G hd f, hf0, Int.mul_zero]
  have h1 := hG (adjOp G f) hSum1
  have h2 := hG f hf0
  have hDen2 : 0 ≤ (den : Int) * (den : Int) := int_sq_nonneg _
  have hNum2 : 0 ≤ ((num * d : Nat) : Int) * ((num * d : Nat) : Int) := int_sq_nonneg _
  have hStep1 := Int.mul_le_mul_of_nonneg_left h1 hDen2
  have hStep2 := Int.mul_le_mul_of_nonneg_left h2 hNum2
  have hChain : ((den : Int) * (den : Int)) * ((den : Int) * (den : Int) * normSqInt (adjOp G (adjOp G f))) ≤
                (((num * d : Nat) : Int) * ((num * d : Nat) : Int)) *
                (((num * d : Nat) : Int) * ((num * d : Nat) : Int) * normSqInt f) :=
    Int.le_trans hStep1 (Int.le_trans (by
      have hAC : ((den : Int) * (den : Int)) * (((num * d : Nat) : Int) * ((num * d : Nat) : Int) * normSqInt (adjOp G f)) =
                 (((num * d : Nat) : Int) * ((num * d : Nat) : Int)) * ((den : Int) * (den : Int) * normSqInt (adjOp G f)) := by ac_rfl
      rw [hAC]; exact hStep2) (Int.le_refl _))
  have hL : ((den * den : Nat) : Int) * ((den * den : Nat) : Int) * normSqInt (adjOp G (adjOp G f)) =
            ((den : Int) * (den : Int)) * ((den : Int) * (den : Int) * normSqInt (adjOp G (adjOp G f))) := by
    rw [Int.natCast_mul]; ac_rfl
  have hR : ((num * num * (d * d) : Nat) : Int) * ((num * num * (d * d) : Nat) : Int) * normSqInt f =
            (((num * d : Nat) : Int) * ((num * d : Nat) : Int)) *
            (((num * d : Nat) : Int) * ((num * d : Nat) : Int) * normSqInt f) := by
    have hNat : num * num * (d * d) = (num * d) * (num * d) := by ac_rfl
    rw [hNat, Int.natCast_mul]; ac_rfl
  rw [hL, hR]; exact hChain

/-- **REINGOLD–VADHAN–WIGDERSON ZIG-ZAG PRODUCT `G.zigzag H : RotGraph (N * D1) (D2 * D2)`!** -/
def RotGraph.zigzag {N D1 D2 : Nat} (G : RotGraph N D1) (H : RotGraph D1 D2)
    (hD1 : 0 < D1) (hD2 : 0 < D2) : RotGraph (N * D1) (D2 * D2) where
  rot := fun p =>
    let r1 := H.rot ((finToPair hD1 p.1).2, (finToPair hD2 p.2).1)
    let r2 := G.rot ((finToPair hD1 p.1).1, r1.1)
    let r3 := H.rot (r2.2, (finToPair hD2 p.2).2)
    (pairToFin (r2.1, r3.1), pairToFin (r3.2, r1.2))
  rot_invol := fun p => by
    rcases p with ⟨ui, ab⟩
    dsimp only
    rw [finToPair_pairToFin hD1, finToPair_pairToFin hD2]
    have h3 : H.rot ((H.rot ((G.rot ((finToPair hD1 ui).1, (H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).1)).2, (finToPair hD2 ab).2)).1,
                     (H.rot ((G.rot ((finToPair hD1 ui).1, (H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).1)).2, (finToPair hD2 ab).2)).2) =
              ((G.rot ((finToPair hD1 ui).1, (H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).1)).2, (finToPair hD2 ab).2) := H.rot_invol _
    rw [h3]
    have h2 : G.rot ((G.rot ((finToPair hD1 ui).1, (H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).1)).1,
                     (G.rot ((finToPair hD1 ui).1, (H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).1)).2) =
              ((finToPair hD1 ui).1, (H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).1) := G.rot_invol _
    rw [h2]
    have h1 : H.rot ((H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).1,
                     (H.rot ((finToPair hD1 ui).2, (finToPair hD2 ab).1)).2) =
              ((finToPair hD1 ui).2, (finToPair hD2 ab).1) := H.rot_invol _
    rw [h1, pairToFin_finToPair hD1, pairToFin_finToPair hD2]

/-- Lifted cloud operator `\tilde{B}` and edge-swap involution `\tilde{A}` for the zig-zag product. -/
def liftCloudB {N D1 D2 : Nat} (H : RotGraph D1 D2) (hD1 : 0 < D1)
    (w : Fin (N * D1) → Int) : Fin (N * D1) → Int := fun ui =>
  listIntSum (fun a : Fin D2 => w (pairToFin ((finToPair hD1 ui).1, (H.rot ((finToPair hD1 ui).2, a)).1))) (List.finRange D2)

def liftEdgeA {N D1 : Nat} (G : RotGraph N D1) (hD1 : 0 < D1)
    (w : Fin (N * D1) → Int) : Fin (N * D1) → Int := fun ui =>
  w (pairToFin (G.rot (finToPair hD1 ui)))

theorem adjOp_zigzag_eq {N D1 D2 : Nat} (G : RotGraph N D1) (H : RotGraph D1 D2)
    (hD1 : 0 < D1) (hD2 : 0 < D2) (w : Fin (N * D1) → Int) :
    adjOp (G.zigzag H hD1 hD2) w = liftCloudB H hD1 (liftEdgeA G hD1 (liftCloudB H hD1 w)) := by
  funext ui; unfold adjOp liftCloudB liftEdgeA
  rw [listIntSum_finRange_mul D2 D2]
  refine listIntSum_congr _ _ (List.finRange D2) (fun a _ => ?_)
  simp only [finToPair_pairToFin hD1]
  refine listIntSum_congr _ _ (List.finRange D2) (fun b _ => ?_)
  simp only [RotGraph.zigzag, finToPair_pairToFin hD2]

theorem normSqInt_liftEdgeA {N D1 : Nat} (G : RotGraph N D1) (hD1 : 0 < D1)
    (w : Fin (N * D1) → Int) :
    normSqInt (liftEdgeA G hD1 w) = normSqInt w := by
  let σ : Fin (N * D1) → Fin (N * D1) := fun x => pairToFin (G.rot (finToPair hD1 x))
  have hInv : ∀ x, σ (σ x) = x := fun x => by
    dsimp only [σ]; rw [finToPair_pairToFin hD1, G.rot_invol, pairToFin_finToPair hD1]
  exact listIntSum_finRange_invol σ hInv (fun x => w x * w x)

theorem liftCloudB_add {N D1 D2 : Nat} (H : RotGraph D1 D2) (hD1 : 0 < D1)
    (w1 w2 : Fin (N * D1) → Int) :
    liftCloudB H hD1 (fun x => w1 x + w2 x) = fun x => liftCloudB H hD1 w1 x + liftCloudB H hD1 w2 x := by
  funext x; unfold liftCloudB; exact listIntSum_add _ _ _

theorem liftCloudB_scale {N D1 D2 : Nat} (H : RotGraph D1 D2) (hD1 : 0 < D1)
    (c : Int) (w : Fin (N * D1) → Int) :
    liftCloudB H hD1 (fun x => c * w x) = fun x => c * liftCloudB H hD1 w x := by
  funext x; unfold liftCloudB; exact listIntSum_mul_left c _ _

theorem liftEdgeA_scale {N D1 : Nat} (G : RotGraph N D1) (hD1 : 0 < D1)
    (c : Int) (w : Fin (N * D1) → Int) :
    liftEdgeA G hD1 (fun x => c * w x) = fun x => c * liftEdgeA G hD1 w x := rfl

theorem liftCloudB_const_cloud {N D1 D2 : Nat} (H : RotGraph D1 D2) (hD1 : 0 < D1)
    (c : Fin N → Int) :
    liftCloudB H hD1 (fun x => c (finToPair hD1 x).1) = fun x => (D2 : Int) * c (finToPair hD1 x).1 := by
  funext x; unfold liftCloudB
  have h1 : listIntSum (fun a : Fin D2 => c (finToPair hD1 (pairToFin ((finToPair hD1 x).1, (H.rot ((finToPair hD1 x).2, a)).1))).1)
                       (List.finRange D2) =
            listIntSum (fun _ : Fin D2 => c (finToPair hD1 x).1) (List.finRange D2) :=
    listIntSum_congr _ _ _ (fun a _ => by rw [finToPair_pairToFin hD1])
  rw [h1, listIntSum_const, List.length_finRange]

theorem liftCloudB_perp_props {N D1 D2 : Nat} (H : RotGraph D1 D2) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hH : L2NormBound H 1 4) (w : Fin (N * D1) → Int)
    (hZeroCloud : ∀ u : Fin N, listIntSum (fun i : Fin D1 => w (pairToFin (u, i))) (List.finRange D1) = 0) :
    (∀ u : Fin N, listIntSum (fun i : Fin D1 => liftCloudB H hD1 w (pairToFin (u, i))) (List.finRange D1) = 0) ∧
    16 * normSqInt (liftCloudB H hD1 w) ≤ (D2 : Int) * (D2 : Int) * normSqInt w := by
  have hCloudEq : ∀ u : Fin N, (fun i : Fin D1 => liftCloudB H hD1 w (pairToFin (u, i))) =
      adjOp H (fun i : Fin D1 => w (pairToFin (u, i))) := by
    intro u; funext i; unfold liftCloudB adjOp; rw [finToPair_pairToFin hD1]
  refine ⟨fun u => ?_, ?_⟩
  · have hEq := hCloudEq u
    have hS : listIntSum (fun i : Fin D1 => liftCloudB H hD1 w (pairToFin (u, i))) (List.finRange D1) =
              sumInt (adjOp H (fun i : Fin D1 => w (pairToFin (u, i)))) := by
      unfold sumInt; exact listIntSum_congr _ _ _ (fun i _ => congrFun hEq i)
    rw [hS, sumInt_adjOp H hD2, show sumInt (fun i : Fin D1 => w (pairToFin (u, i))) = 0 from hZeroCloud u,
        Int.mul_zero]
  · unfold normSqInt innerInt
    rw [listIntSum_finRange_mul N D1, listIntSum_finRange_mul N D1,
        ← listIntSum_mul_left, ← listIntSum_mul_left]
    refine listIntSum_le_of_pointwise _ _ (List.finRange N) (fun u _ => ?_)
    have hBound := hH (fun i : Fin D1 => w (pairToFin (u, i))) (hZeroCloud u)
    have hEq := hCloudEq u
    have hL : listIntSum (fun i : Fin D1 => liftCloudB H hD1 w (pairToFin (u, i)) * liftCloudB H hD1 w (pairToFin (u, i))) (List.finRange D1) =
              normSqInt (adjOp H (fun i : Fin D1 => w (pairToFin (u, i)))) := by
      unfold normSqInt innerInt; exact listIntSum_congr _ _ _ (fun i _ => by rw [congrFun hEq i])
    rw [hL]
    have h16 : ((4 : Nat) : Int) * ((4 : Nat) : Int) = 16 := rfl
    have hD2m : ((1 * D2 : Nat) : Int) * ((1 * D2 : Nat) : Int) = (D2 : Int) * (D2 : Int) := by
      rw [Nat.one_mul]
    rw [h16, hD2m] at hBound; exact hBound

theorem innerInt_const_cloud_perp {N D1 : Nat} (hD1 : 0 < D1)
    (c : Fin N → Int) (w : Fin (N * D1) → Int)
    (hZeroCloud : ∀ u : Fin N, listIntSum (fun i : Fin D1 => w (pairToFin (u, i))) (List.finRange D1) = 0) :
    innerInt (fun x => c (finToPair hD1 x).1) w = 0 := by
  unfold innerInt
  rw [listIntSum_finRange_mul N D1]
  refine listIntSum_zero_of_all _ _ (fun u _ => ?_)
  have h1 : listIntSum (fun i : Fin D1 => c (finToPair hD1 (pairToFin (u, i))).1 * w (pairToFin (u, i))) (List.finRange D1) =
            listIntSum (fun i : Fin D1 => c u * w (pairToFin (u, i))) (List.finRange D1) :=
    listIntSum_congr _ _ _ (fun i _ => by rw [finToPair_pairToFin hD1])
  rw [h1, listIntSum_mul_left, hZeroCloud u, Int.mul_zero]

/-- **PURE-`Int` ZIG-ZAG EXPANSION THEOREM (`L2NormBound_zigzag`):**
    If `G : RotGraph N D1` satisfies `L2NormBound G 1 4` (`λ(G) ≤ 1/4`) and
    `H : RotGraph D1 D2` satisfies `L2NormBound H 1 4` (`λ(H) ≤ 1/4`), then
    **`G.zigzag H` satisfies `L2NormBound (G.zigzag H) 1 2` (`λ(G 𝓩 H) ≤ 1/2`)** —
    proved 100% in pure `Int` with ZERO reals, ZERO rationals, ZERO square roots,
    and ZERO spectral theorem! -/
theorem L2NormBound_zigzag {N D1 D2 : Nat} (G : RotGraph N D1) (H : RotGraph D1 D2)
    (hD1 : 0 < D1) (hD2 : 0 < D2)
    (hG : L2NormBound G 1 4) (hH : L2NormBound H 1 4) :
    L2NormBound (G.zigzag H hD1 hD2) 1 2 := by
  intro f hf0
  let cloudF : Fin N → Int := fun u => listIntSum (fun i : Fin D1 => f (pairToFin (u, i))) (List.finRange D1)
  have hCloudFSum : sumInt cloudF = 0 := by
    unfold sumInt cloudF; rw [← listIntSum_finRange_mul N D1 f]; exact hf0
  let Fpar : Fin (N * D1) → Int := fun x => cloudF (finToPair hD1 x).1
  let Fperp : Fin (N * D1) → Int := fun x => (D1 : Int) * f x - Fpar x
  have hFsplit : (fun x => (D1 : Int) * f x) = fun x => Fpar x + Fperp x := by
    funext x; dsimp only [Fperp]; omega
  have hFperp0 : ∀ u : Fin N, listIntSum (fun i : Fin D1 => Fperp (pairToFin (u, i))) (List.finRange D1) = 0 := by
    intro u; dsimp only [Fperp, Fpar]
    rw [listIntSum_sub, listIntSum_mul_left]
    have hC : listIntSum (fun i : Fin D1 => cloudF (finToPair hD1 (pairToFin (u, i))).1) (List.finRange D1) =
              (D1 : Int) * cloudF u := by
      have h1 := listIntSum_congr (fun i : Fin D1 => cloudF (finToPair hD1 (pairToFin (u, i))).1)
        (fun _ => cloudF u) (List.finRange D1) (fun i _ => by rw [finToPair_pairToFin hD1])
      rw [h1, listIntSum_const, List.length_finRange]
    rw [hC]; dsimp only [cloudF]; omega
  have hPythF : normSqInt Fpar + normSqInt Fperp = (D1 : Int) * (D1 : Int) * normSqInt f := by
    rw [← normSqInt_add_of_ortho Fpar Fperp (innerInt_const_cloud_perp hD1 cloudF Fperp hFperp0),
        ← hFsplit, normSqInt_scale]
  have hFparNorm : normSqInt Fpar = (D1 : Int) * normSqInt cloudF := by
    unfold normSqInt innerInt Fpar
    rw [listIntSum_finRange_mul N D1, ← listIntSum_mul_left]
    refine listIntSum_congr _ _ (List.finRange N) (fun u _ => ?_)
    have h1 := listIntSum_congr (fun i : Fin D1 => cloudF (finToPair hD1 (pairToFin (u, i))).1 * cloudF (finToPair hD1 (pairToFin (u, i))).1)
      (fun _ => cloudF u * cloudF u) (List.finRange D1) (fun i _ => by rw [finToPair_pairToFin hD1])
    rw [h1, listIntSum_const, List.length_finRange]
  -- Step 1: g = liftCloudB (D1 * f) = D2 * Fpar + liftCloudB Fperp
  have ⟨hBFperp0, hBFperpNorm⟩ := liftCloudB_perp_props H hD1 hD2 hH Fperp hFperp0
  let g := liftCloudB H hD1 (fun x => (D1 : Int) * f x)
  have hgEq : g = fun x => (D2 : Int) * Fpar x + liftCloudB H hD1 Fperp x := by
    dsimp only [g]; rw [hFsplit, liftCloudB_add, liftCloudB_const_cloud]
  have hgNorm : normSqInt g ≤ (D2 : Int) * (D2 : Int) * ((D1 : Int) * (D1 : Int) * normSqInt f) := by
    rw [hgEq, normSqInt_add_of_ortho _ _ (by
      rw [innerInt_mul_left, innerInt_const_cloud_perp hD1 cloudF _ hBFperp0, Int.mul_zero]),
      normSqInt_scale]
    have hBFLe : normSqInt (liftCloudB H hD1 Fperp) ≤ (D2 : Int) * (D2 : Int) * normSqInt Fperp := by
      have hN0 := normSqInt_nonneg (liftCloudB H hD1 Fperp); omega
    rw [← hPythF, Int.mul_add]; omega
  -- Step 2: h = liftEdgeA g, decompose D1 * h = Hpar + Hperp
  let h := liftEdgeA G hD1 g
  have hhNorm : normSqInt h = normSqInt g := normSqInt_liftEdgeA G hD1 g
  let cloudH : Fin N → Int := fun u => listIntSum (fun i : Fin D1 => h (pairToFin (u, i))) (List.finRange D1)
  let Hpar : Fin (N * D1) → Int := fun x => cloudH (finToPair hD1 x).1
  let Hperp : Fin (N * D1) → Int := fun x => (D1 : Int) * h x - Hpar x
  have hHsplit : (fun x => (D1 : Int) * h x) = fun x => Hpar x + Hperp x := by
    funext x; dsimp only [Hperp]; omega
  have hHperp0 : ∀ u : Fin N, listIntSum (fun i : Fin D1 => Hperp (pairToFin (u, i))) (List.finRange D1) = 0 := by
    intro u; dsimp only [Hperp, Hpar]
    rw [listIntSum_sub, listIntSum_mul_left]
    have hC : listIntSum (fun i : Fin D1 => cloudH (finToPair hD1 (pairToFin (u, i))).1) (List.finRange D1) =
              (D1 : Int) * cloudH u := by
      have h1 := listIntSum_congr (fun i : Fin D1 => cloudH (finToPair hD1 (pairToFin (u, i))).1)
        (fun _ => cloudH u) (List.finRange D1) (fun i _ => by rw [finToPair_pairToFin hD1])
      rw [h1, listIntSum_const, List.length_finRange]
    rw [hC]; dsimp only [cloudH]; omega
  have hPythH : normSqInt Hpar + normSqInt Hperp = (D1 : Int) * (D1 : Int) * normSqInt h := by
    rw [← normSqInt_add_of_ortho Hpar Hperp (innerInt_const_cloud_perp hD1 cloudH Hperp hHperp0),
        ← hHsplit, normSqInt_scale]
  -- Split Hpar = Hpar1 + Hpar2
  let c1 : Fin N → Int := fun u => (D2 : Int) * adjOp G cloudF u
  let c2 : Fin N → Int := fun u => listIntSum (fun i : Fin D1 => liftEdgeA G hD1 (liftCloudB H hD1 Fperp) (pairToFin (u, i))) (List.finRange D1)
  have hCloudHSplit : ∀ u : Fin N, cloudH u = c1 u + c2 u := by
    intro u; dsimp only [cloudH, h, c1, c2, liftEdgeA, adjOp]
    rw [hgEq, ← listIntSum_mul_left, ← listIntSum_add]
    refine listIntSum_congr _ _ (List.finRange D1) (fun i _ => ?_)
    simp only [finToPair_pairToFin hD1, Fpar]
  let Hpar1 : Fin (N * D1) → Int := fun x => c1 (finToPair hD1 x).1
  let Hpar2 : Fin (N * D1) → Int := fun x => c2 (finToPair hD1 x).1
  have hHparEq : Hpar = fun x => Hpar1 x + Hpar2 x := by
    funext x; dsimp only [Hpar, Hpar1, Hpar2]; exact hCloudHSplit _
  -- Bound 16 * normSqInt Hpar1 <= D1^2 * D2^2 * normSqInt Fpar
  have hBound1 : 16 * normSqInt Hpar1 ≤ (D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * normSqInt Fpar := by
    have hN1 : normSqInt Hpar1 = (D1 : Int) * ((D2 : Int) * (D2 : Int) * normSqInt (adjOp G cloudF)) := by
      unfold normSqInt innerInt Hpar1 c1
      rw [listIntSum_finRange_mul N D1, ← listIntSum_mul_left, ← listIntSum_mul_left]
      refine listIntSum_congr _ _ (List.finRange N) (fun u _ => ?_)
      have h1 := listIntSum_congr
        (fun i : Fin D1 => ((D2 : Int) * adjOp G cloudF (finToPair hD1 (pairToFin (u, i))).1) *
                           ((D2 : Int) * adjOp G cloudF (finToPair hD1 (pairToFin (u, i))).1))
        (fun _ => (D2 : Int) * (D2 : Int) * (adjOp G cloudF u * adjOp G cloudF u))
        (List.finRange D1) (fun i _ => by rw [finToPair_pairToFin hD1]; ac_rfl)
      rw [h1, listIntSum_const, List.length_finRange]
    have hGB := hG cloudF hCloudFSum
    have h16 : ((4 : Nat) : Int) * ((4 : Nat) : Int) = 16 := rfl
    have hD1m : ((1 * D1 : Nat) : Int) * ((1 * D1 : Nat) : Int) = (D1 : Int) * (D1 : Int) := by rw [Nat.one_mul]
    rw [h16, hD1m] at hGB
    have hPos : 0 ≤ (D1 : Int) * ((D2 : Int) * (D2 : Int)) :=
      Int.mul_nonneg (Int.natCast_nonneg D1) (int_sq_nonneg _)
    have hMul := Int.mul_le_mul_of_nonneg_left hGB hPos
    rw [hN1, hFparNorm]
    have hL : 16 * ((D1 : Int) * ((D2 : Int) * (D2 : Int) * normSqInt (adjOp G cloudF))) =
              ((D1 : Int) * ((D2 : Int) * (D2 : Int))) * (16 * normSqInt (adjOp G cloudF)) := by ac_rfl
    have hR : (D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * ((D1 : Int) * normSqInt cloudF) =
              ((D1 : Int) * ((D2 : Int) * (D2 : Int))) * ((D1 : Int) * (D1 : Int) * normSqInt cloudF) := by ac_rfl
    rw [hL, hR]; exact hMul
  -- Bound 16 * normSqInt Hpar2 <= D1^2 * D2^2 * normSqInt Fperp
  have hBound2 : 16 * normSqInt Hpar2 ≤ (D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * normSqInt Fperp := by
    have hN2 : normSqInt Hpar2 ≤ (D1 : Int) * (D1 : Int) * normSqInt (liftEdgeA G hD1 (liftCloudB H hD1 Fperp)) := by
      unfold normSqInt innerInt Hpar2
      rw [listIntSum_finRange_mul N D1, listIntSum_finRange_mul N D1, ← listIntSum_mul_left]
      refine listIntSum_le_of_pointwise _ _ (List.finRange N) (fun u _ => ?_)
      have h1 := listIntSum_congr
        (fun i : Fin D1 => c2 (finToPair hD1 (pairToFin (u, i))).1 * c2 (finToPair hD1 (pairToFin (u, i))).1)
        (fun _ => c2 u * c2 u) (List.finRange D1) (fun i _ => by rw [finToPair_pairToFin hD1])
      rw [h1, listIntSum_const, List.length_finRange]
      have hCS := sumInt_sq_le_card_mul_normSq (fun i : Fin D1 => liftEdgeA G hD1 (liftCloudB H hD1 Fperp) (pairToFin (u, i)))
      have hMul := Int.mul_le_mul_of_nonneg_left hCS (Int.natCast_nonneg D1)
      have hR : (D1 : Int) * ((D1 : Int) * normSqInt (fun i : Fin D1 => liftEdgeA G hD1 (liftCloudB H hD1 Fperp) (pairToFin (u, i)))) =
                (D1 : Int) * (D1 : Int) * listIntSum (fun i : Fin D1 =>
                  liftEdgeA G hD1 (liftCloudB H hD1 Fperp) (pairToFin (u, i)) *
                  liftEdgeA G hD1 (liftCloudB H hD1 Fperp) (pairToFin (u, i))) (List.finRange D1) := by
        unfold normSqInt innerInt; ac_rfl
      rw [← hR]; exact hMul
    rw [normSqInt_liftEdgeA] at hN2
    have hMul := Int.mul_le_mul_of_nonneg_left hBFperpNorm (int_sq_nonneg (D1 : Int))
    have hL : 16 * normSqInt Hpar2 ≤ ((D1 : Int) * (D1 : Int)) * (16 * normSqInt (liftCloudB H hD1 Fperp)) := by
      have h16 := Int.mul_le_mul_of_nonneg_left hN2 (by omega : (0 : Int) ≤ 16)
      have hAC : 16 * ((D1 : Int) * (D1 : Int) * normSqInt (liftCloudB H hD1 Fperp)) =
                 ((D1 : Int) * (D1 : Int)) * (16 * normSqInt (liftCloudB H hD1 Fperp)) := by ac_rfl
      rwa [hAC] at h16
    have hR : ((D1 : Int) * (D1 : Int)) * ((D2 : Int) * (D2 : Int) * normSqInt Fperp) =
              (D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * normSqInt Fperp := by ac_rfl
    rw [← hR]; exact Int.le_trans hL hMul
  -- Combine Hpar via normSqInt_add_le_two: 16 * normSqInt Hpar <= 2 * D1^4 * D2^2 * normSqInt f
  have hHparBound : 16 * normSqInt Hpar ≤
      2 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) * ((D2 : Int) * (D2 : Int)) * normSqInt f := by
    have hTwo := normSqInt_add_le_two Hpar1 Hpar2
    rw [← hHparEq] at hTwo
    have h16Two := Int.mul_le_mul_of_nonneg_left hTwo (by omega : (0 : Int) ≤ 16)
    have hAdd : 16 * (2 * normSqInt Hpar1 + 2 * normSqInt Hpar2) =
                2 * (16 * normSqInt Hpar1) + 2 * (16 * normSqInt Hpar2) := by omega
    rw [hAdd] at h16Two
    have hSum : 2 * (16 * normSqInt Hpar1) + 2 * (16 * normSqInt Hpar2) ≤
                2 * ((D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * normSqInt Fpar) +
                2 * ((D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * normSqInt Fperp) := by omega
    have hFact : 2 * ((D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * normSqInt Fpar) +
                 2 * ((D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int)) * normSqInt Fperp) =
                 2 * ((D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int))) * (normSqInt Fpar + normSqInt Fperp) := by
      rw [Int.mul_add]; ac_rfl
    rw [hFact, hPythF] at hSum
    have hRearr : 2 * ((D1 : Int) * (D1 : Int) * ((D2 : Int) * (D2 : Int))) * ((D1 : Int) * (D1 : Int) * normSqInt f) =
                  2 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) * ((D2 : Int) * (D2 : Int)) * normSqInt f := by ac_rfl
    rw [hRearr] at hSum
    exact Int.le_trans h16Two hSum
  -- Step 3: Apply liftCloudB to D1 * h = Hpar + Hperp
  have ⟨hBHperp0, hBHperpNorm⟩ := liftCloudB_perp_props H hD1 hD2 hH Hperp hHperp0
  have hHperpLe : normSqInt Hperp ≤ (D1 : Int) * (D1 : Int) * normSqInt h := by
    have hP0 := normSqInt_nonneg Hpar; omega
  have hBHperpBound : 16 * normSqInt (liftCloudB H hD1 Hperp) ≤
      ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
      ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f := by
    have h1 := Int.mul_le_mul_of_nonneg_left hHperpLe (int_sq_nonneg (D2 : Int))
    have h2 := Int.mul_le_mul_of_nonneg_left hgNorm
      (Int.mul_nonneg (int_sq_nonneg (D2 : Int)) (int_sq_nonneg (D1 : Int)))
    rw [hhNorm] at h1
    have hAC1 : (D2 : Int) * (D2 : Int) * ((D1 : Int) * (D1 : Int) * normSqInt g) =
                ((D2 : Int) * (D2 : Int) * ((D1 : Int) * (D1 : Int))) * normSqInt g := by ac_rfl
    have hAC2 : ((D2 : Int) * (D2 : Int) * ((D1 : Int) * (D1 : Int))) *
                ((D2 : Int) * (D2 : Int) * ((D1 : Int) * (D1 : Int) * normSqInt f)) =
                ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
                ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f := by ac_rfl
    rw [hAC1] at h1; rw [hAC2] at h2
    exact Int.le_trans hBHperpNorm (Int.le_trans h1 h2)
  -- Final assembly: liftCloudB (D1 * h) = (D1 * D1) * adjOp (G.zigzag H) f
  have hFinalEq : liftCloudB H hD1 (fun x => (D1 : Int) * h x) =
                  fun x => ((D1 : Int) * (D1 : Int)) * adjOp (G.zigzag H hD1 hD2) f x := by
    rw [adjOp_zigzag_eq G H hD1 hD2 f]
    dsimp only [h, g]
    rw [liftCloudB_scale, liftCloudB_scale, liftEdgeA_scale, liftCloudB_scale]
    funext x; rw [Int.mul_assoc]
  have hFinalPyth : normSqInt (liftCloudB H hD1 (fun x => (D1 : Int) * h x)) =
      (D2 : Int) * (D2 : Int) * normSqInt Hpar + normSqInt (liftCloudB H hD1 Hperp) := by
    rw [hHsplit, liftCloudB_add, liftCloudB_const_cloud,
        normSqInt_add_of_ortho _ _ (by
          rw [innerInt_mul_left, innerInt_const_cloud_perp hD1 cloudH _ hBHperp0, Int.mul_zero]),
        normSqInt_scale]
  have h16Final : 16 * normSqInt (liftCloudB H hD1 (fun x => (D1 : Int) * h x)) ≤
      4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
      ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f := by
    rw [hFinalPyth]
    have hA := Int.mul_le_mul_of_nonneg_left hHparBound (int_sq_nonneg (D2 : Int))
    have hAC_A : (D2 : Int) * (D2 : Int) * (16 * normSqInt Hpar) = 16 * ((D2 : Int) * (D2 : Int) * normSqInt Hpar) := by ac_rfl
    have hAC_AR : (D2 : Int) * (D2 : Int) * (2 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
                  ((D2 : Int) * (D2 : Int)) * normSqInt f) =
                  2 * (((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
                  ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f) := by ac_rfl
    rw [hAC_A, hAC_AR] at hA
    have hNonnegRHS : 0 ≤ ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
                          ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
                                     (Int.mul_nonneg (int_sq_nonneg _) (int_sq_nonneg _)))
                     (normSqInt_nonneg f)
    have hSum : 16 * ((D2 : Int) * (D2 : Int) * normSqInt Hpar + normSqInt (liftCloudB H hD1 Hperp)) =
                16 * ((D2 : Int) * (D2 : Int) * normSqInt Hpar) + 16 * normSqInt (liftCloudB H hD1 Hperp) := by omega
    rw [hSum]
    have h4 : 4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
              ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f =
              4 * (((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
              ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f) := by ac_rfl
    rw [h4]; omega
  rw [hFinalEq, normSqInt_scale] at h16Final
  -- Cancel 4 * D1^4 > 0!
  have hD1Pos : (0 : Int) < (D1 : Int) := by omega
  have hD14Pos : (0 : Int) < (D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int)) :=
    Int.mul_pos (Int.mul_pos hD1Pos hD1Pos) (Int.mul_pos hD1Pos hD1Pos)
  have hFactor : 0 < 4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) := by omega
  have hCancel : (4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int)))) *
                 ((2 : Int) * (2 : Int) * normSqInt (adjOp (G.zigzag H hD1 hD2) f)) ≤
                 (4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int)))) *
                 (((1 * (D2 * D2) : Nat) : Int) * ((1 * (D2 * D2) : Nat) : Int) * normSqInt f) := by
    have hL : (4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int)))) *
              ((2 : Int) * (2 : Int) * normSqInt (adjOp (G.zigzag H hD1 hD2) f)) =
              16 * (((D1 : Int) * (D1 : Int)) * ((D1 : Int) * (D1 : Int)) * normSqInt (adjOp (G.zigzag H hD1 hD2) f)) := by
      have h16 : (4 : Int) * ((2 : Int) * (2 : Int)) = 16 := rfl
      calc _ = ((4 : Int) * ((2 : Int) * (2 : Int))) *
               (((D1 : Int) * (D1 : Int)) * ((D1 : Int) * (D1 : Int)) * normSqInt (adjOp (G.zigzag H hD1 hD2) f)) := by ac_rfl
        _ = _ := by rw [h16]
    have hR : (4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int)))) *
              (((1 * (D2 * D2) : Nat) : Int) * ((1 * (D2 * D2) : Nat) : Int) * normSqInt f) =
              4 * ((D1 : Int) * (D1 : Int) * ((D1 : Int) * (D1 : Int))) *
              ((D2 : Int) * (D2 : Int) * ((D2 : Int) * (D2 : Int))) * normSqInt f := by
      rw [Nat.one_mul, Int.natCast_mul]; ac_rfl
    rw [hL, hR]; exact h16Final
  exact Int.le_of_mul_le_mul_left hCancel hFactor

/-- Non-loop half-edges oriented strictly upward (`u.val < (G.rot (u, e)).1.val`). -/
def rotGraphEdges {N d : Nat} (G : RotGraph N d) : List (Fin N × Fin d) :=
  (List.finRange N).flatMap (fun u =>
    ((List.finRange d).filter (fun e => decide (u.val < (G.rot (u, e)).1.val))).map (fun e => (u, e)))

/-- Exact conversion of any `RotGraph N d` into a loop-free `Mod3DirGraph N mE`
    with total `Mod_3` charge `1 (mod 3)` (hence UNSAT whenever `1 ≤ N`). -/
def rotGraphToMod3 {N d : Nat} (G : RotGraph N d) : Mod3DirGraph N (rotGraphEdges G).length where
  src := fun idx => ((rotGraphEdges G).get idx).1
  dst := fun idx => (G.rot ((rotGraphEdges G).get idx)).1
  no_loop := fun idx => by
    have hMem : (rotGraphEdges G).get idx ∈ rotGraphEdges G := List.get_mem _ idx
    unfold rotGraphEdges at hMem
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hMem
    rcases hMem with ⟨u, _, e, ⟨_, hlt⟩, hEq⟩
    change (u, e) = (rotGraphEdges G).get idx at hEq
    rw [← hEq]; intro hLoop; dsimp only at hLoop
    have hVal : u.val = (G.rot (u, e)).1.val := congrArg Fin.val hLoop
    omega
  charge := fun v => if v.val = 0 then 1 else 0

theorem countBool_finRange_get {α : Type} (xs : List α) (p : α → Bool) :
    countBool (fun e : Fin xs.length => p (xs.get e)) (List.finRange xs.length) = countBool p xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change countBool (fun e : Fin (rest.length + 1) => p ((a :: rest).get e))
             (List.finRange (rest.length + 1)) = countBool p (a :: rest)
    rw [List.finRange_succ]; simp only [countBool, countBool_map]
    exact congrArg ((if p a = true then 1 else 0) + ·) ih

/-- Double-counting identity: for any symmetric edge property `P : Fin N → Fin N → Bool`
    with `P u u = false` and `P u v = P v u`, twice the count over `rotGraphEdges G` equals
    the total directed count over ALL `(u, e) : Fin N × Fin d`! -/
theorem rotGraphEdges_double_count {N d : Nat} (G : RotGraph N d) (hd : 0 < d)
    (P : Fin N → Fin N → Bool) (hSymm : ∀ u v, P u v = P v u) (hIrrefl : ∀ u, P u u = false) :
    2 * countBool (fun p => P p.1 (G.rot p).1) (rotGraphEdges G) =
    listSum (fun u : Fin N => countBool (fun e : Fin d => P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) := by
  have hCountFlat : ∀ {α β : Type} (q : β → Bool) (xs : List α) (f : α → List β),
      countBool q (xs.flatMap f) = listSum (fun x => countBool q (f x)) xs := by
    intro α β q xs f; induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons, countBool_append, listSum, ih]
  have hCntLt : countBool (fun p => P p.1 (G.rot p).1) (rotGraphEdges G) =
      listSum (fun u : Fin N => countBool (fun e : Fin d => decide (u.val < (G.rot (u, e)).1.val) && P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) := by
    unfold rotGraphEdges; rw [hCountFlat]
    have hCongr : ∀ (f g : Fin N → Nat) (xs : List (Fin N)), (∀ x ∈ xs, f x = g x) → listSum f xs = listSum g xs := by
      intro f g xs h; induction xs with | nil => rfl | cons a tl ih => simp [listSum, h a (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
    refine hCongr _ _ (List.finRange N) (fun u _ => ?_)
    rw [countBool_map]
    have hFilt : ∀ xs : List (Fin d),
        countBool (fun e => P u (G.rot (u, e)).1) (xs.filter (fun e => decide (u.val < (G.rot (u, e)).1.val))) =
        countBool (fun e => decide (u.val < (G.rot (u, e)).1.val) && P u (G.rot (u, e)).1) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons e rest ih =>
        simp only [List.filter_cons, countBool]
        by_cases h : u.val < (G.rot (u, e)).1.val <;> simp [h, countBool, ih]
    exact hFilt (List.finRange d)
  -- By involution G.rot, sum of [u < v ∧ P u v] equals sum of [v < u ∧ P u v]
  have hSymmSum :
      (listSum (fun u : Fin N => countBool (fun e : Fin d => decide (u.val < (G.rot (u, e)).1.val) && P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) : Int) =
      (listSum (fun u : Fin N => countBool (fun e : Fin d => decide ((G.rot (u, e)).1.val < u.val) && P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) : Int) := by
    have hToInt : ∀ (q : Fin N → Fin d → Bool),
        (listSum (fun u : Fin N => countBool (fun e : Fin d => q u e) (List.finRange d)) (List.finRange N) : Int) =
        listIntSum (fun x : Fin (N * d) => if q (finToPair hd x).1 (finToPair hd x).2 then (1 : Int) else 0) (List.finRange (N * d)) := by
      intro q
      rw [listIntSum_finRange_mul N d, ← listIntSum_natCast]
      refine listIntSum_congr _ _ (List.finRange N) (fun u _ => ?_)
      rw [countBool_eq_listSum, ← listIntSum_natCast]
      refine listIntSum_congr _ _ (List.finRange d) (fun e _ => ?_)
      rw [finToPair_pairToFin hd]; cases q u e <;> rfl
    rw [hToInt, hToInt]
    let σ : Fin (N * d) → Fin (N * d) := fun x => pairToFin (G.rot (finToPair hd x))
    have hInv : ∀ x, σ (σ x) = x := fun x => by
      dsimp only [σ]; rw [finToPair_pairToFin hd, G.rot_invol, pairToFin_finToPair hd]
    rw [← listIntSum_finRange_invol σ hInv]
    refine listIntSum_congr _ _ (List.finRange (N * d)) (fun x _ => ?_)
    dsimp only [σ]; rw [finToPair_pairToFin hd, G.rot_invol, hSymm (G.rot (finToPair hd x)).1 (finToPair hd x).1]
  have hSymmNat :
      listSum (fun u : Fin N => countBool (fun e : Fin d => decide (u.val < (G.rot (u, e)).1.val) && P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) =
      listSum (fun u : Fin N => countBool (fun e : Fin d => decide ((G.rot (u, e)).1.val < u.val) && P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) := by
    omega
  rw [hCntLt]
  have hAdd : 2 * listSum (fun u : Fin N => countBool (fun e : Fin d => decide (u.val < (G.rot (u, e)).1.val) && P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) =
      listSum (fun u : Fin N =>
        countBool (fun e : Fin d => decide (u.val < (G.rot (u, e)).1.val) && P u (G.rot (u, e)).1) (List.finRange d) +
        countBool (fun e : Fin d => decide ((G.rot (u, e)).1.val < u.val) && P u (G.rot (u, e)).1) (List.finRange d)) (List.finRange N) := by
    rw [listSum_add, ← hSymmNat]; omega
  rw [hAdd]
  have hCongr : ∀ (f g : Fin N → Nat) (xs : List (Fin N)), (∀ x ∈ xs, f x = g x) → listSum f xs = listSum g xs := by
    intro f g xs h; induction xs with | nil => rfl | cons a tl ih => simp [listSum, h a (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
  refine hCongr _ _ (List.finRange N) (fun u _ => ?_)
  have hAux : ∀ xs : List (Fin d),
      countBool (fun e => decide (u.val < (G.rot (u, e)).1.val) && P u (G.rot (u, e)).1) xs +
      countBool (fun e => decide ((G.rot (u, e)).1.val < u.val) && P u (G.rot (u, e)).1) xs =
      countBool (fun e => P u (G.rot (u, e)).1) xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons e rest ih =>
      simp only [countBool]
      by_cases h1 : u.val < (G.rot (u, e)).1.val
      · have h2 : ¬ ((G.rot (u, e)).1.val < u.val) := by omega
        simp [h1, h2]; omega
      · by_cases h2 : (G.rot (u, e)).1.val < u.val
        · simp [h1, h2]; omega
        · have hEq : u = (G.rot (u, e)).1 := Fin.ext (by omega)
          have hP0 : P u (G.rot (u, e)).1 = false := by rw [← hEq, hIrrefl u]
          simp only [h1, h2, hP0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih
  exact hAux (List.finRange d)

/-- Exact degree bound: every vertex of `rotGraphToMod3 G` has degree `≤ d`! -/
theorem rotGraphToMod3_vertexDeg_le {N d : Nat} (G : RotGraph N d) (hd : 0 < d) (v : Fin N) :
    vertexDeg3 (rotGraphToMod3 G) v ≤ d := by
  let S : BitVecN N := fun u => u == v
  have hDegEqCut : vertexDeg3 (rotGraphToMod3 G) v = cutSize3 (rotGraphToMod3 G) S := by
    unfold vertexDeg3 cutSize3 isInc3
    refine countBool_eq_of_iff _ _ (List.finRange (rotGraphEdges G).length) (fun idx _ => ?_)
    have hNe := (rotGraphToMod3 G).no_loop idx
    dsimp only [S]
    by_cases hs : (rotGraphToMod3 G).src idx = v
    · have hdn : (rotGraphToMod3 G).dst idx ≠ v := fun h => hNe (hs.trans h.symm)
      have hbd : ((rotGraphToMod3 G).dst idx == v) = false := by
        cases hb : ((rotGraphToMod3 G).dst idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hdn
      simp [hs, hbd]
    · have hbs : ((rotGraphToMod3 G).src idx == v) = false := by
        cases hb : ((rotGraphToMod3 G).src idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hs
      by_cases hd' : (rotGraphToMod3 G).dst idx = v
      · simp [hbs, hd']
      · have hbd : ((rotGraphToMod3 G).dst idx == v) = false := by
          cases hb : ((rotGraphToMod3 G).dst idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hd'
        simp [hbs, hbd]
  rw [hDegEqCut]
  unfold cutSize3 rotGraphToMod3; dsimp only
  rw [countBool_finRange_get (rotGraphEdges G) (fun p => xor (S p.1) (S (G.rot p).1))]
  have hDbl := rotGraphEdges_double_count G hd (fun a b => xor (S a) (S b))
    (fun a b => by cases S a <;> cases S b <;> rfl) (fun a => by cases S a <;> rfl)
  -- Each vertex u ≠ v contributes only edges landing at v; by involution total = 2 * #{e : (G.rot (v, e)).1 ≠ v} <= 2 * d!
  have hSumLe : listSum (fun u : Fin N => countBool (fun e : Fin d => xor (S u) (S (G.rot (u, e)).1)) (List.finRange d)) (List.finRange N) ≤ 2 * d := by
    have hSplit :
        (listSum (fun u : Fin N => countBool (fun e : Fin d => xor (S u) (S (G.rot (u, e)).1)) (List.finRange d)) (List.finRange N) : Int) =
        listIntSum (fun x : Fin (N * d) => if (finToPair hd x).1 == v then (1 : Int) else 0) (List.finRange (N * d)) +
        listIntSum (fun x : Fin (N * d) => if (G.rot (finToPair hd x)).1 == v then (1 : Int) else 0) (List.finRange (N * d)) -
        2 * listIntSum (fun x : Fin (N * d) => if ((finToPair hd x).1 == v) && ((G.rot (finToPair hd x)).1 == v) then (1 : Int) else 0) (List.finRange (N * d)) := by
      have hToInt : (listSum (fun u : Fin N => countBool (fun e : Fin d => xor (S u) (S (G.rot (u, e)).1)) (List.finRange d)) (List.finRange N) : Int) =
          listIntSum (fun x : Fin (N * d) => if xor (S (finToPair hd x).1) (S (G.rot (finToPair hd x)).1) then (1 : Int) else 0) (List.finRange (N * d)) := by
        rw [listIntSum_finRange_mul N d, ← listIntSum_natCast]
        refine listIntSum_congr _ _ (List.finRange N) (fun u _ => ?_)
        rw [countBool_eq_listSum, ← listIntSum_natCast]
        refine listIntSum_congr _ _ (List.finRange d) (fun e _ => ?_)
        rw [finToPair_pairToFin hd]; cases xor (S u) (S (G.rot (u, e)).1) <;> rfl
      rw [hToInt, ← listIntSum_mul_left, ← listIntSum_add, ← listIntSum_sub]
      refine listIntSum_congr _ _ (List.finRange (N * d)) (fun x _ => ?_)
      dsimp only [S]
      have hpt : ∀ a b : Bool,
          (if xor a b = true then (1 : Int) else 0) =
          ((if a = true then 1 else 0) + (if b = true then 1 else 0)) -
          2 * (if (a && b) = true then 1 else 0) := by decide
      exact hpt ((finToPair hd x).1 == v) ((G.rot (finToPair hd x)).1 == v)
    have hCnt1 : listIntSum (fun x : Fin (N * d) => if (finToPair hd x).1 == v then (1 : Int) else 0) (List.finRange (N * d)) = (d : Int) := by
      rw [listIntSum_finRange_mul N d]
      have hIn : ∀ u : Fin N, listIntSum (fun e : Fin d => if (finToPair hd (pairToFin (u, e))).1 == v then (1 : Int) else 0) (List.finRange d) =
          if u == v then (d : Int) else 0 := by
        intro u
        have h1 := listIntSum_congr (fun e : Fin d => if (finToPair hd (pairToFin (u, e))).1 == v then (1 : Int) else 0)
          (fun _ => if u == v then (1 : Int) else 0) (List.finRange d) (fun e _ => by rw [finToPair_pairToFin hd])
        rw [h1, listIntSum_const, List.length_finRange]; cases (u == v) <;> simp
      rw [listIntSum_congr _ _ _ (fun u _ => hIn u),
          listIntSum_ite_unique (List.finRange N) (List.nodup_finRange N) v (List.mem_finRange v) (d : Int)]
    have hCnt2 : listIntSum (fun x : Fin (N * d) => if (G.rot (finToPair hd x)).1 == v then (1 : Int) else 0) (List.finRange (N * d)) = (d : Int) := by
      let σ : Fin (N * d) → Fin (N * d) := fun x => pairToFin (G.rot (finToPair hd x))
      have hInv : ∀ x, σ (σ x) = x := fun x => by dsimp only [σ]; rw [finToPair_pairToFin hd, G.rot_invol, pairToFin_finToPair hd]
      have hEq := listIntSum_finRange_invol σ hInv (fun x => if (finToPair hd x).1 == v then (1 : Int) else 0)
      have hL : listIntSum (fun x : Fin (N * d) => if (finToPair hd (σ x)).1 == v then (1 : Int) else 0) (List.finRange (N * d)) =
                listIntSum (fun x : Fin (N * d) => if (G.rot (finToPair hd x)).1 == v then (1 : Int) else 0) (List.finRange (N * d)) :=
        listIntSum_congr _ _ _ (fun x _ => by dsimp only [σ]; rw [finToPair_pairToFin hd])
      rw [← hL, hEq, hCnt1]
    have hNonneg : 0 ≤ listIntSum (fun x : Fin (N * d) => if ((finToPair hd x).1 == v) && ((G.rot (finToPair hd x)).1 == v) then (1 : Int) else 0) (List.finRange (N * d)) :=
      listIntSum_nonneg _ _ (fun x _ => by cases ((finToPair hd x).1 == v) && ((G.rot (finToPair hd x)).1 == v) <;> omega)
    omega
  omega

/-- **EXACT PURE-`Int` RAYLEIGH CUT-SIZE LOWER BOUND (`rotGraphToMod3_cutSize_lower`):**
    If `G : RotGraph N d` satisfies `L2NormBound G 1 2` (`λ(G) ≤ 1/2`), then for EVERY
    vertex subset `S : BitVecN N`:
      **`d * maskWeight S * (N - maskWeight S) ≤ 2 * N * cutSize3 (rotGraphToMod3 G) S`**!! -/
theorem rotGraphToMod3_cutSize_lower {N d : Nat} (G : RotGraph N d) (hd : 0 < d)
    (hG : L2NormBound G 1 2) (S : BitVecN N) :
    d * maskWeight S * (N - maskWeight S) ≤ 2 * N * cutSize3 (rotGraphToMod3 G) S := by
  let w := maskWeight S
  have hwLe : w ≤ N := by
    have := maskWeight_add_compl S; omega
  let f : Fin N → Int := fun u => if S u then ((N - w : Nat) : Int) else -((w : Nat) : Int)
  have hCntT : countBool (fun u : Fin N => S u) (List.finRange N) = w :=
    (maskWeight_eq_countBool_finRange S).symm
  have hCntF : countBool (fun u : Fin N => !(S u)) (List.finRange N) = N - w := by
    have hAdd := countBool_add_compl (fun _ : Fin N => true) S (List.finRange N)
    have hAll : countBool (fun _ : Fin N => true) (List.finRange N) = N := by
      rw [countBool_eq_listSum]; change listSum (fun _ : Fin N => 1) (List.finRange N) = N
      rw [listSum_const, List.length_finRange, Nat.mul_one]
    have h1 : countBool (fun x : Fin N => true && S x) (List.finRange N) = w := hCntT
    have h2 : countBool (fun x : Fin N => true && !S x) (List.finRange N) =
              countBool (fun u : Fin N => !(S u)) (List.finRange N) := rfl
    rw [h1, h2, hAll] at hAdd; omega
  have hSumF : sumInt f = 0 := by
    unfold sumInt f
    have hSplit : listIntSum (fun u : Fin N => if S u then ((N - w : Nat) : Int) else -((w : Nat) : Int)) (List.finRange N) =
                  listIntSum (fun u : Fin N => if S u then ((N - w : Nat) : Int) else 0) (List.finRange N) +
                  listIntSum (fun u : Fin N => if !(S u) then -((w : Nat) : Int) else 0) (List.finRange N) := by
      rw [← listIntSum_add]; exact listIntSum_congr _ _ _ (fun u _ => by cases S u <;> simp)
    have hT : listIntSum (fun u : Fin N => if S u then ((N - w : Nat) : Int) else 0) (List.finRange N) =
              (w : Int) * ((N - w : Nat) : Int) := by
      have h1 : listIntSum (fun u : Fin N => if S u then ((N - w : Nat) : Int) else 0) (List.finRange N) =
                (listSum (fun u : Fin N => if S u then N - w else 0) (List.finRange N) : Int) := by
        rw [← listIntSum_natCast]; exact listIntSum_congr _ _ _ (fun u _ => by cases S u <;> rfl)
      rw [h1, listSum_ite_const, hCntT, Int.natCast_mul]
    have hF : listIntSum (fun u : Fin N => if !(S u) then -((w : Nat) : Int) else 0) (List.finRange N) =
              -((N - w : Nat) : Int) * (w : Int) := by
      have h1 : listIntSum (fun u : Fin N => if !(S u) then -((w : Nat) : Int) else 0) (List.finRange N) =
                -(listSum (fun u : Fin N => if !(S u) then w else 0) (List.finRange N) : Int) := by
        rw [← listIntSum_natCast, ← listIntSum_neg]
        exact listIntSum_congr _ _ _ (fun u _ => by cases S u <;> simp)
      rw [h1, listSum_ite_const, hCntF, Int.natCast_mul, Int.neg_mul]
    rw [hSplit, hT, hF, Int.neg_mul, Int.mul_comm ((N - w : Nat) : Int) (w : Int)]; omega
  have hNormF : normSqInt f = (N : Int) * ((w : Int) * ((N - w : Nat) : Int)) := by
    unfold normSqInt innerInt f
    have hSplit : listIntSum (fun u : Fin N =>
        (if S u then ((N - w : Nat) : Int) else -((w : Nat) : Int)) *
        (if S u then ((N - w : Nat) : Int) else -((w : Nat) : Int))) (List.finRange N) =
        (listSum (fun u : Fin N => if S u then (N - w) * (N - w) else 0) (List.finRange N) : Int) +
        (listSum (fun u : Fin N => if !(S u) then w * w else 0) (List.finRange N) : Int) := by
      rw [← listIntSum_natCast, ← listIntSum_natCast, ← listIntSum_add]
      refine listIntSum_congr _ _ _ (fun u _ => ?_)
      cases S u <;> simp [Int.natCast_mul, Int.neg_mul_neg]
    rw [hSplit, listSum_ite_const, listSum_ite_const, hCntT, hCntF]
    have hNat : w * ((N - w) * (N - w)) + (N - w) * (w * w) = N * (w * (N - w)) := by
      calc w * ((N - w) * (N - w)) + (N - w) * (w * w)
          = (N - w) * (w * (N - w)) + w * (w * (N - w)) := by ac_rfl
        _ = ((N - w) + w) * (w * (N - w)) := by rw [← Nat.add_mul]
        _ = N * (w * (N - w)) := by rw [show (N - w) + w = N by omega]
    rw [← Int.natCast_add, hNat, Int.natCast_mul, Int.natCast_mul]
  -- Exact Laplacian identity: 2 * ⟨f, d*f - A f⟩ = ∑_{u, e} (f u - f v)^2 = 2 * cutSize3 * N^2!
  have hLap : 2 * ((d : Int) * normSqInt f - innerInt f (adjOp G f)) =
      2 * ((cutSize3 (rotGraphToMod3 G) S : Int) * ((N : Int) * (N : Int))) := by
    have hQuad : listIntSum (fun x : Fin (N * d) =>
        (f (finToPair hd x).1 - f (G.rot (finToPair hd x)).1) *
        (f (finToPair hd x).1 - f (G.rot (finToPair hd x)).1)) (List.finRange (N * d)) =
        2 * ((d : Int) * normSqInt f - innerInt f (adjOp G f)) := by
      have hExp : ∀ x : Fin (N * d),
          (f (finToPair hd x).1 - f (G.rot (finToPair hd x)).1) *
          (f (finToPair hd x).1 - f (G.rot (finToPair hd x)).1) =
          (f (finToPair hd x).1 * f (finToPair hd x).1 + f (G.rot (finToPair hd x)).1 * f (G.rot (finToPair hd x)).1) -
          2 * (f (finToPair hd x).1 * f (G.rot (finToPair hd x)).1) := by
        intro x; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f (G.rot (finToPair hd x)).1)]; omega
      rw [listIntSum_congr _ _ _ (fun x _ => hExp x), listIntSum_sub, listIntSum_add, listIntSum_mul_left]
      have hS1 : listIntSum (fun x : Fin (N * d) => f (finToPair hd x).1 * f (finToPair hd x).1) (List.finRange (N * d)) =
                 (d : Int) * normSqInt f := by
        rw [listIntSum_finRange_mul N d]; unfold normSqInt innerInt; rw [← listIntSum_mul_left]
        refine listIntSum_congr _ _ _ (fun u _ => ?_)
        have h1 := listIntSum_congr (fun e : Fin d => f (finToPair hd (pairToFin (u, e))).1 * f (finToPair hd (pairToFin (u, e))).1)
          (fun _ => f u * f u) (List.finRange d) (fun e _ => by rw [finToPair_pairToFin hd])
        rw [h1, listIntSum_const, List.length_finRange]
      have hS2 : listIntSum (fun x : Fin (N * d) => f (G.rot (finToPair hd x)).1 * f (G.rot (finToPair hd x)).1) (List.finRange (N * d)) =
                 (d : Int) * normSqInt f := by
        let σ : Fin (N * d) → Fin (N * d) := fun x => pairToFin (G.rot (finToPair hd x))
        have hInv : ∀ x, σ (σ x) = x := fun x => by dsimp only [σ]; rw [finToPair_pairToFin hd, G.rot_invol, pairToFin_finToPair hd]
        have hEq := listIntSum_finRange_invol σ hInv (fun x => f (finToPair hd x).1 * f (finToPair hd x).1)
        rw [← hS1, ← hEq]
        refine listIntSum_congr _ _ _ (fun x _ => by dsimp only [σ]; rw [finToPair_pairToFin hd])
      have hS3 : listIntSum (fun x : Fin (N * d) => f (finToPair hd x).1 * f (G.rot (finToPair hd x)).1) (List.finRange (N * d)) =
                 innerInt f (adjOp G f) := by
        rw [listIntSum_finRange_mul N d]; unfold innerInt adjOp
        refine listIntSum_congr _ _ _ (fun u _ => ?_)
        rw [← listIntSum_mul_left]
        refine listIntSum_congr _ _ _ (fun e _ => by rw [finToPair_pairToFin hd])
      rw [hS1, hS2, hS3]; omega
    rw [← hQuad]
    have hDiffSq : ∀ u v : Fin N,
        (f u - f v) * (f u - f v) = if xor (S u) (S v) then (N : Int) * (N : Int) else 0 := by
      intro u v; dsimp only [f]
      cases S u <;> cases S v <;> simp
      · have h1 : -((w : Nat) : Int) - ((N - w : Nat) : Int) = -(N : Int) := by omega
        rw [h1, Int.neg_mul_neg]
      · have h1 : ((N - w : Nat) : Int) + (w : Int) = (N : Int) := by omega
        rw [h1]
    rw [listIntSum_congr _ _ _ (fun x _ => hDiffSq _ _), listIntSum_finRange_mul N d]
    have hStep : listIntSum (fun u : Fin N =>
        listIntSum (fun e : Fin d => if xor (S (finToPair hd (pairToFin (u, e))).1) (S (G.rot (finToPair hd (pairToFin (u, e)))).1)
          then (N : Int) * (N : Int) else 0) (List.finRange d)) (List.finRange N) =
        (listSum (fun u : Fin N => countBool (fun e : Fin d => xor (S u) (S (G.rot (u, e)).1)) (List.finRange d)) (List.finRange N) : Int) *
        ((N : Int) * (N : Int)) := by
      rw [← listIntSum_natCast, ← listIntSum_mul_right]
      refine listIntSum_congr _ _ _ (fun u _ => ?_)
      rw [countBool_eq_listSum, ← listIntSum_natCast, ← listIntSum_mul_right]
      refine listIntSum_congr _ _ _ (fun e _ => ?_)
      rw [finToPair_pairToFin hd]; cases xor (S u) (S (G.rot (u, e)).1) <;> simp
    rw [hStep]
    have hDbl := rotGraphEdges_double_count G hd (fun a b => xor (S a) (S b))
      (fun a b => by cases S a <;> cases S b <;> rfl) (fun a => by cases S a <;> rfl)
    have hCutEq : cutSize3 (rotGraphToMod3 G) S = countBool (fun p => xor (S p.1) (S (G.rot p).1)) (rotGraphEdges G) := by
      unfold cutSize3 rotGraphToMod3; dsimp only
      exact countBool_finRange_get (rotGraphEdges G) (fun p => xor (S p.1) (S (G.rot p).1))
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [← hDbl, ← hCutEq, Int.natCast_mul, h2]; ac_rfl
  -- From L2NormBound G 1 2 + Cauchy-Schwarz: 2 * innerInt f (adjOp G f) <= d * normSqInt f
  have hRay : 2 * innerInt f (adjOp G f) ≤ (d : Int) * normSqInt f := by
    have hCS := innerInt_sq_le f (adjOp G f)
    have hL2 := hG f hSumF
    have h4 : ((2 : Nat) : Int) * ((2 : Nat) : Int) = 4 := rfl
    have h1d : ((1 * d : Nat) : Int) = (d : Int) := by rw [Nat.one_mul]
    rw [h4, h1d] at hL2
    have hSq : (2 * innerInt f (adjOp G f)) * (2 * innerInt f (adjOp G f)) ≤
               ((d : Int) * normSqInt f) * ((d : Int) * normSqInt f) := by
      have hL : (2 * innerInt f (adjOp G f)) * (2 * innerInt f (adjOp G f)) =
                4 * (innerInt f (adjOp G f) * innerInt f (adjOp G f)) := by
        calc (2 * innerInt f (adjOp G f)) * (2 * innerInt f (adjOp G f))
            = (2 * 2) * (innerInt f (adjOp G f) * innerInt f (adjOp G f)) := by ac_rfl
          _ = 4 * (innerInt f (adjOp G f) * innerInt f (adjOp G f)) := rfl
      have hM1 := Int.mul_le_mul_of_nonneg_left hCS (by omega : (0 : Int) ≤ 4)
      have hM2 := Int.mul_le_mul_of_nonneg_left hL2 (normSqInt_nonneg f)
      have hAC1 : 4 * (normSqInt f * normSqInt (adjOp G f)) = normSqInt f * (4 * normSqInt (adjOp G f)) := by ac_rfl
      have hAC2 : normSqInt f * ((d : Int) * (d : Int) * normSqInt f) =
                  ((d : Int) * normSqInt f) * ((d : Int) * normSqInt f) := by ac_rfl
      rw [hL]; rw [hAC1] at hM1; rw [hAC2] at hM2
      exact Int.le_trans hM1 hM2
    by_cases hle : 2 * innerInt f (adjOp G f) ≤ (d : Int) * normSqInt f
    · exact hle
    · exfalso
      have hNonnegR : 0 ≤ (d : Int) * normSqInt f := Int.mul_nonneg (Int.natCast_nonneg d) (normSqInt_nonneg f)
      have hGt : (d : Int) * normSqInt f < 2 * innerInt f (adjOp G f) := by omega
      have hDiffPos : 0 < (2 * innerInt f (adjOp G f) - (d : Int) * normSqInt f) := by omega
      have hSumPos : 0 < (2 * innerInt f (adjOp G f) + (d : Int) * normSqInt f) := by omega
      have hProd : 0 < (2 * innerInt f (adjOp G f) - (d : Int) * normSqInt f) *
                       (2 * innerInt f (adjOp G f) + (d : Int) * normSqInt f) := Int.mul_pos hDiffPos hSumPos
      have hId : (2 * innerInt f (adjOp G f) - (d : Int) * normSqInt f) *
                 (2 * innerInt f (adjOp G f) + (d : Int) * normSqInt f) =
                 (2 * innerInt f (adjOp G f)) * (2 * innerInt f (adjOp G f)) -
                 ((d : Int) * normSqInt f) * ((d : Int) * normSqInt f) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm ((d : Int) * normSqInt f)]; omega
      omega
  -- Combine hLap + hRay: d * normSqInt f <= 2 * cutSize3 * N^2
  have hCombine : (d : Int) * normSqInt f ≤ 2 * ((cutSize3 (rotGraphToMod3 G) S : Int) * ((N : Int) * (N : Int))) := by
    omega
  rw [hNormF] at hCombine
  by_cases hN0 : N = 0
  · subst hN0; have hw0 : w = 0 := by omega
    change d * w * (0 - w) ≤ _; rw [hw0]; simp
  · have hNPos : (0 : Int) < (N : Int) := by omega
    have hFact : (N : Int) * (((d * w * (N - w) : Nat) : Int)) ≤
                 (N : Int) * (((2 * N * cutSize3 (rotGraphToMod3 G) S : Nat) : Int)) := by
      have hL : (N : Int) * (((d * w * (N - w) : Nat) : Int)) =
                (d : Int) * ((N : Int) * ((w : Int) * ((N - w : Nat) : Int))) := by
        rw [Int.natCast_mul, Int.natCast_mul]; ac_rfl
      have hR : (N : Int) * (((2 * N * cutSize3 (rotGraphToMod3 G) S : Nat) : Int)) =
                2 * ((cutSize3 (rotGraphToMod3 G) S : Int) * ((N : Int) * (N : Int))) := by
        have h2 : ((2 : Nat) : Int) = 2 := rfl
        rw [Int.natCast_mul, Int.natCast_mul, h2]; ac_rfl
      rw [hL, hR]; exact hCombine
    have hCancel := Int.le_of_mul_le_mul_left hFact hNPos
    dsimp only [w] at hCancel; omega

/-- Small-set expansion `BoundaryExpander` directly from `L2NormBound G 1 2` when `4 ∣ N` and `32 ∣ d`! -/
theorem rotGraphToMod3_boundaryExpander {N d : Nat} (G : RotGraph N d) (hd : 0 < d)
    (hG : L2NormBound G 1 2) (hN8 : 8 ≤ N) (hDiv4 : N % 4 = 0) (hDiv32 : d % 32 = 0) :
    BoundaryExpander (rotGraphToMod3 G) (N / 4) ((3 * (d / 32)) * N) := by
  intro S hLo hHi
  have hCut := rotGraphToMod3_cutSize_lower G hd hG S
  let K := N / 4
  have hN4K : N = 4 * K := by dsimp only [K]; omega
  let w := maskWeight S
  have h1 : K < w := hLo
  have h2 : w ≤ 2 * K := hHi
  -- w * (4 K - w) - 3 K^2 = (w - K) * (3 K - w) >= 1
  have hQuad : 3 * (K * K) < w * (N - w) := by
    have hDiff : w * (N - w) = 3 * (K * K) + (w - K) * (3 * K - w) := by
      have hA : w = K + (w - K) := by omega
      have hB : N - w = (3 * K - w) + K := by omega
      have hC : 3 * K = (3 * K - w) + w := by omega
      calc w * (N - w)
          = (K + (w - K)) * ((3 * K - w) + K) := by rw [← hA, ← hB]
        _ = K * (3 * K - w) + K * K + ((w - K) * (3 * K - w) + (w - K) * K) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        _ = K * ((3 * K - w) + (K + (w - K))) + (w - K) * (3 * K - w) := by
            rw [Nat.mul_comm (w - K) K, Nat.mul_add, Nat.mul_add]; omega
        _ = K * (3 * K) + (w - K) * (3 * K - w) := by rw [← hA, ← hC]
        _ = 3 * (K * K) + (w - K) * (3 * K - w) := by ac_rfl
    have hPos : 1 * 1 ≤ (w - K) * (3 * K - w) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hMulD : d * (3 * (K * K)) < d * (w * (N - w)) := Nat.mul_lt_mul_of_pos_left hQuad hd
  have hLHS : d * (3 * (K * K)) = 2 * N * ((3 * (d / 32)) * N) := by
    have hd32 : d = 32 * (d / 32) := by omega
    have h32 : 32 = 2 * 4 * 4 := rfl
    calc d * (3 * (K * K))
        = 32 * (d / 32) * (3 * (K * K)) := by rw [← hd32]
      _ = 2 * 4 * 4 * (d / 32) * (3 * (K * K)) := by rw [h32]
      _ = 2 * (4 * K) * ((3 * (d / 32)) * (4 * K)) := by ac_rfl
      _ = 2 * N * ((3 * (d / 32)) * N) := by rw [← hN4K]
  have hAssoc : d * w * (N - w) = d * (w * (N - w)) := by ac_rfl
  rw [hLHS] at hMulD; rw [hAssoc] at hCut
  have hStrict : 2 * N * ((3 * (d / 32)) * N) < 2 * N * cutSize3 (rotGraphToMod3 G) S :=
    Nat.lt_of_lt_of_le hMulD hCut
  exact Nat.lt_of_mul_lt_mul_left hStrict

/-- Total non-loop edge lower bound directly from singleton cuts: `d * (N - 1) ≤ 4 * mE`! -/
theorem rotGraphToMod3_edgeCount_lower {N d : Nat} (G : RotGraph N d) (hd : 0 < d)
    (hG : L2NormBound G 1 2) (hN : 1 ≤ N) :
    d * (N - 1) ≤ 4 * (rotGraphEdges G).length := by
  -- Every vertex v has 2 * N * vertexDeg3 v >= d * (N - 1)
  have hDegLow : ∀ v : Fin N, d * (N - 1) ≤ 2 * N * vertexDeg3 (rotGraphToMod3 G) v := by
    intro v
    let S : BitVecN N := fun u => u == v
    have hWt : maskWeight S = 1 := by
      rw [maskWeight_eq_countBool_finRange]
      have hS : (fun u : Fin N => u == v) = (fun u => v == u) := by
        funext u; cases h1 : (u == v) with | true => rw [eq_of_beq h1]; simp | false => cases h2 : (v == u) with | false => rfl | true => rw [eq_of_beq h2] at h1; simp at h1
      dsimp only [S]; rw [hS]; exact countBool_finRange_eq_one N v
    have hCutEq : cutSize3 (rotGraphToMod3 G) S = vertexDeg3 (rotGraphToMod3 G) v := by
      unfold cutSize3 vertexDeg3 isInc3
      refine countBool_eq_of_iff _ _ (List.finRange (rotGraphEdges G).length) (fun idx _ => ?_)
      have hNe := (rotGraphToMod3 G).no_loop idx
      dsimp only [S]
      by_cases hs : (rotGraphToMod3 G).src idx = v
      · have hdn : (rotGraphToMod3 G).dst idx ≠ v := fun h => hNe (hs.trans h.symm)
        have hbd : ((rotGraphToMod3 G).dst idx == v) = false := by
          cases hb : ((rotGraphToMod3 G).dst idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hdn
        simp [hs, hbd]
      · have hbs : ((rotGraphToMod3 G).src idx == v) = false := by
          cases hb : ((rotGraphToMod3 G).src idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hs
        by_cases hd' : (rotGraphToMod3 G).dst idx = v
        · simp [hbs, hd']
        · have hbd : ((rotGraphToMod3 G).dst idx == v) = false := by
            cases hb : ((rotGraphToMod3 G).dst idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hd'
          simp [hbs, hbd]
    have hC := rotGraphToMod3_cutSize_lower G hd hG S
    rw [hWt, Nat.mul_one, hCutEq] at hC; exact hC
  -- Handshaking: ∑_v vertexDeg3 v = 2 * mE
  have hHand : listSum (fun v : Fin N => vertexDeg3 (rotGraphToMod3 G) v) (List.finRange N) =
               2 * (rotGraphEdges G).length := by
    unfold vertexDeg3
    have h1 : listSum (fun v : Fin N => countBool (isInc3 (rotGraphToMod3 G) v) (List.finRange (rotGraphEdges G).length)) (List.finRange N) =
              listSum (fun idx : Fin (rotGraphEdges G).length =>
                countBool (fun v : Fin N => isInc3 (rotGraphToMod3 G) v idx) (List.finRange N)) (List.finRange (rotGraphEdges G).length) := by
      have hCongr : ∀ {α : Type} (f g : α → Nat) (xs : List α), (∀ x ∈ xs, f x = g x) → listSum f xs = listSum g xs := by
        intro α f g xs h; induction xs with | nil => rfl | cons a tl ih => simp [listSum, h a (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
      rw [hCongr _ _ _ (fun v _ => countBool_eq_listSum _ _), listSum_swap]
      refine hCongr _ _ _ (fun idx _ => (countBool_eq_listSum _ _).symm)
    rw [h1]
    have hTwo : ∀ idx : Fin (rotGraphEdges G).length,
        countBool (fun v : Fin N => isInc3 (rotGraphToMod3 G) v idx) (List.finRange N) = 2 := by
      intro idx
      have hNe := (rotGraphToMod3 G).no_loop idx
      have hAdd : ∀ xs : List (Fin N),
          countBool (fun v => ((rotGraphToMod3 G).src idx == v) || ((rotGraphToMod3 G).dst idx == v)) xs =
          countBool (fun v => (rotGraphToMod3 G).src idx == v) xs +
          countBool (fun v => (rotGraphToMod3 G).dst idx == v) xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons v rest ih =>
          simp only [countBool, ih]
          by_cases hs : (rotGraphToMod3 G).src idx = v
          · have hdn : (rotGraphToMod3 G).dst idx ≠ v := fun h => hNe (hs.trans h.symm)
            have hbd : ((rotGraphToMod3 G).dst idx == v) = false := by
              cases hb : ((rotGraphToMod3 G).dst idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hdn
            simp [hs, hbd]; omega
          · have hbs : ((rotGraphToMod3 G).src idx == v) = false := by
              cases hb : ((rotGraphToMod3 G).src idx == v) with | false => rfl | true => exact absurd (eq_of_beq hb) hs
            simp only [hbs, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
      unfold isInc3; rw [hAdd, countBool_finRange_eq_one, countBool_finRange_eq_one]
    have hCongr : ∀ (f g : Fin (rotGraphEdges G).length → Nat) (xs : List (Fin (rotGraphEdges G).length)),
        (∀ x ∈ xs, f x = g x) → listSum f xs = listSum g xs := by
      intro f g xs h; induction xs with | nil => rfl | cons a tl ih => simp [listSum, h a (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
    rw [hCongr _ _ _ (fun idx _ => hTwo idx), listSum_const, List.length_finRange]; omega
  -- Sum hDegLow over all v : Fin N
  have hSumLow : N * (d * (N - 1)) ≤ 2 * N * (2 * (rotGraphEdges G).length) := by
    have h1 := listSum_le_of_pointwise (fun _ : Fin N => d * (N - 1))
      (fun v : Fin N => 2 * N * vertexDeg3 (rotGraphToMod3 G) v) (List.finRange N) (fun v _ => hDegLow v)
    rw [listSum_const, List.length_finRange, listSum_mul_left, hHand] at h1; exact h1
  have hFact : N * (d * (N - 1)) ≤ N * (4 * (rotGraphEdges G).length) := by
    have hR : 2 * N * (2 * (rotGraphEdges G).length) = N * (4 * (rotGraphEdges G).length) := by ac_rfl
    rwa [hR] at hSumLow
  exact Nat.le_of_mul_le_mul_left hFact (by omega)

theorem rotGraphToMod3_edgeCount_upper {N d : Nat} (G : RotGraph N d) (hd : 0 < d) :
    2 * (rotGraphEdges G).length ≤ N * d := by
  have hDbl := rotGraphEdges_double_count G hd (fun a b => !(a == b))
    (fun a b => by
      cases h1 : (a == b) with
      | true => rw [eq_of_beq h1]; simp
      | false => cases h2 : (b == a) with | false => rfl | true => rw [eq_of_beq h2, beq_self_eq_true] at h1; cases h1)
    (fun a => by simp)
  have hAllTrue : countBool (fun p => !(p.1 == (G.rot p).1)) (rotGraphEdges G) = (rotGraphEdges G).length := by
    have hAux : ∀ xs : List (Fin N × Fin d), (∀ p ∈ xs, p.1 ≠ (G.rot p).1) →
        countBool (fun p => !(p.1 == (G.rot p).1)) xs = xs.length := by
      intro xs hne; induction xs with
      | nil => rfl
      | cons p rest ih =>
        have hp := hne p (List.Mem.head _)
        have hbf : (p.1 == (G.rot p).1) = false := by
          cases hb : (p.1 == (G.rot p).1) with | false => rfl | true => exact absurd (eq_of_beq hb) hp
        simp [countBool, hbf, ih (fun q hq => hne q (List.Mem.tail _ hq))]; omega
    refine hAux (rotGraphEdges G) (fun p hp => ?_)
    unfold rotGraphEdges at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨u, _, e, ⟨_, hlt⟩, rfl⟩
    intro hEq; dsimp only at hEq
    have hVal : u.val = (G.rot (u, e)).1.val := congrArg Fin.val hEq
    omega
  rw [hAllTrue] at hDbl
  have hLe : listSum (fun u : Fin N => countBool (fun e : Fin d => !(u == (G.rot (u, e)).1)) (List.finRange d)) (List.finRange N) ≤ N * d := by
    have h1 := listSum_le_of_pointwise
      (fun u : Fin N => countBool (fun e : Fin d => !(u == (G.rot (u, e)).1)) (List.finRange d))
      (fun _ : Fin N => d) (List.finRange N) (fun u _ => by
        have hLeD : ∀ {α : Type} (q : α → Bool) (xs : List α), countBool q xs ≤ xs.length := by
          intro α q xs; induction xs with | nil => exact Nat.le_refl 0 | cons x tl ih => simp only [countBool, List.length_cons]; cases q x <;> simp <;> omega
        have := hLeD (fun e : Fin d => !(u == (G.rot (u, e)).1)) (List.finRange d)
        rwa [List.length_finRange] at this)
    rw [listSum_const, List.length_finRange] at h1; exact h1
  omega

/-- **CONSTRUCTIVE SPANNING TREE EXISTENCE (`exists_spanning_tree_of_cut_pos`):**
    Every finite graph `G : Mod3DirGraph nV mE` (`1 ≤ nV`) with positive cuts contains an explicit
    spanning tree `T : Fin mE → Bool` with `SubgraphConnected G T`, EXACTLY `nV - 1` tree edges,
    and EXACTLY `mE - (nV - 1)` chord edges! -/
theorem exists_spanning_tree_of_cut_pos {nV mE : Nat} (G : Mod3DirGraph nV mE) (hN : 1 ≤ nV)
    (hCutPos : ∀ S : BitVecN nV, 0 < maskWeight S → maskWeight S < nV → 0 < cutSize3 G S) :
    ∃ T : Fin mE → Bool,
      SubgraphConnected G T ∧
      ((List.finRange mE).filter (fun e => !(T e))).length = mE - (nV - 1) := by
  have hStep : ∀ (r : Nat) (R : BitVecN nV) (T : Fin mE → Bool),
      maskWeight R + r = nV →
      0 < maskWeight R →
      countBool T (List.finRange mE) + 1 = maskWeight R →
      (∀ e : Fin mE, T e = true → R (G.src e) = true ∧ R (G.dst e) = true) →
      (∀ u : Exp3 nV, (∀ e, T e = true → u (G.src e) = u (G.dst e)) →
        ∀ x y : Fin nV, R x = true → R y = true → u x = u y) →
      ∃ T' : Fin mE → Bool,
        SubgraphConnected G T' ∧ countBool T' (List.finRange mE) = nV - 1 := by
    intro r; induction r with
    | zero =>
      intro R T hSum _ hTCnt _ hConnR
      have hAllR : ∀ x : Fin nV, R x = true := by
        intro x
        cases hRx : R x with
        | true => rfl
        | false =>
          exfalso
          have hAdd := countBool_add_compl (fun _ : Fin nV => true) R (List.finRange nV)
          have hAll : countBool (fun _ : Fin nV => true) (List.finRange nV) = nV := by
            rw [countBool_eq_listSum]; change listSum (fun _ : Fin nV => 1) (List.finRange nV) = nV
            rw [listSum_const, List.length_finRange, Nat.mul_one]
          have hPosF : 0 < countBool (fun v : Fin nV => true && !(R v)) (List.finRange nV) :=
            countBool_pos_of_mem _ _ x (List.mem_finRange x) (by simp [hRx])
          have h1 : countBool (fun v : Fin nV => true && R v) (List.finRange nV) = maskWeight R :=
            (maskWeight_eq_countBool_finRange R).symm
          rw [h1, hAll] at hAdd; omega
      exact ⟨T, fun u hu x y => hConnR u hu x y (hAllR x) (hAllR y), by omega⟩
    | succ r ih =>
      intro R T hSum hPosR hTCnt hTInR hConnR
      have hCut := hCutPos R hPosR (by omega)
      have hExEdge : ∃ e0 : Fin mE, xor (R (G.src e0)) (R (G.dst e0)) = true := by
        apply Classical.byContradiction; intro hNo
        have h0 : cutSize3 G R = 0 := by
          unfold cutSize3; rw [countBool_eq_zero_iff]; intro e _
          cases hX : xor (R (G.src e)) (R (G.dst e)) with
          | false => rfl
          | true => exact absurd ⟨e, hX⟩ hNo
        omega
      rcases hExEdge with ⟨e0, he0⟩
      have hTe0False : T e0 = false := by
        cases hTe0 : T e0 with
        | false => rfl
        | true =>
          have ⟨hS, hD⟩ := hTInR e0 hTe0
          rw [hS, hD] at he0; cases he0
      let vNew : Fin nV := if R (G.src e0) then G.dst e0 else G.src e0
      let vOld : Fin nV := if R (G.src e0) then G.src e0 else G.dst e0
      have hvOldT : R vOld = true := by
        dsimp only [vOld]; cases hS : R (G.src e0) with
        | true => simp [hS]
        | false => rw [hS] at he0; cases hD : R (G.dst e0) with | true => simp [hD] | false => rw [hD] at he0; cases he0
      have hvNewF : R vNew = false := by
        dsimp only [vNew]; cases hS : R (G.src e0) with
        | false => simp [hS]
        | true => rw [hS] at he0; cases hD : R (G.dst e0) with | false => simp [hD] | true => rw [hD] at he0; cases he0
      let R' : BitVecN nV := setBit R vNew true
      let T' : Fin mE → Bool := setBit T e0 true
      have hCountSetTrue : ∀ {k : Nat} (f : BitVecN k) (i : Fin k), f i = false →
          countBool (setBit f i true) (List.finRange k) = countBool f (List.finRange k) + 1 := by
        intro k f i hfi
        have hAux : ∀ xs : List (Fin k), xs.Nodup →
            countBool (setBit f i true) xs = countBool f xs + (if i ∈ xs then 1 else 0) := by
          intro xs hnd; induction xs with
          | nil => simp [countBool]
          | cons a rest iht =>
            rw [List.nodup_cons] at hnd; simp only [countBool, List.mem_cons]
            by_cases hai : a = i
            · subst hai; rw [setBit_self, hfi, iht hnd.2]; simp [hnd.1]; omega
            · have hne : i ≠ a := Ne.symm hai
              rw [setBit_ne _ _ _ _ hai, iht hnd.2]; simp [hne]; omega
        rw [hAux (List.finRange k) (List.nodup_finRange k)]; simp [List.mem_finRange i]
      have hWtR' : maskWeight R' = maskWeight R + 1 := by
        rw [maskWeight_eq_countBool_finRange, maskWeight_eq_countBool_finRange]
        exact hCountSetTrue R vNew hvNewF
      have hCntT' : countBool T' (List.finRange mE) = countBool T (List.finRange mE) + 1 :=
        hCountSetTrue T e0 hTe0False
      have hT'InR' : ∀ e : Fin mE, T' e = true → R' (G.src e) = true ∧ R' (G.dst e) = true := by
        intro e he
        by_cases hee : e = e0
        · subst hee
          dsimp only [R', vNew]
          cases hS : R (G.src e) with
          | true =>
            simp only [↓reduceIte]
            refine ⟨?_, setBit_self R (G.dst e) true⟩
            by_cases hEq : G.src e = G.dst e
            · exact absurd hEq (G.no_loop e)
            · rw [setBit_ne _ _ _ _ hEq, hS]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hD : R (G.dst e) = true := by
              rw [hS] at he0; cases hd' : R (G.dst e) with | true => rfl | false => rw [hd'] at he0; cases he0
            refine ⟨setBit_self R (G.src e) true, ?_⟩
            by_cases hEq : G.dst e = G.src e
            · exact absurd hEq.symm (G.no_loop e)
            · rw [setBit_ne _ _ _ _ hEq, hD]
        · dsimp only [T'] at he; rw [setBit_ne _ _ _ _ hee] at he
          have ⟨hS, hD⟩ := hTInR e he
          dsimp only [R']
          refine ⟨?_, ?_⟩
          · by_cases h1 : G.src e = vNew
            · rw [h1, setBit_self]
            · rw [setBit_ne _ _ _ _ h1, hS]
          · by_cases h2 : G.dst e = vNew
            · rw [h2, setBit_self]
            · rw [setBit_ne _ _ _ _ h2, hD]
      have hConnR' : ∀ u : Exp3 nV, (∀ e, T' e = true → u (G.src e) = u (G.dst e)) →
          ∀ x y : Fin nV, R' x = true → R' y = true → u x = u y := by
        intro u hu
        have huT : ∀ e, T e = true → u (G.src e) = u (G.dst e) := fun e he => by
          apply hu e; dsimp only [T']
          by_cases hee : e = e0
          · rw [hee, setBit_self]
          · rw [setBit_ne _ _ _ _ hee, he]
        have huNewOld : u vNew = u vOld := by
          have he0Eq := hu e0 (by dsimp only [T']; exact setBit_self T e0 true)
          dsimp only [vNew, vOld]
          cases R (G.src e0) <;> simp [he0Eq]
        have hToOld : ∀ x : Fin nV, R' x = true → u x = u vOld := by
          intro x hx
          by_cases hxn : x = vNew
          · rw [hxn, huNewOld]
          · dsimp only [R'] at hx; rw [setBit_ne _ _ _ _ hxn] at hx
            exact hConnR u huT x vOld hx hvOldT
        intro x y hx hy; rw [hToOld x hx, hToOld y hy]
      exact ih R' T' (by omega) (by omega) (by omega) hT'InR' hConnR'
  let R0 : BitVecN nV := fun v => v == ⟨0, by omega⟩
  let T0 : Fin mE → Bool := fun _ => false
  have hWtR0 : maskWeight R0 = 1 := by
    rw [maskWeight_eq_countBool_finRange]
    have hS : (fun v : Fin nV => v == ⟨0, by omega⟩) = (fun v => ⟨0, by omega⟩ == v) := by
      funext v; cases h1 : (v == ⟨0, by omega⟩) with
      | true => rw [eq_of_beq h1]; simp
      | false => cases h2 : (⟨0, by omega⟩ == v) with | false => rfl | true => rw [eq_of_beq h2] at h1; simp at h1
    dsimp only [R0]; rw [hS]; exact countBool_finRange_eq_one nV ⟨0, by omega⟩
  have hCntT0 : countBool T0 (List.finRange mE) = 0 := by
    rw [countBool_eq_zero_iff]; intro _ _; rfl
  rcases hStep (nV - 1) R0 T0 (by omega) (by omega) (by omega)
    (fun _ h => by cases h)
    (fun u _ x y hx hy => by
      dsimp only [R0] at hx hy; rw [eq_of_beq hx, eq_of_beq hy]) with ⟨T, hConn, hTCnt⟩
  have hSplit := list_length_filter_add_not T (List.finRange mE)
  rw [List.length_finRange] at hSplit
  have hFiltEq : ((List.finRange mE).filter T).length = countBool T (List.finRange mE) := by
    have hAux : ∀ xs : List (Fin mE), (xs.filter T).length = countBool T xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons a rest ih => simp only [List.filter_cons, countBool]; cases T a <;> simp [ih] <;> omega
    exact hAux (List.finRange mE)
  exact ⟨T, hConn, by omega⟩

abbrev F32 := BitVecN 5

def f32Zero : F32 := zeroVec 5

def f32One : F32 := setBit (zeroVec 5) 0 true

def f32Add (a b : F32) : F32 := xorVec a b

/-- Multiplication by `t` modulo `t^5 + t^2 + 1` in `𝔽_2[t] / (t^5 + t^2 + 1)`. -/
def f32MulX (a : F32) : F32 := fun i =>
  match i.val with
  | 0 => a 4
  | 1 => a 0
  | 2 => xor (a 1) (a 4)
  | 3 => a 2
  | _ => a 3

def f32Mul (a b : F32) : F32 :=
  let b1 := f32MulX b
  let b2 := f32MulX b1
  let b3 := f32MulX b2
  let b4 := f32MulX b3
  f32Add (if a 0 then b else f32Zero)
    (f32Add (if a 1 then b1 else f32Zero)
      (f32Add (if a 2 then b2 else f32Zero)
        (f32Add (if a 3 then b3 else f32Zero)
                (if a 4 then b4 else f32Zero))))

def f32Pow (b : F32) : Nat → F32
  | 0 => f32One
  | k + 1 => f32Mul b (f32Pow b k)

def f32Basis (i : Fin 5) : F32 := setBit f32Zero i true

def f32Trace0 (a : F32) : Bool := a 0

/-- Exact `𝔽_2`-dual bijection `f32Dual`: `dotF2 w y = f32Trace0 (f32Mul (f32Dual w) y)`! -/
def f32Dual (w : F32) : F32 := fun i =>
  match i.val with
  | 0 => w 0
  | 1 => xor (w 1) (w 4)
  | 2 => w 3
  | 3 => w 2
  | _ => w 1

theorem f32Add_self (a : F32) : f32Add a a = f32Zero := xorVec_self a

theorem f32Add_zero_left (a : F32) : f32Add f32Zero a = a := xorVec_zero_left a

theorem f32Add_zero_right (a : F32) : f32Add a f32Zero = a := xorVec_zero_right a

theorem f32MulX_zero : f32MulX f32Zero = f32Zero := by
  funext i; rcases i with ⟨v, hv⟩
  match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl

theorem f32MulX_add (a b : F32) : f32MulX (f32Add a b) = f32Add (f32MulX a) (f32MulX b) := by
  funext i; rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => simp only [f32MulX, f32Add, xorVec]; cases a 1 <;> cases b 1 <;> cases a 4 <;> cases b 4 <;> rfl
  | 3 => rfl
  | 4 => rfl

theorem f32Mul_zero_left (b : F32) : f32Mul f32Zero b = f32Zero := by
  funext i; rfl

theorem f32Mul_zero_right (a : F32) : f32Mul a f32Zero = f32Zero := by
  unfold f32Mul; dsimp only
  rw [f32MulX_zero, f32MulX_zero, f32MulX_zero, f32MulX_zero]
  funext i
  have hApp : ∀ (p : Bool) (u v : F32), (if p = true then u else v) i = if p = true then u i else v i :=
    fun p u v => by cases p <;> rfl
  simp only [f32Add, xorVec, hApp, f32Zero, zeroVec]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl

theorem f32Mul_add_left (a b c : F32) :
    f32Mul (f32Add a b) c = f32Add (f32Mul a c) (f32Mul b c) := by
  unfold f32Mul; dsimp only
  funext i
  have hT : ∀ (p q : Bool) (u : F32),
      (if xor p q = true then u else f32Zero) i =
      xor ((if p = true then u else f32Zero) i) ((if q = true then u else f32Zero) i) :=
    fun p q u => by cases p <;> cases q <;> simp [f32Zero, zeroVec]
  change xor ((if xor (a 0) (b 0) = true then c else f32Zero) i)
           (xor ((if xor (a 1) (b 1) = true then f32MulX c else f32Zero) i)
             (xor ((if xor (a 2) (b 2) = true then f32MulX (f32MulX c) else f32Zero) i)
               (xor ((if xor (a 3) (b 3) = true then f32MulX (f32MulX (f32MulX c)) else f32Zero) i)
                    ((if xor (a 4) (b 4) = true then f32MulX (f32MulX (f32MulX (f32MulX c))) else f32Zero) i)))) =
         xor (xor ((if a 0 = true then c else f32Zero) i)
                (xor ((if a 1 = true then f32MulX c else f32Zero) i)
                  (xor ((if a 2 = true then f32MulX (f32MulX c) else f32Zero) i)
                    (xor ((if a 3 = true then f32MulX (f32MulX (f32MulX c)) else f32Zero) i)
                         ((if a 4 = true then f32MulX (f32MulX (f32MulX (f32MulX c))) else f32Zero) i)))))
             (xor ((if b 0 = true then c else f32Zero) i)
                (xor ((if b 1 = true then f32MulX c else f32Zero) i)
                  (xor ((if b 2 = true then f32MulX (f32MulX c) else f32Zero) i)
                    (xor ((if b 3 = true then f32MulX (f32MulX (f32MulX c)) else f32Zero) i)
                         ((if b 4 = true then f32MulX (f32MulX (f32MulX (f32MulX c))) else f32Zero) i)))))
  rw [hT, hT, hT, hT, hT]
  have hAC : ∀ x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Bool,
      xor (xor x0 y0) (xor (xor x1 y1) (xor (xor x2 y2) (xor (xor x3 y3) (xor x4 y4)))) =
      xor (xor x0 (xor x1 (xor x2 (xor x3 x4)))) (xor y0 (xor y1 (xor y2 (xor y3 y4)))) := by decide
  exact hAC _ _ _ _ _ _ _ _ _ _

theorem f32Mul_add_right (a b c : F32) :
    f32Mul a (f32Add b c) = f32Add (f32Mul a b) (f32Mul a c) := by
  unfold f32Mul; dsimp only
  rw [f32MulX_add, f32MulX_add, f32MulX_add, f32MulX_add]
  funext i
  have hApp : ∀ (p : Bool) (u v : F32), (if p = true then u else v) i = if p = true then u i else v i :=
    fun p u v => by cases p <;> rfl
  simp only [f32Add, xorVec, hApp, f32Zero, zeroVec]
  have hIf : ∀ (p x y : Bool), (if p = true then xor x y else false) =
      xor (if p = true then x else false) (if p = true then y else false) := by decide
  rw [hIf, hIf, hIf, hIf, hIf]
  have hAC : ∀ x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Bool,
      xor (xor x0 y0) (xor (xor x1 y1) (xor (xor x2 y2) (xor (xor x3 y3) (xor x4 y4)))) =
      xor (xor x0 (xor x1 (xor x2 (xor x3 x4)))) (xor y0 (xor y1 (xor y2 (xor y3 y4)))) := by decide
  exact hAC _ _ _ _ _ _ _ _ _ _

theorem f32_eq_basis_sum (a : F32) :
    a = f32Add (if a 0 then f32Basis 0 else f32Zero)
         (f32Add (if a 1 then f32Basis 1 else f32Zero)
          (f32Add (if a 2 then f32Basis 2 else f32Zero)
           (f32Add (if a 3 then f32Basis 3 else f32Zero)
                   (if a 4 then f32Basis 4 else f32Zero)))) := by
  funext i; rcases i with ⟨v, hv⟩
  match v with
  | 0 => change a 0 = _; cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl
  | 1 => change a 1 = _; cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl
  | 2 => change a 2 = _; cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl
  | 3 => change a 3 = _; cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl
  | 4 => change a 4 = _; cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl

theorem f32Mul_basis_comm (i j : Fin 5) :
    f32Mul (f32Basis i) (f32Basis j) = f32Mul (f32Basis j) (f32Basis i) := by
  rw [← beqBitVecN_eq_true_iff]; revert i j; decide

theorem f32Mul_basis_assoc (i j k : Fin 5) :
    f32Mul (f32Mul (f32Basis i) (f32Basis j)) (f32Basis k) =
    f32Mul (f32Basis i) (f32Mul (f32Basis j) (f32Basis k)) := by
  rw [← beqBitVecN_eq_true_iff]; revert i j k; decide

theorem f32Mul_comm (a b : F32) : f32Mul a b = f32Mul b a := by
  have hBasisL : ∀ (i : Fin 5) (x : F32), f32Mul (f32Basis i) x = f32Mul x (f32Basis i) := by
    intro i x
    have hx := f32_eq_basis_sum x
    rw [hx]
    simp only [f32Mul_add_right, f32Mul_add_left]
    have hIf : ∀ (p : Bool) (j : Fin 5),
        f32Mul (f32Basis i) (if p then f32Basis j else f32Zero) =
        f32Mul (if p then f32Basis j else f32Zero) (f32Basis i) := by
      intro p j; cases p with
      | false => simp [f32Mul_zero_left, f32Mul_zero_right]
      | true => exact f32Mul_basis_comm i j
    rw [hIf (x 0) 0, hIf (x 1) 1, hIf (x 2) 2, hIf (x 3) 3, hIf (x 4) 4]
  have ha := f32_eq_basis_sum a
  rw [ha]
  simp only [f32Mul_add_left, f32Mul_add_right]
  have hIf : ∀ (p : Bool) (i : Fin 5),
      f32Mul (if p then f32Basis i else f32Zero) b = f32Mul b (if p then f32Basis i else f32Zero) := by
    intro p i; cases p with
    | false => simp [f32Mul_zero_left, f32Mul_zero_right]
    | true => exact hBasisL i b
  rw [hIf (a 0) 0, hIf (a 1) 1, hIf (a 2) 2, hIf (a 3) 3, hIf (a 4) 4]

theorem f32Mul_assoc (a b c : F32) : f32Mul (f32Mul a b) c = f32Mul a (f32Mul b c) := by
  have h1 : ∀ (i j : Fin 5) (z : F32),
      f32Mul (f32Mul (f32Basis i) (f32Basis j)) z = f32Mul (f32Basis i) (f32Mul (f32Basis j) z) := by
    intro i j z
    have hz := f32_eq_basis_sum z
    have hStep : ∀ (p : Bool) (k : Fin 5),
        f32Mul (f32Mul (f32Basis i) (f32Basis j)) (if p then f32Basis k else f32Zero) =
        f32Mul (f32Basis i) (f32Mul (f32Basis j) (if p then f32Basis k else f32Zero)) := by
      intro p k; cases p with
      | false => simp [f32Mul_zero_right]
      | true => exact f32Mul_basis_assoc i j k
    rw [hz]; simp only [f32Mul_add_right]
    rw [hStep (z 0) 0, hStep (z 1) 1, hStep (z 2) 2, hStep (z 3) 3, hStep (z 4) 4]
  have h2 : ∀ (i : Fin 5) (y z : F32),
      f32Mul (f32Mul (f32Basis i) y) z = f32Mul (f32Basis i) (f32Mul y z) := by
    intro i y z
    have hy := f32_eq_basis_sum y
    have hStep : ∀ (p : Bool) (j : Fin 5),
        f32Mul (f32Mul (f32Basis i) (if p then f32Basis j else f32Zero)) z =
        f32Mul (f32Basis i) (f32Mul (if p then f32Basis j else f32Zero) z) := by
      intro p j; cases p with
      | false => simp [f32Mul_zero_left, f32Mul_zero_right]
      | true => exact h1 i j z
    rw [hy]; simp only [f32Mul_add_right, f32Mul_add_left]
    rw [hStep (y 0) 0, hStep (y 1) 1, hStep (y 2) 2, hStep (y 3) 3, hStep (y 4) 4]
  have ha := f32_eq_basis_sum a
  have hStep : ∀ (p : Bool) (i : Fin 5),
      f32Mul (f32Mul (if p then f32Basis i else f32Zero) b) c =
      f32Mul (if p then f32Basis i else f32Zero) (f32Mul b c) := by
    intro p i; cases p with
    | false => simp [f32Mul_zero_left]
    | true => exact h2 i b c
  rw [ha]; simp only [f32Mul_add_left]
  rw [hStep (a 0) 0, hStep (a 1) 1, hStep (a 2) 2, hStep (a 3) 3, hStep (a 4) 4]

theorem f32Mul_one_left (a : F32) : f32Mul f32One a = a := by
  unfold f32Mul f32One
  simp only [setBit_self, ↓reduceIte]
  have hF : ∀ i : Fin 5, i ≠ 0 → setBit (zeroVec 5) 0 true i = false := fun i hi => setBit_ne _ 0 i true hi
  rw [hF 1 (by decide), hF 2 (by decide), hF 3 (by decide), hF 4 (by decide)]
  simp [f32Add_zero_right]

/-- Every nonzero element of `F32` has a multiplicative inverse (verified on all 32 elements!). -/
theorem f32_exists_inv (a : F32) (ha : a ≠ f32Zero) : ∃ b : F32, f32Mul a b = f32One := by
  have hAll : (allBitVecs 5).all (fun x => (x == f32Zero) || (allBitVecs 5).any (fun y => f32Mul x y == f32One)) = true := by
    decide
  rw [List.all_eq_true] at hAll
  have hA := hAll a (mem_allBitVecs a)
  rw [Bool.or_eq_true] at hA
  rcases hA with hZ | hEx
  · exact absurd (eq_of_beq hZ) ha
  · rw [List.any_eq_true] at hEx
    rcases hEx with ⟨b, _, hb⟩
    exact ⟨b, eq_of_beq hb⟩

theorem f32Mul_eq_zero_iff (a b : F32) : f32Mul a b = f32Zero ↔ a = f32Zero ∨ b = f32Zero := by
  constructor
  · intro h
    by_cases ha : a = f32Zero
    · exact Or.inl ha
    · right
      rcases f32_exists_inv a ha with ⟨aInv, hInv⟩
      calc b = f32Mul f32One b := (f32Mul_one_left b).symm
        _ = f32Mul (f32Mul aInv a) b := by rw [f32Mul_comm aInv a, hInv]
        _ = f32Mul aInv (f32Mul a b) := f32Mul_assoc aInv a b
        _ = f32Mul aInv f32Zero := by rw [h]
        _ = f32Zero := f32Mul_zero_right aInv
  · rintro (rfl | rfl)
    · exact f32Mul_zero_left b
    · exact f32Mul_zero_right a

theorem f32Trace0_add (a b : F32) : f32Trace0 (f32Add a b) = xor (f32Trace0 a) (f32Trace0 b) := rfl

theorem f32Trace0_one : f32Trace0 f32One = true := rfl

theorem f32Dual_spec (w y : F32) : dotF2 w y = f32Trace0 (f32Mul (f32Dual w) y) := by
  have hAll : (allBitVecs 5).all (fun a => (allBitVecs 5).all (fun b => dotF2 a b == f32Trace0 (f32Mul (f32Dual a) b))) = true := by
    decide
  rw [List.all_eq_true] at hAll
  have h1 := hAll w (mem_allBitVecs w)
  rw [List.all_eq_true] at h1
  exact eq_of_beq (h1 y (mem_allBitVecs y))

theorem f32Dual_eq_zero_iff (w : F32) : f32Dual w = f32Zero ↔ w = f32Zero := by
  constructor
  · intro h
    funext i; rcases i with ⟨v, hv⟩
    have h0 : w 0 = false := congrFun h 0
    have h1 : xor (w 1) (w 4) = false := congrFun h 1
    have h2 : w 3 = false := congrFun h 2
    have h3 : w 2 = false := congrFun h 3
    have h4 : w 1 = false := congrFun h 4
    match v with
    | 0 => exact h0
    | 1 => exact h4
    | 2 => exact h3
    | 3 => exact h2
    | 4 => rw [h4, Bool.false_xor] at h1; exact h1
  · intro h; subst h; funext i; rcases i with ⟨v, hv⟩
    match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl

/-- Exact character orthogonality over `F32`: `∑_{a ∈ F32} (-1)^{trace0(a · c)} = 32` if `c = 0`, else `0`! -/
theorem f32Trace0_ortho (c : F32) :
    listSumInt (fun a : F32 => signInt (f32Trace0 (f32Mul a c))) (allBitVecs 5) =
    if c == f32Zero then 32 else 0 := by
  by_cases hc : c = f32Zero
  · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
    have hAll1 : listSumInt (fun a : F32 => signInt (f32Trace0 (f32Mul a f32Zero))) (allBitVecs 5) =
                 listSumInt (fun _ : F32 => (1 : Int)) (allBitVecs 5) :=
      listSumInt_eq_of_pointwise _ _ _ (fun a _ => by rw [f32Mul_zero_right]; rfl)
    rw [hAll1]; decide
  · have hbf : (c == f32Zero) = false := by cases hb : (c == f32Zero) with | false => rfl | true => exact absurd (eq_of_beq hb) hc
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rcases f32_exists_inv c hc with ⟨cInv, hInv⟩
    have hShift := listSumInt_xor_shift (fun a : F32 => signInt (f32Trace0 (f32Mul a c))) cInv
    have hNeg : listSumInt (fun a : F32 => signInt (f32Trace0 (f32Mul (xorVec a cInv) c))) (allBitVecs 5) =
                -listSumInt (fun a : F32 => signInt (f32Trace0 (f32Mul a c))) (allBitVecs 5) := by
      have hNegList : ∀ xs : List F32, listSumInt (fun a => -(signInt (f32Trace0 (f32Mul a c)))) xs =
          -(listSumInt (fun a => signInt (f32Trace0 (f32Mul a c))) xs) := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simp only [listSumInt, ih]; omega
      rw [← hNegList]
      refine listSumInt_eq_of_pointwise _ _ _ (fun a _ => ?_)
      change signInt (f32Trace0 (f32Mul (f32Add a cInv) c)) = _
      rw [f32Mul_add_left, f32Mul_comm cInv c, hInv, f32Trace0_add, f32Trace0_one, signInt_xor]
      change signInt (f32Trace0 (f32Mul a c)) * (-1) = _; omega
    rw [hNeg] at hShift; omega

/-- Horner evaluation of polynomial `[c_0, c_1, ..., c_d]` over `F32`. -/
def evalPolyF32 : List F32 → F32 → F32
  | [], _ => f32Zero
  | c0 :: rest, x => f32Add c0 (f32Mul x (evalPolyF32 rest x))

/-- Exact synthetic division by `(X - r)` in characteristic 2 (`X + r`). -/
def divLinearF32 (r : F32) : List F32 → List F32
  | [] => []
  | [_] => []
  | _ :: rest => (evalPolyF32 rest r) :: divLinearF32 r rest

theorem divLinearF32_spec (r : F32) :
    ∀ (cs : List F32) (x : F32),
      f32Add (evalPolyF32 cs x) (evalPolyF32 cs r) =
      f32Mul (f32Add x r) (evalPolyF32 (divLinearF32 r cs) x)
  | [], x => by simp [evalPolyF32, divLinearF32, f32Add_self, f32Mul_zero_right]
  | [c0], x => by simp [evalPolyF32, divLinearF32, f32Mul_zero_right, f32Add_zero_right, f32Add_self]
  | c0 :: c1 :: rest, x => by
    have ih := divLinearF32_spec r (c1 :: rest) x
    change f32Add (f32Add c0 (f32Mul x (evalPolyF32 (c1 :: rest) x)))
                  (f32Add c0 (f32Mul r (evalPolyF32 (c1 :: rest) r))) =
           f32Mul (f32Add x r)
                  (f32Add (evalPolyF32 (c1 :: rest) r) (f32Mul x (evalPolyF32 (divLinearF32 r (c1 :: rest)) x)))
    rw [f32Mul_add_right, ← f32Mul_assoc (f32Add x r) x, f32Mul_comm (f32Add x r) x,
        f32Mul_assoc x (f32Add x r), ← ih]
    rw [f32Mul_add_left x r (evalPolyF32 (c1 :: rest) r),
        f32Mul_add_right x (evalPolyF32 (c1 :: rest) x) (evalPolyF32 (c1 :: rest) r)]
    funext i; simp only [f32Add, xorVec]
    have hXor : ∀ a b c d : Bool,
        xor (xor a b) (xor a c) = xor (xor d c) (xor b d) := by decide
    exact hXor (c0 i) (f32Mul x (evalPolyF32 (c1 :: rest) x) i)
               (f32Mul r (evalPolyF32 (c1 :: rest) r) i)
               (f32Mul x (evalPolyF32 (c1 :: rest) r) i)

theorem divLinearF32_length (r : F32) :
    ∀ (c0 c1 : F32) (rest : List F32),
      (divLinearF32 r (c0 :: c1 :: rest)).length = rest.length + 1
  | _, _, [] => rfl
  | _, c1, c2 :: rest => by
    have ih := divLinearF32_length r c1 c2 rest
    change ((evalPolyF32 (c1 :: c2 :: rest) r) :: divLinearF32 r (c1 :: c2 :: rest)).length = (c2 :: rest).length + 1
    simp only [List.length_cons]
    omega

theorem divLinearF32_nonzero (r : F32) :
    ∀ (c0 : F32) (rest : List F32),
      (∃ c ∈ rest, c ≠ f32Zero) → ∃ c ∈ divLinearF32 r (c0 :: rest), c ≠ f32Zero
  | _, [], ⟨_, h, _⟩ => nomatch h
  | _, [c1], ⟨c, hc, hne⟩ => by
    simp only [List.mem_singleton] at hc; subst hc
    exact ⟨c, by simp [divLinearF32, evalPolyF32, f32Mul_zero_right, f32Add_zero_right], hne⟩
  | _, c1 :: c2 :: rest, ⟨c, hc, hne⟩ => by
    by_cases hTail : ∃ c' ∈ c2 :: rest, c' ≠ f32Zero
    · rcases divLinearF32_nonzero r c1 (c2 :: rest) hTail with ⟨q, hq, hqNe⟩
      exact ⟨q, List.Mem.tail _ hq, hqNe⟩
    · have hAll0 : ∀ c' ∈ c2 :: rest, c' = f32Zero := by
        intro c' hc'; apply Classical.byContradiction; intro hN; exact hTail ⟨c', hc', hN⟩
      have hRest0 : evalPolyF32 (c2 :: rest) r = f32Zero := by
        have hAux : ∀ ys : List F32, (∀ y ∈ ys, y = f32Zero) → evalPolyF32 ys r = f32Zero := by
          intro ys hy; induction ys with
          | nil => rfl
          | cons y tl iht =>
            simp only [evalPolyF32, hy y (List.Mem.head _), iht (fun z hz => hy z (List.Mem.tail _ hz)),
                       f32Mul_zero_right, f32Add_zero_left]
        exact hAux (c2 :: rest) hAll0
      have hc1Ne : c1 ≠ f32Zero := by
        cases hc with
        | head => exact hne
        | tail _ ht => exact absurd (hAll0 c ht) hne
      refine ⟨c1, ?_, hc1Ne⟩
      change c1 ∈ (f32Add c1 (f32Mul r (evalPolyF32 (c2 :: rest) r))) :: divLinearF32 r (c1 :: c2 :: rest)
      rw [hRest0, f32Mul_zero_right, f32Add_zero_right]
      exact List.Mem.head _

/-- **EXACT POLYNOMIAL ROOT BOUND OVER `F32` (`evalPolyF32_roots_le`):**
    Every nonzero polynomial `cs : List F32` of length `d + 1` has AT MOST `d` roots in `F32`! -/
theorem evalPolyF32_roots_le :
    ∀ (d : Nat) (cs : List F32), cs.length = d + 1 → (∃ c ∈ cs, c ≠ f32Zero) →
      countBool (fun x : F32 => evalPolyF32 cs x == f32Zero) (allBitVecs 5) ≤ d
  | 0, cs, hLen, hNz => by
    match cs with
    | [c0] =>
      rcases hNz with ⟨c, hc, hne⟩
      simp only [List.mem_singleton] at hc; subst hc
      have h0 : countBool (fun x : F32 => evalPolyF32 [c] x == f32Zero) (allBitVecs 5) = 0 := by
        rw [countBool_eq_zero_iff]; intro x _
        simp only [evalPolyF32, f32Mul_zero_right, f32Add_zero_right]
        cases hb : (c == f32Zero) with | false => rfl | true => exact absurd (eq_of_beq hb) hne
      omega
  | d + 1, cs, hLen, hNz => by
    match cs with
    | c0 :: c1 :: rest =>
      by_cases hTailNz : ∃ c ∈ c1 :: rest, c ≠ f32Zero
      · by_cases hHasRoot : ∃ r : F32, evalPolyF32 (c0 :: c1 :: rest) r = f32Zero
        · rcases hHasRoot with ⟨r, hr⟩
          let Q := divLinearF32 r (c0 :: c1 :: rest)
          have hQLen : Q.length = d + 1 := by
            dsimp only [Q]; rw [divLinearF32_length]; simp only [List.length_cons] at hLen; omega
          have hQNz := divLinearF32_nonzero r c0 (c1 :: rest) hTailNz
          have ih := evalPolyF32_roots_le d Q hQLen hQNz
          have hSplit : countBool (fun x : F32 => evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) (allBitVecs 5) ≤
                        countBool (fun x : F32 => x == r) (allBitVecs 5) +
                        countBool (fun x : F32 => evalPolyF32 Q x == f32Zero) (allBitVecs 5) := by
            have hAux : ∀ xs : List F32,
                countBool (fun x => evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) xs ≤
                countBool (fun x => x == r) xs + countBool (fun x => evalPolyF32 Q x == f32Zero) xs := by
              intro xs; induction xs with
              | nil => exact Nat.le_refl 0
              | cons x tl iht =>
                simp only [countBool]
                by_cases hxr : x = r
                · subst hxr; simp only [beq_self_eq_true, ↓reduceIte]
                  by_cases h1 : (evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) = true
                  · simp only [h1, ↓reduceIte]; omega
                  · have h1f : (evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) = false := by
                      cases hb : (evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) with | false => rfl | true => exact absurd hb h1
                    simp only [h1f, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
                · have hRootQ : evalPolyF32 (c0 :: c1 :: rest) x = f32Zero → evalPolyF32 Q x = f32Zero := by
                    intro hPx
                    have hDiv := divLinearF32_spec r (c0 :: c1 :: rest) x
                    rw [hPx, hr, f32Add_self] at hDiv
                    have hxrNe : f32Add x r ≠ f32Zero := by
                      intro h0; exact hxr (eq_of_xorVec_eq_zero x r h0)
                    rcases (f32Mul_eq_zero_iff (f32Add x r) (evalPolyF32 Q x)).mp hDiv.symm with h1 | h2
                    · exact absurd h1 hxrNe
                    · exact h2
                  by_cases h1 : (evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) = true
                  · have hQ0 := hRootQ (eq_of_beq h1)
                    simp only [h1, ↓reduceIte, hQ0, beq_self_eq_true]; omega
                  · have h1f : (evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) = false := by
                      cases hb : (evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) with | false => rfl | true => exact absurd hb h1
                    simp only [h1f, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
            exact hAux (allBitVecs 5)
          have hCntR : countBool (fun x : F32 => x == r) (allBitVecs 5) = 1 := by
            have hAll : (allBitVecs 5).all (fun y : F32 => countBool (fun x : F32 => x == y) (allBitVecs 5) == 1) = true := by
              decide
            rw [List.all_eq_true] at hAll
            exact eq_of_beq (hAll r (mem_allBitVecs r))
          omega
        · have h0 : countBool (fun x : F32 => evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) (allBitVecs 5) = 0 := by
            rw [countBool_eq_zero_iff]; intro x _
            cases hb : (evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) with
            | false => rfl
            | true => exact absurd ⟨x, eq_of_beq hb⟩ hHasRoot
          omega
      · -- Only c0 is nonzero, so polynomial is constant c0 ≠ 0 -> 0 roots!
        have hAll0 : ∀ c ∈ c1 :: rest, c = f32Zero := by
          intro c hc; apply Classical.byContradiction; intro hne; exact hTailNz ⟨c, hc, hne⟩
        have hc0Ne : c0 ≠ f32Zero := by
          rcases hNz with ⟨c, hc, hne⟩
          cases hc with | head => exact hne | tail _ ht => exact absurd (hAll0 c ht) hne
        have h0 : countBool (fun x : F32 => evalPolyF32 (c0 :: c1 :: rest) x == f32Zero) (allBitVecs 5) = 0 := by
          rw [countBool_eq_zero_iff]; intro x _
          have hAux : ∀ ys : List F32, (∀ y ∈ ys, y = f32Zero) → evalPolyF32 ys x = f32Zero := by
            intro ys hy; induction ys with
            | nil => rfl
            | cons y tl iht => simp only [evalPolyF32, hy y (List.Mem.head _), iht (fun z hz => hy z (List.Mem.tail _ hz)), f32Mul_zero_right, f32Add_zero_left]
          change (f32Add c0 (f32Mul x (evalPolyF32 (c1 :: rest) x)) == f32Zero) = false
          rw [hAux (c1 :: rest) hAll0, f32Mul_zero_right, f32Add_zero_right]
          cases hb : (c0 == f32Zero) with | false => rfl | true => exact absurd (eq_of_beq hb) hc0Ne
        omega

theorem listIntSum_eq_listSumInt {α : Type} (f : α → Int) (xs : List α) :
    listIntSum f xs = listSumInt f xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [listIntSum, listSumInt, ih]

theorem listSumInt_mul_right {α : Type} (f : α → Int) (c : Int) (xs : List α) :
    listSumInt (fun x => f x * c) xs = listSumInt f xs * c := by
  induction xs with
  | nil => simp [listSumInt]
  | cons a rest ih => simp only [listSumInt, ih, Int.add_mul]

/-- MSB-first binary value matching `allBitVecs n` in exact order `0 .. 2^n - 1`. -/
def vecToNat : ∀ {n : Nat}, BitVecN n → Nat
  | 0, _ => 0
  | n + 1, x => (if x 0 then 2 ^ n else 0) + vecToNat (fun j => x j.succ)

def natToVec : (n : Nat) → Nat → BitVecN n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, k => consBit (decide (2 ^ n ≤ k)) (natToVec n (k % 2 ^ n))

theorem vecToNat_lt : ∀ {n : Nat} (x : BitVecN n), vecToNat x < 2 ^ n
  | 0, _ => by simp [vecToNat]
  | n + 1, x => by
    have ih := vecToNat_lt (fun j : Fin n => x j.succ)
    simp only [vecToNat, Nat.pow_succ]
    cases x 0 <;> simp <;> omega

theorem vecToNat_natToVec : ∀ (n k : Nat), k < 2 ^ n → vecToNat (natToVec n k) = k
  | 0, k, hk => by simp only [Nat.pow_zero] at hk; simp [vecToNat]; omega
  | n + 1, k, hk => by
    have hPos : 0 < 2 ^ n := Nat.pow_pos (by omega)
    have hModLt : k % 2 ^ n < 2 ^ n := Nat.mod_lt k hPos
    have ih := vecToNat_natToVec n (k % 2 ^ n) hModLt
    simp only [natToVec, vecToNat]
    have h0 : consBit (decide (2 ^ n ≤ k)) (natToVec n (k % 2 ^ n)) 0 = decide (2 ^ n ≤ k) := rfl
    have hTl : (fun j : Fin n => consBit (decide (2 ^ n ≤ k)) (natToVec n (k % 2 ^ n)) j.succ) =
               natToVec n (k % 2 ^ n) := by funext j; rfl
    simp only [h0, hTl, ih]
    simp only [Nat.pow_succ] at hk
    by_cases hle : 2 ^ n ≤ k
    · have hMod : k % 2 ^ n = k - 2 ^ n := by
        have hDiv : k / 2 ^ n = 1 := by
          have h1 : 1 ≤ k / 2 ^ n := Nat.le_div_iff_mul_le hPos |>.mpr (by omega)
          have h2 : k / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hEq := Nat.div_add_mod k (2 ^ n)
        rw [hDiv, Nat.mul_one] at hEq; omega
      simp [hle, hMod]
    · have hMod : k % 2 ^ n = k := Nat.mod_eq_of_lt (by omega)
      simp [hle, hMod]

theorem natToVec_vecToNat : ∀ {n : Nat} (x : BitVecN n), natToVec n (vecToNat x) = x
  | 0, x => by funext i; exact Fin.elim0 i
  | n + 1, x => by
    have hLt := vecToNat_lt (fun j : Fin n => x j.succ)
    have ih := natToVec_vecToNat (fun j : Fin n => x j.succ)
    simp only [vecToNat, natToVec]
    by_cases hx0 : x 0 = true
    · simp only [hx0, ↓reduceIte]
      have hLe : 2 ^ n ≤ 2 ^ n + vecToNat (fun j : Fin n => x j.succ) := by omega
      have hMod : (2 ^ n + vecToNat (fun j : Fin n => x j.succ)) % 2 ^ n =
                  vecToNat (fun j : Fin n => x j.succ) := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hLt]
      rw [decide_eq_true hLe, hMod, ih]
      funext i; refine Fin.cases ?_ (fun j => rfl) i; exact hx0.symm
    · have hxf : x 0 = false := by cases hb : x 0 with | false => rfl | true => exact absurd hb hx0
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hNot : ¬ (2 ^ n ≤ vecToNat (fun j : Fin n => x j.succ)) := by omega
      have hMod : vecToNat (fun j : Fin n => x j.succ) % 2 ^ n = vecToNat (fun j : Fin n => x j.succ) :=
        Nat.mod_eq_of_lt hLt
      rw [decide_eq_false hNot, hMod, ih]
      funext i; refine Fin.cases ?_ (fun j => rfl) i; exact hxf.symm

def vecToFin {n : Nat} (x : BitVecN n) : Fin (2 ^ n) := ⟨vecToNat x, vecToNat_lt x⟩

def finToVec {n : Nat} (i : Fin (2 ^ n)) : BitVecN n := natToVec n i.val

theorem vecToFin_finToVec {n : Nat} (i : Fin (2 ^ n)) : vecToFin (finToVec i) = i :=
  Fin.ext (vecToNat_natToVec n i.val i.isLt)

theorem finToVec_vecToFin {n : Nat} (x : BitVecN n) : finToVec (vecToFin x) = x :=
  natToVec_vecToNat x

theorem range_add_eq (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
        ← List.append_assoc, ih]

theorem finRange_map_val (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.range_succ_eq_map]
    congr 1
    rw [← ih, List.map_map]; rfl

theorem range_map_natToVec (n : Nat) :
    (List.range (2 ^ n)).map (natToVec n) = allBitVecs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hPow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [hPow, range_add_eq, List.map_append, List.map_map]
    simp only [allBitVecs]
    congr 1
    · rw [← ih, List.map_map]
      refine List.map_congr_left (fun k hk => ?_)
      have hLt := List.mem_range.mp hk
      simp only [Function.comp, natToVec]
      have hNot : ¬ (2 ^ n ≤ k) := by omega
      rw [decide_eq_false hNot, Nat.mod_eq_of_lt hLt]
    · rw [← ih, List.map_map]
      refine List.map_congr_left (fun k hk => ?_)
      have hLt := List.mem_range.mp hk
      simp only [Function.comp, natToVec]
      have hLe : 2 ^ n ≤ 2 ^ n + k := by omega
      rw [decide_eq_true hLe, Nat.add_mod_left, Nat.mod_eq_of_lt hLt]

theorem finRange_map_finToVec (n : Nat) :
    (List.finRange (2 ^ n)).map (finToVec (n := n)) = allBitVecs n := by
  have h1 : (List.finRange (2 ^ n)).map (finToVec (n := n)) =
            ((List.finRange (2 ^ n)).map Fin.val).map (natToVec n) := by
    rw [List.map_map]; rfl
  rw [h1, finRange_map_val, range_map_natToVec]

theorem listIntSum_finRange_pow2 {n : Nat} (g : BitVecN n → Int) :
    listIntSum (fun i : Fin (2 ^ n) => g (finToVec i)) (List.finRange (2 ^ n)) =
    listSumInt g (allBitVecs n) := by
  rw [listIntSum_eq_listSumInt, ← finRange_map_finToVec n, listSumInt_map]

/-- Unit vector dot product: `dotF2 a (e_i) = a i`. -/
theorem dotF2_unit_right : ∀ {n : Nat} (a : BitVecN n) (i : Fin n),
    dotF2 a (setBit (zeroVec n) i true) = a i
  | 0, _, i => Fin.elim0 i
  | n + 1, a, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [dotF2, setBit_self, Bool.and_true]
      have hTl : (fun k : Fin n => setBit (zeroVec (n + 1)) 0 true k.succ) = zeroVec n := by
        funext k; exact setBit_ne (zeroVec (n + 1)) 0 k.succ true (Fin.succ_ne_zero k)
      rw [hTl, dotF2_zero_right (fun j => a j.succ) (zeroVec n) (fun _ => rfl), Bool.xor_false]
    · simp only [dotF2, setBit_ne (zeroVec (n + 1)) j.succ 0 true (Fin.succ_ne_zero j).symm,
                 zeroVec, Bool.and_false, Bool.false_xor]
      have hTl : (fun k : Fin n => setBit (zeroVec (n + 1)) j.succ true k.succ) =
                 setBit (zeroVec n) j true := by
        funext k; by_cases hkj : k = j
        · subst hkj; simp [setBit]
        · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          rw [setBit_ne _ _ _ _ hne, setBit_ne _ _ _ _ hkj]; rfl
      rw [hTl, dotF2_unit_right (fun k => a k.succ) j]

/-- Exact integer Walsh character orthogonality on `BitVecN n`. -/
theorem walsh_ortho {n : Nat} (a : BitVecN n) :
    listSumInt (fun x : BitVecN n => signInt (dotF2 a x)) (allBitVecs n) =
    if a == zeroVec n then ((2 ^ n : Nat) : Int) else 0 := by
  by_cases ha : a = zeroVec n
  · subst ha; simp only [beq_self_eq_true, ↓reduceIte]
    have hAll1 : listSumInt (fun x : BitVecN n => signInt (dotF2 (zeroVec n) x)) (allBitVecs n) =
                 listSumInt (fun _ : BitVecN n => (1 : Int)) (allBitVecs n) :=
      listSumInt_eq_of_pointwise _ _ _ (fun x _ => by rw [dotF2_comm, dotF2_zero_right x (zeroVec n) (fun _ => rfl)]; rfl)
    have hConst1 : ∀ xs : List (BitVecN n), listSumInt (fun _ => (1 : Int)) xs = (xs.length : Int) := by
      intro xs; induction xs with | nil => rfl | cons _ tl ih => simp only [listSumInt, List.length_cons, ih]; omega
    rw [hAll1, hConst1, allBitVecs_length]
  · have hbf : (a == zeroVec n) = false := by
      cases hb : (a == zeroVec n) with | false => rfl | true => exact absurd (eq_of_beq hb) ha
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have hEx : ∃ i : Fin n, a i = true := by
      apply Classical.byContradiction; intro hNo
      apply ha; funext i
      cases hai : a i with | false => rfl | true => exact absurd ⟨i, hai⟩ hNo
    rcases hEx with ⟨i, hi⟩
    let ei : BitVecN n := setBit (zeroVec n) i true
    have hShift := listSumInt_xor_shift (fun x : BitVecN n => signInt (dotF2 a x)) ei
    have hNeg : listSumInt (fun x : BitVecN n => signInt (dotF2 a (xorVec x ei))) (allBitVecs n) =
                -(listSumInt (fun x : BitVecN n => signInt (dotF2 a x)) (allBitVecs n)) := by
      rw [← listSumInt_neg]
      refine listSumInt_eq_of_pointwise _ _ _ (fun x _ => ?_)
      rw [dotF2_xor_right, dotF2_unit_right, hi, signInt_xor]
      change signInt (dotF2 a x) * (-1) = _; omega
    rw [hNeg] at hShift; omega

/-- Integer Walsh–Hadamard coefficient `F̂(χ) = ∑_{x ∈ {0,1}^n} F(x) (-1)^{⟨χ, x⟩}`. -/
def walshHat {n : Nat} (F : BitVecN n → Int) (χ : BitVecN n) : Int :=
  listSumInt (fun x => F x * signInt (dotF2 χ x)) (allBitVecs n)

theorem listSumInt_ite_unique_bv {n : Nat} (xs : List (BitVecN n)) (hnd : xs.Nodup)
    (x : BitVecN n) (hx : x ∈ xs) (c : Int) :
    listSumInt (fun y => if y == x then c else 0) xs = c := by
  induction xs with
  | nil => nomatch hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [listSumInt]
    by_cases hax : a = x
    · subst hax; simp only [beq_self_eq_true, ↓reduceIte]
      have hRest0 : ∀ ys : List (BitVecN n), a ∉ ys → listSumInt (fun y => if y == a then c else 0) ys = 0 := by
        intro ys hna; induction ys with
        | nil => rfl
        | cons b tl iht =>
          have hba : b ≠ a := fun h => hna (h ▸ List.Mem.head _)
          have hbf : (b == a) = false := by cases hb : (b == a) with | false => rfl | true => exact absurd (eq_of_beq hb) hba
          simp only [listSumInt, hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
          exact iht (fun h => hna (List.Mem.tail _ h))
      rw [hRest0 rest hnd.1, Int.add_zero]
    · have hbf : (a == x) = false := by cases hb : (a == x) with | false => rfl | true => exact absurd (eq_of_beq hb) hax
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      cases hx with | head => exact absurd rfl hax | tail _ ht => exact ih hnd.2 ht

/-- **EXACT INTEGER WALSH–HADAMARD PARSEVAL IDENTITY (`walsh_parseval`):**
    `∑_χ F̂(χ)^2 = 2^n · ∑_x F(x)^2` (100% pure `Int`, ZERO reals!). -/
theorem walsh_parseval {n : Nat} (F : BitVecN n → Int) :
    listSumInt (fun χ => walshHat F χ * walshHat F χ) (allBitVecs n) =
    ((2 ^ n : Nat) : Int) * listSumInt (fun x => F x * F x) (allBitVecs n) := by
  have hExp : ∀ χ : BitVecN n,
      walshHat F χ * walshHat F χ =
      listSumInt (fun x => listSumInt (fun y => (F x * F y) * signInt (dotF2 (xorVec x y) χ)) (allBitVecs n))
                 (allBitVecs n) := by
    intro χ; unfold walshHat
    rw [← listSumInt_mul_right]
    refine listSumInt_eq_of_pointwise _ _ _ (fun x _ => ?_)
    rw [← listSumInt_mul_left]
    refine listSumInt_eq_of_pointwise _ _ _ (fun y _ => ?_)
    rw [dotF2_comm (xorVec x y) χ, dotF2_xor_right, signInt_xor]; ac_rfl
  rw [listSumInt_eq_of_pointwise _ _ _ (fun χ _ => hExp χ)]
  rw [listSumInt_swap]
  rw [← listSumInt_mul_left]
  refine listSumInt_eq_of_pointwise _ _ _ (fun x _ => ?_)
  rw [listSumInt_swap]
  have hInner : listSumInt (fun y => listSumInt (fun χ => (F x * F y) * signInt (dotF2 (xorVec x y) χ)) (allBitVecs n))
                           (allBitVecs n) =
                listSumInt (fun y => if y == x then ((2 ^ n : Nat) : Int) * (F x * F x) else 0) (allBitVecs n) := by
    refine listSumInt_eq_of_pointwise _ _ _ (fun y _ => ?_)
    rw [listSumInt_mul_left, walsh_ortho (xorVec x y)]
    by_cases hxy : y = x
    · subst hxy; rw [xorVec_self]; simp only [beq_self_eq_true, ↓reduceIte]; ac_rfl
    · have hNe : xorVec x y ≠ zeroVec n := fun h0 => hxy (eq_of_xorVec_eq_zero x y h0).symm
      have hb1 : (xorVec x y == zeroVec n) = false := by cases hb : (xorVec x y == zeroVec n) with | false => rfl | true => exact absurd (eq_of_beq hb) hNe
      have hb2 : (y == x) = false := by cases hb : (y == x) with | false => rfl | true => exact absurd (eq_of_beq hb) hxy
      simp [hb1, hb2]
  rw [hInner]
  exact listSumInt_ite_unique_bv (allBitVecs n) (allBitVecs_nodup n) x (mem_allBitVecs x) _

-- Block decompositions for `V(H) = F32^8 = BitVecN 40` and `E(H) = F32^2 = BitVecN 10`

def split8x5 (v : BitVecN 40) (k : Fin 8) : F32 :=
  fun j : Fin 5 => v ⟨5 * k.val + j.val, by omega⟩

def join8x5 (b : Fin 8 → F32) : BitVecN 40 :=
  fun i : Fin 40 => b ⟨i.val / 5, by omega⟩ ⟨i.val % 5, by omega⟩

theorem split8x5_join8x5 (b : Fin 8 → F32) (k : Fin 8) : split8x5 (join8x5 b) k = b k := by
  funext j; unfold split8x5 join8x5
  have hDiv : (5 * k.val + j.val) / 5 = k.val := by omega
  have hMod : (5 * k.val + j.val) % 5 = j.val := by omega
  have h1 : (⟨(5 * k.val + j.val) / 5, by omega⟩ : Fin 8) = k := Fin.ext hDiv
  have h2 : (⟨(5 * k.val + j.val) % 5, by omega⟩ : Fin 5) = j := Fin.ext hMod
  rw [h1, h2]

theorem dotF2_peel5 {m : Nat} (a b : BitVecN (m + 5)) :
    dotF2 a b =
    xor (dotF2 (fun j : Fin 5 => a ⟨j.val, by omega⟩) (fun j : Fin 5 => b ⟨j.val, by omega⟩))
        (dotF2 (fun j : Fin m => a ⟨j.val + 5, by omega⟩) (fun j : Fin m => b ⟨j.val + 5, by omega⟩)) := by
  simp only [dotF2, Bool.xor_false]
  have hTl : ∀ (x : BitVecN (m + 5)),
      (fun j : Fin m => x j.succ.succ.succ.succ.succ) = (fun j : Fin m => x ⟨j.val + 5, by omega⟩) := by
    intro x; funext j; congr 1
  rw [hTl a, hTl b]
  have h5 : ∀ x0 x1 x2 x3 x4 t : Bool,
      xor x0 (xor x1 (xor x2 (xor x3 (xor x4 t)))) =
      xor (xor x0 (xor x1 (xor x2 (xor x3 x4)))) t := by decide
  exact h5 _ _ _ _ _ _

theorem dotF2_40_eq_sum8 (u v : BitVecN 40) :
    dotF2 u v =
    xor (dotF2 (split8x5 u 0) (split8x5 v 0))
      (xor (dotF2 (split8x5 u 1) (split8x5 v 1))
        (xor (dotF2 (split8x5 u 2) (split8x5 v 2))
          (xor (dotF2 (split8x5 u 3) (split8x5 v 3))
            (xor (dotF2 (split8x5 u 4) (split8x5 v 4))
              (xor (dotF2 (split8x5 u 5) (split8x5 v 5))
                (xor (dotF2 (split8x5 u 6) (split8x5 v 6))
                     (dotF2 (split8x5 u 7) (split8x5 v 7)))))))) := by
  rw [dotF2_peel5 (m := 35) u v]
  rw [dotF2_peel5 (m := 30)]
  rw [dotF2_peel5 (m := 25)]
  rw [dotF2_peel5 (m := 20)]
  rw [dotF2_peel5 (m := 15)]
  rw [dotF2_peel5 (m := 10)]
  rw [dotF2_peel5 (m := 5)]
  rw [dotF2_peel5 (m := 0)]
  have h0 : ∀ a b : BitVecN 0, dotF2 a b = false := fun _ _ => rfl
  rw [h0, Bool.xor_false]
  rfl

def split2x5 (e : BitVecN 10) : F32 × F32 :=
  (fun j : Fin 5 => e ⟨j.val, by omega⟩, fun j : Fin 5 => e ⟨5 + j.val, by omega⟩)

def join2x5 (a b : F32) : BitVecN 10 :=
  fun i : Fin 10 => if h : i.val < 5 then a ⟨i.val, h⟩ else b ⟨i.val - 5, by omega⟩

theorem split2x5_join2x5 (a b : F32) : split2x5 (join2x5 a b) = (a, b) := by
  unfold split2x5 join2x5
  refine Prod.ext (by funext j; simp [j.isLt]) (by
    funext j
    have hNot : ¬ (5 + j.val < 5) := by omega
    simp only [hNot, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega)

theorem natToVec10_eq_join2x5 (a b : Nat) (ha : a < 32) (hb : b < 32) :
    natToVec 10 (32 * a + b) = join2x5 (natToVec 5 a) (natToVec 5 b) := by
  have h1 : decide (512 ≤ 32 * a + b) = decide (16 ≤ a) := by
    by_cases h : 16 ≤ a
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have hM1 : (32 * a + b) % 512 = 32 * (a % 16) + b := by omega
  have h2 : decide (256 ≤ 32 * (a % 16) + b) = decide (8 ≤ a % 16) := by
    by_cases h : 8 ≤ a % 16
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have hM2 : (32 * (a % 16) + b) % 256 = 32 * ((a % 16) % 8) + b := by omega
  have h3 : decide (128 ≤ 32 * ((a % 16) % 8) + b) = decide (4 ≤ (a % 16) % 8) := by
    by_cases h : 4 ≤ (a % 16) % 8
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have hM3 : (32 * ((a % 16) % 8) + b) % 128 = 32 * (((a % 16) % 8) % 4) + b := by omega
  have h4 : decide (64 ≤ 32 * (((a % 16) % 8) % 4) + b) = decide (2 ≤ ((a % 16) % 8) % 4) := by
    by_cases h : 2 ≤ ((a % 16) % 8) % 4
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have hM4 : (32 * (((a % 16) % 8) % 4) + b) % 64 = 32 * ((((a % 16) % 8) % 4) % 2) + b := by omega
  have h5 : decide (32 ≤ 32 * ((((a % 16) % 8) % 4) % 2) + b) = decide (1 ≤ (((a % 16) % 8) % 4) % 2) := by
    by_cases h : 1 ≤ (((a % 16) % 8) % 4) % 2
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have hM5 : (32 * ((((a % 16) % 8) % 4) % 2) + b) % 32 = b := by omega
  have hStep : natToVec 10 (32 * a + b) =
      consBit (decide (16 ≤ a))
        (consBit (decide (8 ≤ a % 16))
          (consBit (decide (4 ≤ (a % 16) % 8))
            (consBit (decide (2 ≤ ((a % 16) % 8) % 4))
              (consBit (decide (1 ≤ (((a % 16) % 8) % 4) % 2)) (natToVec 5 b))))) := by
    change consBit (decide (512 ≤ 32 * a + b))
      (consBit (decide (256 ≤ (32 * a + b) % 512))
        (consBit (decide (128 ≤ ((32 * a + b) % 512) % 256))
          (consBit (decide (64 ≤ (((32 * a + b) % 512) % 256) % 128))
            (consBit (decide (32 ≤ ((((32 * a + b) % 512) % 256) % 128) % 64))
              (natToVec 5 (((((32 * a + b) % 512) % 256) % 128) % 64 % 32)))))) = _
    rw [h1, hM1, h2, hM2, h3, hM3, h4, hM4, h5, hM5]
  rw [hStep]
  funext i; rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl

theorem listIntSum_finRange_cast {m n : Nat} (h : m = n) (f : Fin n → Int) :
    listIntSum f (List.finRange n) =
    listIntSum (fun i : Fin m => f ⟨i.val, h ▸ i.isLt⟩) (List.finRange m) := by
  subst h; rfl

theorem listIntSum_finRange_1024_eq_f32_pair (g : F32 → F32 → Int) :
    listIntSum (fun e : Fin (2 ^ 10) => g (split2x5 (finToVec e)).1 (split2x5 (finToVec e)).2)
               (List.finRange (2 ^ 10)) =
    listSumInt (fun a : F32 => listSumInt (fun b : F32 => g a b) (allBitVecs 5)) (allBitVecs 5) := by
  have h10 : 2 ^ 5 * 2 ^ 5 = 2 ^ 10 := by decide
  rw [listIntSum_finRange_cast h10]
  rw [listIntSum_finRange_mul (a := 2 ^ 5) (b := 2 ^ 5)]
  have hStep1 :
      listIntSum (fun u : Fin (2 ^ 5) =>
        listIntSum (fun i : Fin (2 ^ 5) =>
          g (split2x5 (finToVec (n := 10) ⟨(pairToFin (u, i)).val, h10 ▸ (pairToFin (u, i)).isLt⟩)).1
            (split2x5 (finToVec (n := 10) ⟨(pairToFin (u, i)).val, h10 ▸ (pairToFin (u, i)).isLt⟩)).2)
          (List.finRange (2 ^ 5))) (List.finRange (2 ^ 5)) =
      listIntSum (fun i : Fin (2 ^ 5) =>
        listIntSum (fun j : Fin (2 ^ 5) => g (finToVec i) (finToVec j)) (List.finRange (2 ^ 5)))
        (List.finRange (2 ^ 5)) := by
    refine listIntSum_congr _ _ _ (fun i _ => listIntSum_congr _ _ _ (fun j _ => ?_))
    have hComm : (pairToFin (i, j)).val = 32 * i.val + j.val := by unfold pairToFin; dsimp only; omega
    unfold finToVec; dsimp only
    rw [hComm, natToVec10_eq_join2x5 i.val j.val i.isLt j.isLt, split2x5_join2x5]
  rw [hStep1]
  rw [listIntSum_finRange_pow2 (n := 5) (fun a => listIntSum (fun j : Fin (2 ^ 5) => g a (finToVec j)) (List.finRange (2 ^ 5)))]
  refine listSumInt_eq_of_pointwise _ _ _ (fun a _ => listIntSum_finRange_pow2 (n := 5) (fun b => g a b))

/-- **EXPLICIT `LD(32, 8)` CAYLEY GENERATOR OVER `F32^8 = BitVecN 40`:**
    `(a, b) ↦ (a, a·b, a·b^2, ..., a·b^7) ∈ F32^8`. -/
def ld32Gen (a b : F32) : BitVecN 40 :=
  join8x5 (fun i : Fin 8 => f32Mul a (f32Pow b i.val))

/-- **EXPLICIT BASE EXPANDER `LD(32, 8)` (`RotGraph (2^40) (2^10)`):**
    `2^40` vertices (`F32^8`), degree `2^10 = 1024` (`F32 × F32`), involution rotation map
    `(v, (a, b)) ↦ (v ⊕ ld32Gen(a, b), (a, b))`! -/
def ld32Graph : RotGraph (2 ^ 40) (2 ^ 10) where
  rot p :=
    let ab := split2x5 (finToVec p.2)
    (vecToFin (xorVec (finToVec p.1) (ld32Gen ab.1 ab.2)), p.2)
  rot_invol p := by
    dsimp only
    rw [finToVec_vecToFin, xorVec_assoc, xorVec_self, xorVec_zero_right, vecToFin_finToVec]

/-- Coefficient list `[c_0, ..., c_7]` of the degree-`≤ 7` polynomial associated to character `χ : BitVecN 40`. -/
def ld32Poly (χ : BitVecN 40) : List F32 :=
  [f32Dual (split8x5 χ 0), f32Dual (split8x5 χ 1), f32Dual (split8x5 χ 2), f32Dual (split8x5 χ 3),
   f32Dual (split8x5 χ 4), f32Dual (split8x5 χ 5), f32Dual (split8x5 χ 6), f32Dual (split8x5 χ 7)]

def evalPolyF32Pow (b : F32) : Nat → List F32 → F32
  | _, [] => f32Zero
  | k, c :: rest => f32Add (f32Mul c (f32Pow b k)) (evalPolyF32Pow b (k + 1) rest)

theorem evalPolyF32_mul_pow (b : F32) :
    ∀ (k : Nat) (cs : List F32),
      f32Mul (f32Pow b k) (evalPolyF32 cs b) = evalPolyF32Pow b k cs
  | _, [] => f32Mul_zero_right _
  | k, c :: rest => by
    simp only [evalPolyF32, evalPolyF32Pow, f32Mul_add_right]
    congr 1
    · exact f32Mul_comm _ _
    · rw [← f32Mul_assoc, f32Mul_comm (f32Pow b k) b]
      exact evalPolyF32_mul_pow b (k + 1) rest

theorem evalPolyF32_8_eq_sum (c0 c1 c2 c3 c4 c5 c6 c7 b : F32) :
    evalPolyF32 [c0, c1, c2, c3, c4, c5, c6, c7] b =
    f32Add (f32Mul c0 (f32Pow b 0))
      (f32Add (f32Mul c1 (f32Pow b 1))
        (f32Add (f32Mul c2 (f32Pow b 2))
          (f32Add (f32Mul c3 (f32Pow b 3))
            (f32Add (f32Mul c4 (f32Pow b 4))
              (f32Add (f32Mul c5 (f32Pow b 5))
                (f32Add (f32Mul c6 (f32Pow b 6))
                        (f32Mul c7 (f32Pow b 7)))))))) := by
  have h := evalPolyF32_mul_pow b 0 [c0, c1, c2, c3, c4, c5, c6, c7]
  simp only [f32Pow, f32Mul_one_left] at h
  rw [h]; simp only [evalPolyF32Pow, f32Add_zero_right]

theorem dotF2_ld32Gen_eq_trace0 (χ : BitVecN 40) (a b : F32) :
    dotF2 χ (ld32Gen a b) = f32Trace0 (f32Mul a (evalPolyF32 (ld32Poly χ) b)) := by
  rw [dotF2_40_eq_sum8]
  unfold ld32Gen
  rw [split8x5_join8x5, split8x5_join8x5, split8x5_join8x5, split8x5_join8x5,
      split8x5_join8x5, split8x5_join8x5, split8x5_join8x5, split8x5_join8x5]
  rw [f32Dual_spec, f32Dual_spec, f32Dual_spec, f32Dual_spec,
      f32Dual_spec, f32Dual_spec, f32Dual_spec, f32Dual_spec]
  unfold ld32Poly
  rw [evalPolyF32_8_eq_sum]
  simp only [f32Mul_add_right, f32Trace0_add]
  have hComm : ∀ (c p : F32), f32Mul c (f32Mul a p) = f32Mul a (f32Mul c p) := by
    intro c p; rw [← f32Mul_assoc, f32Mul_comm c a, f32Mul_assoc]
  rw [hComm, hComm, hComm, hComm, hComm, hComm, hComm, hComm]
  rfl

def ld32Eig (χ : BitVecN 40) : Int :=
  listSumInt (fun b : F32 => listSumInt (fun a : F32 => signInt (dotF2 χ (ld32Gen a b))) (allBitVecs 5))
             (allBitVecs 5)

theorem ld32Eig_eq_32_mul_roots (χ : BitVecN 40) :
    ld32Eig χ = 32 * (countBool (fun b : F32 => evalPolyF32 (ld32Poly χ) b == f32Zero) (allBitVecs 5) : Int) := by
  unfold ld32Eig
  have hInner : ∀ b : F32,
      listSumInt (fun a : F32 => signInt (dotF2 χ (ld32Gen a b))) (allBitVecs 5) =
      if evalPolyF32 (ld32Poly χ) b == f32Zero then 32 else 0 := by
    intro b
    have hEq := listSumInt_eq_of_pointwise
      (fun a : F32 => signInt (dotF2 χ (ld32Gen a b)))
      (fun a : F32 => signInt (f32Trace0 (f32Mul a (evalPolyF32 (ld32Poly χ) b))))
      (allBitVecs 5) (fun a _ => by rw [dotF2_ld32Gen_eq_trace0])
    rw [hEq, f32Trace0_ortho]
  rw [listSumInt_eq_of_pointwise _ _ _ (fun b _ => hInner b)]
  have hAux : ∀ (p : F32 → Bool) (xs : List F32),
      listSumInt (fun b => if p b then (32 : Int) else 0) xs = 32 * (countBool p xs : Int) := by
    intro p xs; induction xs with
    | nil => rfl
    | cons x tl ih =>
      simp only [listSumInt, countBool, ih]
      cases p x <;> simp <;> omega
  exact hAux _ (allBitVecs 5)

theorem ld32Poly_nonzero_of_ne_zero (χ : BitVecN 40) (hχ : χ ≠ zeroVec 40) :
    ∃ c ∈ ld32Poly χ, c ≠ f32Zero := by
  have hEx8 : ∃ k : Fin 8, split8x5 χ k ≠ f32Zero := by
    apply Classical.byContradiction; intro hNo
    apply hχ; funext i
    have hAll : ∀ k : Fin 8, split8x5 χ k = f32Zero := fun k =>
      Classical.byContradiction (fun hne => hNo ⟨k, hne⟩)
    have hK := congrFun (hAll ⟨i.val / 5, by omega⟩) ⟨i.val % 5, by omega⟩
    unfold split8x5 at hK
    have hIdx : (⟨5 * (i.val / 5) + i.val % 5, by omega⟩ : Fin 40) = i := Fin.ext (by dsimp only; omega)
    rw [hIdx] at hK; exact hK
  rcases hEx8 with ⟨⟨k, hk⟩, hNe⟩
  have hDualNe : f32Dual (split8x5 χ ⟨k, hk⟩) ≠ f32Zero := fun h0 =>
    hNe ((f32Dual_eq_zero_iff _).mp h0)
  refine ⟨f32Dual (split8x5 χ ⟨k, hk⟩), ?_, hDualNe⟩
  unfold ld32Poly
  match k with
  | 0 => exact List.Mem.head _
  | 1 => exact List.Mem.tail _ (List.Mem.head _)
  | 2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | 4 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | 5 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | 6 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | 7 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

/-- Every nontrivial Walsh character `χ ≠ 0` of `LD(32, 8)` satisfies `0 ≤ μ(χ) ≤ 224 < 256 = 1024/4`! -/
theorem ld32Eig_bound_of_ne_zero (χ : BitVecN 40) (hχ : χ ≠ zeroVec 40) :
    16 * (ld32Eig χ * ld32Eig χ) ≤ 1024 * 1024 := by
  rw [ld32Eig_eq_32_mul_roots]
  have hRoots := evalPolyF32_roots_le 7 (ld32Poly χ) rfl (ld32Poly_nonzero_of_ne_zero χ hχ)
  have hLe : (countBool (fun b : F32 => evalPolyF32 (ld32Poly χ) b == f32Zero) (allBitVecs 5) : Int) ≤ 7 := by omega
  have hGe : 0 ≤ (countBool (fun b : F32 => evalPolyF32 (ld32Poly χ) b == f32Zero) (allBitVecs 5) : Int) := by omega
  have hSq : (countBool (fun b : F32 => evalPolyF32 (ld32Poly χ) b == f32Zero) (allBitVecs 5) : Int) *
             (countBool (fun b : F32 => evalPolyF32 (ld32Poly χ) b == f32Zero) (allBitVecs 5) : Int) ≤ 49 := by
    have h1 := Int.mul_le_mul hLe hLe hGe (by omega : (0 : Int) ≤ 7)
    omega
  have hFact : ∀ c : Int, 16 * ((32 * c) * (32 * c)) = 16384 * (c * c) := by
    intro c
    rw [Int.mul_assoc 32 c, Int.mul_left_comm c 32 c, ← Int.mul_assoc 32 32, ← Int.mul_assoc 16]
    rfl
  rw [hFact]; omega

/-- Exact Walsh diagonalization of `adjOp ld32Graph`:
    `walshHat (A f) χ = walshHat f χ * ld32Eig χ`! -/
theorem ld32_walsh_eigenvalue (f : Fin (2 ^ 40) → Int) (χ : BitVecN 40) :
    walshHat (fun x => adjOp ld32Graph f (vecToFin x)) χ =
    walshHat (fun x => f (vecToFin x)) χ * ld32Eig χ := by
  unfold walshHat ld32Eig
  have hAdj : ∀ x : BitVecN 40,
      adjOp ld32Graph f (vecToFin x) =
      listSumInt (fun b : F32 => listSumInt (fun a : F32 => f (vecToFin (xorVec x (ld32Gen a b)))) (allBitVecs 5))
                 (allBitVecs 5) := by
    intro x; unfold adjOp
    have h1 : listIntSum (fun e : Fin (2 ^ 10) => f (ld32Graph.rot (vecToFin x, e)).1) (List.finRange (2 ^ 10)) =
              listIntSum (fun e : Fin (2 ^ 10) =>
                f (vecToFin (xorVec x (ld32Gen (split2x5 (finToVec e)).1 (split2x5 (finToVec e)).2))))
                (List.finRange (2 ^ 10)) := by
      refine listIntSum_congr _ _ _ (fun e _ => ?_)
      simp only [ld32Graph, finToVec_vecToFin]
    rw [h1, listIntSum_finRange_1024_eq_f32_pair (fun a b => f (vecToFin (xorVec x (ld32Gen a b)))), listSumInt_swap]
  have hL : listSumInt (fun x => adjOp ld32Graph f (vecToFin x) * signInt (dotF2 χ x)) (allBitVecs 40) =
            listSumInt (fun x =>
              listSumInt (fun b => listSumInt (fun a => f (vecToFin (xorVec x (ld32Gen a b))) * signInt (dotF2 χ x))
                                              (allBitVecs 5)) (allBitVecs 5)) (allBitVecs 40) := by
    refine listSumInt_eq_of_pointwise _ _ _ (fun x _ => ?_)
    rw [hAdj x, ← listSumInt_mul_right]
    refine listSumInt_eq_of_pointwise _ _ _ (fun b _ => (listSumInt_mul_right _ _ _).symm)
  rw [hL, listSumInt_swap]
  rw [← listSumInt_mul_left]
  refine listSumInt_eq_of_pointwise _ _ _ (fun b _ => ?_)
  rw [listSumInt_swap, ← listSumInt_mul_left]
  refine listSumInt_eq_of_pointwise _ _ _ (fun a _ => ?_)
  have hShift := (listSumInt_xor_shift
    (fun x : BitVecN 40 => f (vecToFin (xorVec x (ld32Gen a b))) * signInt (dotF2 χ x))
    (ld32Gen a b)).symm
  rw [hShift, ← listSumInt_mul_right]
  refine listSumInt_eq_of_pointwise _ _ _ (fun x _ => ?_)
  dsimp only
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right, dotF2_xor_right, signInt_xor, Int.mul_assoc]

/-- **Base expander spectral theorem (`ld32Graph_L2NormBound`):**
    The explicit Cayley graph `LD(32, 8)` on `2^40` vertices of degree `2^10 = 1024`
    satisfies **`L2NormBound ld32Graph 1 4`** (`λ ≤ 1/4`, in fact `λ ≤ 7/32 < 1/4`),
    proved 100% in pure `Int` via Walsh–Parseval and `evalPolyF32_roots_le`! -/
theorem ld32Graph_L2NormBound : L2NormBound ld32Graph 1 4 := by
  intro f hf
  let F : BitVecN 40 → Int := fun x => f (vecToFin x)
  let AF : BitVecN 40 → Int := fun x => adjOp ld32Graph f (vecToFin x)
  have hNormF : normSqInt f = listSumInt (fun x => F x * F x) (allBitVecs 40) := by
    unfold normSqInt
    have h1 := listIntSum_finRange_pow2 (n := 40) (fun x => F x * F x)
    rw [← h1]
    refine listIntSum_congr _ _ _ (fun i _ => by dsimp only [F]; rw [vecToFin_finToVec])
  have hNormAF : normSqInt (adjOp ld32Graph f) = listSumInt (fun x => AF x * AF x) (allBitVecs 40) := by
    unfold normSqInt
    have h1 := listIntSum_finRange_pow2 (n := 40) (fun x => AF x * AF x)
    rw [← h1]
    refine listIntSum_congr _ _ _ (fun i _ => by dsimp only [AF]; rw [vecToFin_finToVec])
  have hHat0 : walshHat F (zeroVec 40) = 0 := by
    unfold walshHat
    have h1 : listSumInt (fun x => F x * signInt (dotF2 (zeroVec 40) x)) (allBitVecs 40) =
              listSumInt F (allBitVecs 40) :=
      listSumInt_eq_of_pointwise _ _ _ (fun x _ => by
        rw [dotF2_comm, dotF2_zero_right x (zeroVec 40) (fun _ => rfl)]; change F x * 1 = F x; omega)
    rw [h1, ← listIntSum_finRange_pow2 (n := 40) F]
    have h2 : listIntSum (fun i : Fin (2 ^ 40) => F (finToVec i)) (List.finRange (2 ^ 40)) = sumInt f := by
      unfold sumInt; refine listIntSum_congr _ _ _ (fun i _ => by dsimp only [F]; rw [vecToFin_finToVec])
    rw [h2, hf]
  have hParsF := walsh_parseval F
  have hParsAF := walsh_parseval AF
  have hPointLe : ∀ χ : BitVecN 40,
      16 * (walshHat AF χ * walshHat AF χ) ≤ (1024 * 1024) * (walshHat F χ * walshHat F χ) := by
    intro χ
    have hEig := ld32_walsh_eigenvalue f χ
    change walshHat AF χ = walshHat F χ * ld32Eig χ at hEig
    rw [hEig]
    by_cases hχ : χ = zeroVec 40
    · subst hχ; rw [hHat0, Int.zero_mul, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
    · have hB := ld32Eig_bound_of_ne_zero χ hχ
      have hSqNn : 0 ≤ walshHat F χ * walshHat F χ := by
        by_cases h0 : 0 ≤ walshHat F χ
        · exact Int.mul_nonneg h0 h0
        · have hNeg : 0 ≤ -walshHat F χ := by omega
          have hE : walshHat F χ * walshHat F χ = (-walshHat F χ) * (-walshHat F χ) := by
            rw [Int.neg_mul_neg]
          rw [hE]; exact Int.mul_nonneg hNeg hNeg
      have hMul := Int.mul_le_mul_of_nonneg_right hB hSqNn
      have hL : ∀ u v : Int, 16 * ((u * v) * (u * v)) = (16 * (v * v)) * (u * u) := by
        intro u v
        rw [Int.mul_assoc u v, Int.mul_left_comm v u v, ← Int.mul_assoc u u,
            Int.mul_comm (u * u) (v * v), ← Int.mul_assoc 16]
      rw [hL]; exact hMul
  have hSumLe :
      listSumInt (fun χ => 16 * (walshHat AF χ * walshHat AF χ)) (allBitVecs 40) ≤
      listSumInt (fun χ => (1024 * 1024) * (walshHat F χ * walshHat F χ)) (allBitVecs 40) := by
    have hMono : ∀ (g1 g2 : BitVecN 40 → Int) (xs : List (BitVecN 40)),
        (∀ x ∈ xs, g1 x ≤ g2 x) → listSumInt g1 xs ≤ listSumInt g2 xs := by
      intro g1 g2 xs h; induction xs with
      | nil => exact Int.le_refl 0
      | cons a tl ih =>
        simp only [listSumInt]; have h1 := h a (List.Mem.head _); have h2 := ih (fun y hy => h y (List.Mem.tail _ hy)); omega
    exact hMono _ _ (allBitVecs 40) (fun χ _ => hPointLe χ)
  rw [listSumInt_mul_left, listSumInt_mul_left, hParsAF, hParsF, ← hNormAF, ← hNormF] at hSumLe
  have hPos : (0 : Int) < ((2 ^ 40 : Nat) : Int) := by decide
  rw [Int.mul_left_comm 16 (((2 ^ 40 : Nat) : Int)),
      Int.mul_left_comm (1024 * 1024 : Int) (((2 ^ 40 : Nat) : Int))] at hSumLe
  have hCancel := Int.le_of_mul_le_mul_left hSumLe hPos
  have h16 : ((4 : Nat) : Int) * ((4 : Nat) : Int) = 16 := rfl
  have h1024 : ((1 * 2 ^ 10 : Nat) : Int) * ((1 * 2 ^ 10 : Nat) : Int) = 1024 * 1024 := rfl
  rw [h16, h1024]; exact hCancel

/-- Monotonicity of `L2NormBound` in the denominator: `d2 ≤ d1 → L2NormBound G num d1 → L2NormBound G num d2`. -/
theorem L2NormBound_mono_den {N d num d1 d2 : Nat} (G : RotGraph N d)
    (hle : d2 ≤ d1) (hG : L2NormBound G num d1) : L2NormBound G num d2 := by
  intro f hf
  have hSq : (d2 : Int) * (d2 : Int) ≤ (d1 : Int) * (d1 : Int) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hSq (normSqInt_nonneg _)) (hG f hf)

/-- Vertex count of the `k`-th RVW expander: `rvwSize k = (2^40)^(k + 1) → ∞`. -/
def rvwSize : Nat → Nat
  | 0 => 2 ^ 40
  | k + 1 => rvwSize k * 2 ^ 40

theorem rvwSize_ge_base (k : Nat) : 2 ^ 40 ≤ rvwSize k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [rvwSize]
    have h1 : 1 ≤ 2 ^ 40 := by decide
    have h2 := Nat.mul_le_mul ih h1
    omega

theorem rvwSize_mod4 (k : Nat) : rvwSize k % 4 = 0 := by
  induction k with
  | zero => decide
  | succ k ih => simp only [rvwSize]; rw [Nat.mul_mod, ih]

theorem rvwSize_strict_mono (k : Nat) : rvwSize k < rvwSize (k + 1) := by
  simp only [rvwSize]
  have hPos : 0 < rvwSize k := Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 40) (rvwSize_ge_base k)
  have h2 : 1 < 2 ^ 40 := by decide
  have hM := Nat.mul_lt_mul_of_pos_left h2 hPos
  omega

/-- Type-safe index cast for `RotGraph` (uses named theorem equalities so kernel `whnf` never expands `List.finRange`). -/
def RotGraph.cast {N1 N2 d1 d2 : Nat} (hN : N1 = N2) (hd : d1 = d2) (G : RotGraph N1 d1) :
    RotGraph N2 d2 := by
  subst hN; subst hd; exact G

theorem L2NormBound_cast {N1 N2 d1 d2 num den : Nat} (hN : N1 = N2) (hd : d1 = d2)
    (G : RotGraph N1 d1) (hG : L2NormBound G num den) :
    L2NormBound (G.cast hN hd) num den := by
  subst hN; subst hd; exact hG

theorem pow2_10_mul : 2 ^ 10 * 2 ^ 10 = 2 ^ 20 := by rw [← Nat.pow_add]

theorem pow2_20_mul : 2 ^ 20 * 2 ^ 20 = 2 ^ 40 := by rw [← Nat.pow_add]

theorem pos_pow2_10 : 0 < 2 ^ 10 := Nat.pow_pos (by omega)

theorem pos_pow2_20 : 0 < 2 ^ 20 := Nat.pow_pos (by omega)

theorem pos_pow2_40 : 0 < 2 ^ 40 := Nat.pow_pos (by omega)

/-- **EXPLICIT INFINITE CONSTANT-DEGREE EXPANDER FAMILY (`rvwExpander`):**
    For EVERY `k : Nat`, `rvwExpander k : RotGraph (rvwSize k) (2 ^ 20)` has:
    - `rvwSize k = (2^40)^(k + 1)` vertices (strictly unbounded as `k → ∞`),
    - CONSTANT degree `2 ^ 20 = 1,048,576` independent of `k`,
    - Defined recursively via Reingold–Vadhan–Wigderson squaring + zig-zag with `LD(32, 8)`! -/
def rvwExpander : (k : Nat) → RotGraph (rvwSize k) (2 ^ 20)
  | 0 => (ld32Graph.square pos_pow2_10).cast rfl pow2_10_mul
  | k + 1 =>
    let Gsq : RotGraph (rvwSize k) (2 ^ 40) :=
      ((rvwExpander k).square pos_pow2_20).cast rfl pow2_20_mul
    (Gsq.zigzag ld32Graph pos_pow2_40 pos_pow2_10).cast rfl pow2_10_mul

theorem L2NormBound_congr_params {N d n1 n2 d1 d2 : Nat} (G : RotGraph N d)
    (hn : n1 = n2) (hd : d1 = d2) (hG : L2NormBound G n1 d1) : L2NormBound G n2 d2 := by
  subst hn; subst hd; exact hG

/-- **UNCONDITIONAL SPECTRAL GAP FOR ALL `k : Nat` (`rvwExpander_L2NormBound`):**
    EVERY graph `rvwExpander k` (`k = 0, 1, 2, ...`) satisfies `L2NormBound (rvwExpander k) 1 2`!
    (ZERO Mathlib, ZERO reals, ZERO unproved assumptions!) -/
theorem rvwExpander_L2NormBound (k : Nat) : L2NormBound (rvwExpander k) 1 2 := by
  induction k with
  | zero =>
    dsimp only [rvwExpander]
    have hSq16 : L2NormBound (ld32Graph.square pos_pow2_10) 1 16 :=
      L2NormBound_congr_params (ld32Graph.square pos_pow2_10) (by decide) (by decide)
        (L2NormBound_square ld32Graph pos_pow2_10 ld32Graph_L2NormBound)
    have h0 : L2NormBound (ld32Graph.square pos_pow2_10) 1 2 :=
      L2NormBound_mono_den (ld32Graph.square pos_pow2_10) (by decide : 2 ≤ 16) hSq16
    exact L2NormBound_cast rfl pow2_10_mul (ld32Graph.square pos_pow2_10) h0
  | succ k ih =>
    dsimp only [rvwExpander]
    let Gsq : RotGraph (rvwSize k) (2 ^ 40) :=
      ((rvwExpander k).square pos_pow2_20).cast rfl pow2_20_mul
    have hSqRaw : L2NormBound ((rvwExpander k).square pos_pow2_20) 1 4 :=
      L2NormBound_congr_params ((rvwExpander k).square pos_pow2_20) (by decide) (by decide)
        (L2NormBound_square (rvwExpander k) pos_pow2_20 ih)
    have hSq : L2NormBound Gsq 1 4 :=
      L2NormBound_cast rfl pow2_20_mul ((rvwExpander k).square pos_pow2_20) hSqRaw
    have hZZ : L2NormBound (Gsq.zigzag ld32Graph pos_pow2_40 pos_pow2_10) 1 2 :=
      L2NormBound_zigzag Gsq ld32Graph pos_pow2_40 pos_pow2_10 hSq ld32Graph_L2NormBound
    exact L2NormBound_cast rfl pow2_10_mul (Gsq.zigzag ld32Graph pos_pow2_40 pos_pow2_10) hZZ

/-- Exact count of `Exp3 m` assignments supported on a mask `S`: `3 ^ |S|`. -/
theorem countExp3_supported :
    ∀ {m : Nat} (S : Fin m → Bool),
      countBool (fun r0 : Exp3 m => (List.finRange m).all (fun e => S e || (r0 e == 0))) (allExp3 m) =
      3 ^ countBool S (List.finRange m)
  | 0, S => rfl
  | m + 1, S => by
    let p : Exp3 (m + 1) → Bool := fun r0 => (List.finRange (m + 1)).all (fun e => S e || (r0 e == 0))
    let pTl : Exp3 m → Bool := fun r0 => (List.finRange m).all (fun e => S e.succ || (r0 e == 0))
    have hSplit : countBool p (allExp3 (m + 1)) =
        countBool (fun r0 => p (consExp3 0 r0)) (allExp3 m) +
        countBool (fun r0 => p (consExp3 1 r0)) (allExp3 m) +
        countBool (fun r0 => p (consExp3 2 r0)) (allExp3 m) := by
      simp only [allExp3, countBool_append, countBool_map]
    have hEval : ∀ (v : Fin 3) (r0 : Exp3 m), p (consExp3 v r0) = ((S 0 || (v == 0)) && pTl r0) := by
      intro v r0; simp only [p, pTl, List.finRange_succ, List.all_cons, List.all_map]
      congr 1
    have hMapCongr : ∀ (q1 q2 : Exp3 m → Bool) (xs : List (Exp3 m)),
        (∀ x, q1 x = q2 x) → countBool q1 xs = countBool q2 xs := by
      intro q1 q2 xs h; induction xs with | nil => rfl | cons a tl ih => simp [countBool, h a, ih]
    have h0 : countBool (fun r0 => p (consExp3 0 r0)) (allExp3 m) = countBool pTl (allExp3 m) :=
      hMapCongr _ _ _ (fun r0 => by rw [hEval 0 r0]; simp)
    have h1 : countBool (fun r0 => p (consExp3 1 r0)) (allExp3 m) =
              if S 0 then countBool pTl (allExp3 m) else 0 := by
      cases hS0 : S 0 with
      | true =>
        simp only [↓reduceIte]; exact hMapCongr _ _ _ (fun r0 => by rw [hEval 1 r0, hS0]; simp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [countBool_eq_zero_iff]; intro r0 _; rw [hEval 1 r0, hS0]; rfl
    have h2 : countBool (fun r0 => p (consExp3 2 r0)) (allExp3 m) =
              if S 0 then countBool pTl (allExp3 m) else 0 := by
      cases hS0 : S 0 with
      | true =>
        simp only [↓reduceIte]; exact hMapCongr _ _ _ (fun r0 => by rw [hEval 2 r0, hS0]; simp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [countBool_eq_zero_iff]; intro r0 _; rw [hEval 2 r0, hS0]; rfl
    have hCntS : countBool S (List.finRange (m + 1)) =
                 (if S 0 then 1 else 0) + countBool (fun e : Fin m => S e.succ) (List.finRange m) := by
      rw [List.finRange_succ, countBool, countBool_map]
    have ih := countExp3_supported (fun e : Fin m => S e.succ)
    rw [hSplit, h0, h1, h2, hCntS]
    change (countBool pTl (allExp3 m)) + _ + _ = _
    rw [ih]
    cases S 0 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    | true =>
      simp only [↓reduceIte]
      have hPow : 3 ^ (1 + countBool (fun e : Fin m => S e.succ) (List.finRange m)) =
                  3 * 3 ^ countBool (fun e : Fin m => S e.succ) (List.finRange m) := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega

/-- **LINEAR CNF CLAUSE COUNT FOR BOUNDED-DEGREE `Mod3DirGraph` (`mod3TseitinCNF_size_linear`):**
    If every vertex has degree `≤ d`, then `(mod3TseitinCNF G).length ≤ mE + nV * 3 ^ d`! -/
theorem mod3TseitinCNF_size_linear {nV mE d : Nat} (G : Mod3DirGraph nV mE)
    (hMaxDeg : ∀ v : Fin nV, vertexDeg3 G v ≤ d) :
    (mod3TseitinCNF G).length ≤ mE + nV * 3 ^ d := by
  unfold mod3TseitinCNF
  rw [List.length_append]
  have hExcl : (mod3ExclusionClauses mE).length = mE := by
    unfold mod3ExclusionClauses; rw [List.length_map, List.length_finRange]
  rw [hExcl]
  have hVertLe : ∀ v : Fin nV, (mod3VertexClauses G v).length ≤ 3 ^ d := by
    intro v; unfold mod3VertexClauses
    rw [List.length_map]
    have hFiltLen : ∀ {α : Type} (q : α → Bool) (xs : List α), (xs.filter q).length = countBool q xs := by
      intro α q xs; induction xs with | nil => rfl | cons a tl ih => simp only [List.filter_cons, countBool]; cases q a <;> simp [ih] <;> omega
    rw [hFiltLen]
    have hLe1 : countBool (fun r0 => (List.finRange mE).all (fun e => isInc3 G v e || (r0 e == 0)) &&
                                     (dotF3 (dirInc G v) r0 != G.charge v)) (allExp3 mE) ≤
                countBool (fun r0 => (List.finRange mE).all (fun e => isInc3 G v e || (r0 e == 0))) (allExp3 mE) :=
      countBool_le_of_imp _ _ (allExp3 mE) (fun r0 _ h => (Bool.and_eq_true _ _ ▸ h).1)
    have hCnt := countExp3_supported (isInc3 G v)
    have hPowLe : 3 ^ vertexDeg3 G v ≤ 3 ^ d := by
      have hMono : ∀ a b : Nat, a ≤ b → 3 ^ a ≤ 3 ^ b := by
        intro a b hab; induction hab with
        | refl => exact Nat.le_refl _
        | step _ ih => rw [Nat.pow_succ]; omega
      exact hMono (vertexDeg3 G v) d (hMaxDeg v)
    unfold vertexDeg3 at hPowLe
    omega
  have hFlatLe : ∀ {α β : Type} (f : α → List β) (xs : List α) (M : Nat),
      (∀ x ∈ xs, (f x).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M := by
    intro α β f xs M hM; induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hM a (List.Mem.head _)
      have h2 := ih (fun y hy => hM y (List.Mem.tail _ hy))
      have hMul : (tl.length + 1) * M = tl.length * M + M := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  have hF := hFlatLe (mod3VertexClauses G) (List.finRange nV) (3 ^ d) (fun v _ => hVertLe v)
  rw [List.length_finRange] at hF; omega

/-- Concrete degree constant `dExp := 2 ^ 20 = 1,048,576` (kept as a separate named def to avoid literal-exponent warnings). -/
def dExp : Nat := 2 ^ 20

/-- The explicit `k`-th directed `Mod_3`-Tseitin expander graph & CNF family! -/
def rvwMod3Graph (k : Nat) := rotGraphToMod3 (rvwExpander k)

def rvwMod3CNF (k : Nat) := mod3TseitinCNF (rvwMod3Graph k)

theorem rvwMod3CNF_unsat (k : Nat) :
    ∀ a : BitVecN (2 * (rotGraphEdges (rvwExpander k)).length),
      ∃ C ∈ rvwMod3CNF k, evalBoolClause C a = false := by
  refine mod3TseitinCNF_unsat (rvwMod3Graph k) ?_
  have hN : 1 ≤ rvwSize k := Nat.le_trans (by decide : 1 ≤ 2 ^ 40) (rvwSize_ge_base k)
  have hCh : listSumF3 (rvwMod3Graph k).charge (List.finRange (rvwSize k)) = 1 := by
    change listSumF3 (fun v : Fin (rvwSize k) => if v.val = 0 then (1 : Fin 3) else 0) (List.finRange (rvwSize k)) = 1
    have hUniq : ∀ xs : List (Fin (rvwSize k)), xs.Nodup → (⟨0, by omega⟩ : Fin (rvwSize k)) ∈ xs →
        listSumF3 (fun v : Fin (rvwSize k) => if v.val = 0 then (1 : Fin 3) else 0) xs = 1 := by
      intro xs hnd h0; induction xs with
      | nil => nomatch h0
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd; simp only [listSumF3]
        by_cases ha : a.val = 0
        · have haEq : a = ⟨0, by omega⟩ := Fin.ext ha
          have hNotRest : (⟨0, by omega⟩ : Fin (rvwSize k)) ∉ rest := haEq ▸ hnd.1
          simp only [ha, ↓reduceIte]
          have hRest0 : ∀ ys : List (Fin (rvwSize k)), (⟨0, by omega⟩ : Fin (rvwSize k)) ∉ ys →
              listSumF3 (fun v : Fin (rvwSize k) => if v.val = 0 then (1 : Fin 3) else 0) ys = 0 := by
            intro ys hna; induction ys with
            | nil => rfl
            | cons b tl iht =>
              have hbv : b.val ≠ 0 := fun h => by
                have hbEq : b = ⟨0, by omega⟩ := Fin.ext h
                exact hna (hbEq ▸ List.Mem.head _)
              simp only [listSumF3, hbv, ↓reduceIte, addF3_zero_left]
              exact iht (fun h => hna (List.Mem.tail _ h))
          rw [hRest0 rest hNotRest, addF3_zero_right]
        · simp only [ha, ↓reduceIte, addF3_zero_left]
          cases h0 with
          | head => exact absurd rfl ha
          | tail _ ht => exact ih hnd.2 ht
    exact hUniq (List.finRange (rvwSize k)) (List.nodup_finRange _) (List.mem_finRange _)
  rw [hCh]; decide

theorem rvwMod3CNF_const_width (k : Nat) :
    ∀ C ∈ rvwMod3CNF k, C.length ≤ 2 * dExp :=
  mod3TseitinCNF_width_le (rvwMod3Graph k)
    (rotGraphToMod3_vertexDeg_le (rvwExpander k) (by decide)) (by decide)

theorem rvwMod3CNF_linear_vars (k : Nat) :
    262140 * rvwSize k ≤ (rotGraphEdges (rvwExpander k)).length ∧
    (rotGraphEdges (rvwExpander k)).length ≤ 524288 * rvwSize k := by
  have hN := rvwSize_ge_base k
  have hNVal : 1099511627776 ≤ rvwSize k := by
    have h40 : (2 ^ 40 : Nat) = 1099511627776 := by decide
    omega
  have hLow : 1048576 * (rvwSize k - 1) ≤ 4 * (rotGraphEdges (rvwExpander k)).length :=
    rotGraphToMod3_edgeCount_lower (rvwExpander k) (by decide) (rvwExpander_L2NormBound k) (by omega)
  have hUp : 2 * (rotGraphEdges (rvwExpander k)).length ≤ rvwSize k * 1048576 :=
    rotGraphToMod3_edgeCount_upper (rvwExpander k) (by decide)
  omega

theorem rvwMod3CNF_linear_size (k : Nat) :
    (rvwMod3CNF k).length ≤ (rotGraphEdges (rvwExpander k)).length + rvwSize k * 3 ^ dExp :=
  mod3TseitinCNF_size_linear (rvwMod3Graph k)
    (rotGraphToMod3_vertexDeg_le (rvwExpander k) (by decide))

/-- **Explicit constant-width linear-size CNF exponential lower bound for bounded-top-fan-in
    (`1 ≤ t ≤ 1000`) mixed bipolar depth-3 semantic systems `Π_3^⊕(t) ∪ Σ_3^⊕(t)`
    (`explicit_constant_width_linear_cnf_bipolar_depth3_exponential_all_k`):**
    For EVERY `k : Nat` (`N_k = (2^40)^(k+1) → ∞`) and EVERY top fan-in `1 ≤ t ≤ 1000`,
    EVERY completely unrestricted `SemanticDagProof` refutation of the explicit
    semantically-UNSAT, constant-width (`≤ 2 * 2^20`), linear-size (`O(N_k)` clauses,
    `Θ(N_k)` variables) CNF `rvwMod3CNF k` whose lines are arbitrary mixes of
    `Π_3^⊕(t)` (`CNF ∘ XOR`) and `Σ_3^⊕(t)` (`DNF ∘ XOR`) with ARBITRARY bottom fan-in
    satisfies the **100% ASSUMPTION-FREE EXPONENTIAL SIZE LOWER BOUND**:
      **`104858 ^ (4 * rvwSize k) ≤ pf.size * t * 104857 ^ (4 * rvwSize k)`**!
    (ZERO expander assumptions, ZERO spanning-tree assumptions, ZERO `PolyLinIndepMod`
    assumptions, ZERO Mathlib, ZERO reals, ZERO custom axioms!) -/
theorem explicit_constant_width_linear_cnf_bipolar_depth3_exponential_all_k
    (k t : Nat) (ht1 : 1 ≤ t) (htMax : t ≤ 1000)
    (pf : SemanticDagProof (cnfPolys (rvwMod3CNF k)))
    (rep : Fin pf.lines.length → BipolarDepth3Line (2 * (rotGraphEdges (rvwExpander k)).length))
    (hRepEval : ∀ i, pf.lines.get i = (rep i).eval)
    (hRepFanIn : ∀ i, (rep i).topFanIn ≤ t) :
    104858 ^ (4 * rvwSize k) ≤ pf.size * t * 104857 ^ (4 * rvwSize k) := by
  let G := rvwMod3Graph k
  let N := rvwSize k
  let mE := (rotGraphEdges (rvwExpander k)).length
  have hNBase : 1099511627776 ≤ N := by
    have h1 := rvwSize_ge_base k
    have h40 : (2 ^ 40 : Nat) = 1099511627776 := by decide
    omega
  have hSpec := rvwExpander_L2NormBound k
  have hEdgeBounds := rvwMod3CNF_linear_vars k
  have hEdgeLow : 262140 * N ≤ mE := hEdgeBounds.1
  have hEdgeUp : mE ≤ 524288 * N := hEdgeBounds.2
  have hdVal : (2 ^ 20 : Nat) = 1048576 := by decide
  -- 1. Construct explicit spanning tree `T` with `m_c = mE - (N - 1)` chords
  have hCutPos : ∀ S : BitVecN N, 0 < maskWeight S → maskWeight S < N → 0 < cutSize3 G S := by
    intro S hPos hLt
    have hCut := rotGraphToMod3_cutSize_lower (rvwExpander k) (by decide) hSpec S
    have hProd : 0 < 2 ^ 20 * maskWeight S * (rvwSize k - maskWeight S) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hPos) (by dsimp only [N] at hLt; omega)
    by_cases h0 : cutSize3 G S = 0
    · dsimp only [G, rvwMod3Graph] at h0
      rw [h0, Nat.mul_zero] at hCut; omega
    · omega
  rcases exists_spanning_tree_of_cut_pos G (by omega) hCutPos with ⟨T, hTConn, hMcEq⟩
  -- 2. Boundary expansion `BoundaryExpander G (N / 4) (2 * (D + 1))`
  let K := N / 4
  let D := 49150 * N
  let D_M := 10 * N
  let δ := (49000 / (3 * t)) * N
  have hExpRaw := rotGraphToMod3_boundaryExpander (rvwExpander k) (by decide) hSpec
    (by omega) (rvwSize_mod4 k) (by decide)
  have hExp : BoundaryExpander G K (2 * (D + 1)) := by
    intro S hKLo hKHi
    have hB : 98304 * N < cutSize3 G S := hExpRaw S hKLo hKHi
    have hLe : 2 * (D + 1) ≤ 98304 * N := by dsimp only [D]; omega
    exact Nat.lt_of_le_of_lt hLe hB
  -- 3. Verify all arithmetic parameter inequalities for `1 ≤ t ≤ 1000`
  have h3tQ : (3 * t) * (49000 / (3 * t)) ≤ 49000 := Nat.mul_div_le 49000 (3 * t)
  have hQGe16 : 16 ≤ 49000 / (3 * t) := by
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 3 * t)).mpr (by omega)
  have hQLe : 49000 / (3 * t) ≤ 49000 := Nat.div_le_self 49000 (3 * t)
  have h3tDelta : 3 * (t * δ) ≤ 49000 * N := by
    have hAssoc : 3 * (t * δ) = ((3 * t) * (49000 / (3 * t))) * N := by dsimp only [δ]; ac_rfl
    rw [hAssoc]; exact Nat.mul_le_mul_right N h3tQ
  have hDeltaGe : 16 * N ≤ δ := Nat.mul_le_mul_right N hQGe16
  have hDeltaLe : δ ≤ 49000 * N := Nat.mul_le_mul_right N hQLe
  have hD3 : D_M + 3 * (t * δ) ≤ D := by dsimp only [D_M, D]; omega
  have hDw : D_M + t * δ + 2 * 2 ^ 20 ≤ D := by
    have htLe : t * δ ≤ 3 * (t * δ) := by omega
    rw [hdVal]; dsimp only [D_M, D]; omega
  have hDMmc : D_M ≤ ((List.finRange mE).filter (fun e => !(T e))).length := by
    rw [hMcEq]; dsimp only [D_M]; omega
  have hGapPos : 2 * mE - (δ + 1) ≤ 2 * ((List.finRange mE).filter (fun e => !(T e))).length - D_M := by
    rw [hMcEq]; dsimp only [D_M]; omega
  have hGapFit : D_M + (((2 * ((List.finRange mE).filter (fun e => !(T e))).length - D_M) -
                        (2 * mE - (δ + 1)))) ≤
                 2 * ((List.finRange mE).filter (fun e => !(T e))).length - D_M := by
    rw [hMcEq]; dsimp only [D_M]; omega
  -- 4. Apply the `Mod_3`-Tseitin chord-basis lower bound
  have hMain := mod3_tseitin_bipolar_depth3_exponential_zero_gap G T hTConn
    (by dsimp only [K]; omega) (by dsimp only [K]; omega) hExp
    (by decide : 1 ≤ 2 ^ 20) (rotGraphToMod3_vertexDeg_le (rvwExpander k) (by decide))
    (by rw [hdVal]; dsimp only [D]; omega)
    hD3 hDw hDMmc hGapFit hGapPos pf rep hRepEval hRepFanIn
  -- 5. Extract clean parameter-free exponential base `104858 / 104857` to exponent `4 * N`
  dsimp only at hMain
  let m_c := ((List.finRange mE).filter (fun e => !(T e))).length
  let gap := (2 * m_c - D_M) - (2 * mE - (δ + 1))
  have hMcVal : m_c = mE - (N - 1) := hMcEq
  have hGapGe : 4 * N ≤ gap := by dsimp only [gap, D_M]; rw [hMcVal]; omega
  have hBaseRatio : 104858 * (2 * m_c - D_M) ≤ 104857 * (2 * m_c) := by
    dsimp only [D_M]; rw [hMcVal]; omega
  have hPowMul : ∀ a b e : Nat, (a * b) ^ e = a ^ e * b ^ e := fun a b e => Nat.mul_pow a b e
  have hRatioPow : 104858 ^ (4 * N) * (2 * m_c - D_M) ^ (4 * N) ≤
                   104857 ^ (4 * N) * (2 * m_c) ^ (4 * N) := by
    rw [← hPowMul, ← hPowMul]; exact pow_le_pow_base hBaseRatio
  have hRemPow : (2 * m_c - D_M) ^ (gap - 4 * N) ≤ (2 * m_c) ^ (gap - 4 * N) :=
    pow_le_pow_base (by omega)
  have hGapSplit : 4 * N + (gap - 4 * N) = gap := by omega
  have hStep1 : 104858 ^ (4 * N) * (2 * m_c - D_M) ^ gap ≤ 104857 ^ (4 * N) * (2 * m_c) ^ gap := by
    rw [← hGapSplit, Nat.pow_add, Nat.pow_add]
    calc 104858 ^ (4 * N) * ((2 * m_c - D_M) ^ (4 * N) * (2 * m_c - D_M) ^ (gap - 4 * N))
        = (104858 ^ (4 * N) * (2 * m_c - D_M) ^ (4 * N)) * (2 * m_c - D_M) ^ (gap - 4 * N) := by ac_rfl
      _ ≤ (104857 ^ (4 * N) * (2 * m_c) ^ (4 * N)) * (2 * m_c) ^ (gap - 4 * N) :=
          Nat.mul_le_mul hRatioPow hRemPow
      _ = 104857 ^ (4 * N) * ((2 * m_c) ^ (4 * N) * (2 * m_c) ^ (gap - 4 * N)) := by ac_rfl
  have hChain : 104858 ^ (4 * N) * (2 * m_c - D_M) ^ gap ≤
                (pf.size * t * 104857 ^ (4 * N)) * (2 * m_c - D_M) ^ gap := by
    calc 104858 ^ (4 * N) * (2 * m_c - D_M) ^ gap
        ≤ 104857 ^ (4 * N) * (2 * m_c) ^ gap := hStep1
      _ ≤ 104857 ^ (4 * N) * (pf.size * t * (2 * m_c - D_M) ^ gap) := Nat.mul_le_mul_left _ hMain
      _ = (pf.size * t * 104857 ^ (4 * N)) * (2 * m_c - D_M) ^ gap := by ac_rfl
  have hPosBase : 0 < (2 * m_c - D_M) ^ gap :=
    Nat.pow_pos (by dsimp only [D_M]; rw [hMcVal]; omega)
  exact Nat.le_of_mul_le_mul_right hChain hPosBase

/-- Pure-`Nat` Bernoulli lower bound: `(a + m + 1) * a^m ≤ (a + 1)^(m + 1)`. -/
theorem bernoulli_nat_succ (a : Nat) :
    ∀ m : Nat, (a + m + 1) * a ^ m ≤ (a + 1) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_nat_succ a m
    have hEqL : (a + (m + 1) + 1) * a = a * a + m * a + 2 * a := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hEqR : (a + 1) * (a + m + 1) = a * a + m * a + 2 * a + m + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm a m]; omega
    have hCoeff : (a + (m + 1) + 1) * a ≤ (a + 1) * (a + m + 1) := by omega
    have hPowSucc : a ^ (m + 1) = a * a ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hPowR : (a + 1) ^ (m + 2) = (a + 1) * (a + 1) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hPowSucc, hPowR, ← Nat.mul_assoc]
    calc ((a + (m + 1) + 1) * a) * a ^ m
        ≤ ((a + 1) * (a + m + 1)) * a ^ m := Nat.mul_le_mul_right _ hCoeff
      _ = (a + 1) * ((a + m + 1) * a ^ m) := Nat.mul_assoc _ _ _
      _ ≤ (a + 1) * (a + 1) ^ (m + 1) := Nat.mul_le_mul_left _ ih

theorem bernoulli_pow2_lower (a : Nat) (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have h := bernoulli_nat_succ a (a - 1)
  have hEq : a - 1 + 1 = a := by omega
  have h2a : a + (a - 1) + 1 = 2 * a := by omega
  rw [hEq, h2a] at h
  have h1 : a ^ (a - 1 + 1) = a * a ^ (a - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hEq] at h1
  have hPow : 2 * a ^ a = (2 * a) * a ^ (a - 1) := by rw [h1, Nat.mul_assoc]
  rwa [hPow]

theorem pow2_le_ratio_pow (a q E : Nat) (ha : 1 ≤ a) (hAq : a * q ≤ E) :
    2 ^ q * a ^ E ≤ (a + 1) ^ E := by
  have hBase := bernoulli_pow2_lower a ha
  have hPowQ : (2 * a ^ a) ^ q ≤ ((a + 1) ^ a) ^ q := pow_le_pow_base hBase
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hPowQ
  have hRem : a ^ (E - a * q) ≤ (a + 1) ^ (E - a * q) := pow_le_pow_base (by omega)
  have hSplit : a * q + (E - a * q) = E := by omega
  rw [← hSplit, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul hPowQ hRem

/-- **Explicit base-2 exponential lower bound for bounded-top-fan-in (`1 ≤ t ≤ 1000`)
    mixed bipolar depth-3 semantic systems `Π_3^⊕(t) ∪ Σ_3^⊕(t)`
    (`explicit_constant_width_linear_cnf_bipolar_depth3_base2_exponential_all_k`):**
    For EVERY `k : Nat`, EVERY `1 ≤ t ≤ 1000`, and EVERY completely unrestricted mixed
    `Π_3^⊕(t) ∪ Σ_3^⊕(t)` refutation `pf` of `rvwMod3CNF k`:
      **`2 ^ (rvwSize k / 26215) ≤ pf.size * t`**! -/
theorem explicit_constant_width_linear_cnf_bipolar_depth3_base2_exponential_all_k
    (k t : Nat) (ht1 : 1 ≤ t) (htMax : t ≤ 1000)
    (pf : SemanticDagProof (cnfPolys (rvwMod3CNF k)))
    (rep : Fin pf.lines.length → BipolarDepth3Line (2 * (rotGraphEdges (rvwExpander k)).length))
    (hRepEval : ∀ i, pf.lines.get i = (rep i).eval)
    (hRepFanIn : ∀ i, (rep i).topFanIn ≤ t) :
    2 ^ (rvwSize k / 26215) ≤ pf.size * t := by
  have hMain := explicit_constant_width_linear_cnf_bipolar_depth3_exponential_all_k
    k t ht1 htMax pf rep hRepEval hRepFanIn
  have hAq : 104857 * (rvwSize k / 26215) ≤ 4 * rvwSize k := by
    have h1 := Nat.mul_div_le (rvwSize k) 26215
    omega
  have hBern := pow2_le_ratio_pow 104857 (rvwSize k / 26215) (4 * rvwSize k) (by omega) hAq
  have hChain : 2 ^ (rvwSize k / 26215) * 104857 ^ (4 * rvwSize k) ≤
                (pf.size * t) * 104857 ^ (4 * rvwSize k) :=
    Nat.le_trans hBern hMain
  exact Nat.le_of_mul_le_mul_right hChain (Nat.pow_pos (by omega))

/-- The explicit `Mod_3`-Tseitin CNF family `rvwMod3CNF k` encoded as `Res(⊕)` linear clauses. -/
def rvwMod3LinCNF (k : Nat) : List (LinClause (2 * (rotGraphEdges (rvwExpander k)).length)) :=
  (rvwMod3CNF k).map boolClauseToLinClause

/-- Every unrestricted general DAG-like `Res(⊕)` refutation (`DagResXor`) induces a
    `SemanticDagProof` of the exact same size whose lines are `Π_3^⊕(1)` (`topFanIn = 1`). -/
def dagResXor_to_semanticDagProof {n : Nat} {Φ : List (BoolClause n)}
    (pf : DagResXor (Φ.map boolClauseToLinClause)) : SemanticDagProof (cnfPolys Φ) where
  lines := pf.lines.map evalLinClause
  nonempty := by rw [List.length_map]; exact pf.nonempty
  valid := fun k => by
    have hLenMap : (pf.lines.map evalLinClause).length = pf.lines.length := List.length_map ..
    have hk : k.val < pf.lines.length := by have h := k.isLt; omega
    let k0 : Fin pf.lines.length := ⟨k.val, hk⟩
    have hGetK : (pf.lines.map evalLinClause).get k = evalLinClause (pf.lines.get k0) := by
      simp [List.get_eq_getElem, List.getElem_map, k0]
    rw [hGetK]
    cases hStep : pf.valid k0 with
    | axiomStep hMem =>
      rw [List.mem_map] at hMem
      rcases hMem with ⟨B, hBmem, hBeq⟩
      refine SemanticDagStep.axiomStep (boolClausePoly B) (List.mem_map.mpr ⟨B, hBmem, rfl⟩) (fun x hx => ?_)
      rw [← hBeq, evalLinClause_boolClauseToLinClause] at hx
      rw [polyEval_boolClausePoly, hx]; rfl
    | weakenStep j hj hEnt =>
      have hj' : j.val < (pf.lines.map evalLinClause).length := by rw [List.length_map]; exact j.isLt
      refine SemanticDagStep.inferStep ⟨j.val, hj'⟩ ⟨j.val, hj'⟩ hj hj (fun x h1 _ => ?_)
      have hGetJ : (pf.lines.map evalLinClause).get ⟨j.val, hj'⟩ = evalLinClause (pf.lines.get j) := by
        simp [List.get_eq_getElem, List.getElem_map]
      rw [hGetJ] at h1
      exact hEnt x h1
    | resolveStep ℓ i j hi hj hLeft hRight =>
      have hi' : i.val < (pf.lines.map evalLinClause).length := by rw [List.length_map]; exact i.isLt
      have hj' : j.val < (pf.lines.map evalLinClause).length := by rw [List.length_map]; exact j.isLt
      refine SemanticDagStep.inferStep ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hi hj (fun x h1 h2 => ?_)
      have hGetI : (pf.lines.map evalLinClause).get ⟨i.val, hi'⟩ = evalLinClause (pf.lines.get i) := by
        simp [List.get_eq_getElem, List.getElem_map]
      have hGetJ : (pf.lines.map evalLinClause).get ⟨j.val, hj'⟩ = evalLinClause (pf.lines.get j) := by
        simp [List.get_eq_getElem, List.getElem_map]
      rw [hGetI] at h1; rw [hGetJ] at h2
      cases hC : evalLinClause (pf.lines.get k0) x with
      | true => rfl
      | false =>
        cases hL : evalLinEq ℓ x with
        | false => have := hLeft x hC hL; rw [this] at h1; cases h1
        | true => have := hRight x hC hL; rw [this] at h2; cases h2
  final_false := fun x => by
    have hLen : (pf.lines.map evalLinClause).length = pf.lines.length := List.length_map ..
    have hGet : (pf.lines.map evalLinClause).get ⟨(pf.lines.map evalLinClause).length - 1, by have := pf.nonempty; omega⟩ =
                evalLinClause (pf.lines.get ⟨pf.lines.length - 1, by have := pf.nonempty; omega⟩) := by
      simp [List.get_eq_getElem, List.getElem_map, hLen]
    rw [hGet, pf.final_empty]; rfl

/-- **UNCONDITIONAL GENERAL UNRESTRICTED DAG-LIKE `Res(⊕)` EXPONENTIAL SIZE LOWER BOUND
    (`unconditional_general_dag_res_xor_exponential_lower_bound_all_k`):**
    For EVERY `k : Nat`, EVERY completely unrestricted general DAG-like `Res(⊕)` refutation
    `pf : DagResXor (rvwMod3LinCNF k)` of the explicit semantically-UNSAT, constant-width
    (`≤ 2 * 2^20`), linear-size CNF `rvwMod3CNF k` (ZERO depth restriction, ZERO forgetting
    restriction, ZERO regularity restriction, ZERO width/rank restriction!) satisfies:
      **`2 ^ (rvwSize k / 26215) ≤ pf.size`** (`= 2 ^ Ω(n_k)` where `n_k = Θ(rvwSize k)`)! -/
theorem unconditional_general_dag_res_xor_exponential_lower_bound_all_k (k : Nat)
    (pf : DagResXor (rvwMod3LinCNF k)) :
    2 ^ (rvwSize k / 26215) ≤ pf.size := by
  let spf := dagResXor_to_semanticDagProof pf
  have hSize : spf.size = pf.size := by
    unfold SemanticDagProof.size DagResXor.size spf dagResXor_to_semanticDagProof
    exact List.length_map ..
  let rep : Fin spf.lines.length → BipolarDepth3Line (2 * (rotGraphEdges (rvwExpander k)).length) :=
    fun i => .cnfXor [pf.lines.get ⟨i.val, by have h := i.isLt; simp [spf, dagResXor_to_semanticDagProof] at h; exact h⟩]
  have hRepEval : ∀ i : Fin spf.lines.length, spf.lines.get i = (rep i).eval := by
    intro i; funext x
    have hiLt : i.val < (pf.lines.map evalLinClause).length := i.isLt
    have hGet : (pf.lines.map evalLinClause).get ⟨i.val, hiLt⟩ =
        evalLinClause (pf.lines.get ⟨i.val, by rw [List.length_map] at hiLt; exact hiLt⟩) := by
      simp [List.get_eq_getElem, List.getElem_map]
    change (pf.lines.map evalLinClause).get ⟨i.val, hiLt⟩ x = _
    rw [hGet]
    simp only [rep, BipolarDepth3Line.eval, List.all_cons, List.all_nil, Bool.and_true]
  have hRepFanIn : ∀ i : Fin spf.lines.length, (rep i).topFanIn ≤ 1 := fun _ => Nat.le_refl 1
  have hBound := explicit_constant_width_linear_cnf_bipolar_depth3_base2_exponential_all_k
    k 1 (by decide) (by decide) spf rep hRepEval hRepFanIn
  rw [Nat.mul_one, hSize] at hBound
  exact hBound

-- ============================================================================
-- SEMANTIC COMPLETENESS & NON-VACUITY OF `DagResXor` AND `SemanticDagProof`
-- ============================================================================

/-- Clause forbidding all assignments that agree with `a` on coordinates `i < d`. -/
def prefixClause {n : Nat} (a : BitVecN n) (d : Nat) : LinClause n :=
  ((List.finRange n).filter (fun i => decide (i.val < d))).map
    (fun i => ⟨setBit (zeroVec n) i true, !(a i)⟩)

theorem prefixClause_zero {n : Nat} (a : BitVecN n) : prefixClause a 0 = [] := by
  unfold prefixClause
  have hFilt : ∀ xs : List (Fin n), xs.filter (fun i => decide (i.val < 0)) = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.filter_cons, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
  rw [hFilt]; rfl

theorem evalLinClause_prefixClause_false_iff {n : Nat} (a x : BitVecN n) (d : Nat) :
    evalLinClause (prefixClause a d) x = false ↔ ∀ i : Fin n, i.val < d → x i = a i := by
  unfold evalLinClause prefixClause
  have hAnyFalse : ∀ (xs : List (Fin n)),
      (xs.map (fun i => ⟨setBit (zeroVec n) i true, !(a i)⟩ : Fin n → LinEq n)).any
        (fun e => evalLinEq e x) = false ↔
      ∀ i ∈ xs, x i = a i := by
    intro xs; induction xs with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff, ih, List.mem_cons]
      have hLit : evalLinEq ⟨setBit (zeroVec n) i true, !(a i)⟩ x = false ↔ x i = a i := by
        unfold evalLinEq; dsimp only
        rw [dotF2_comm, dotF2_unit_right]
        cases x i <;> cases a i <;> decide
      rw [hLit]
      constructor
      · intro ⟨h1, h2⟩ j hj
        rcases hj with rfl | ht
        · exact h1
        · exact h2 j ht
      · intro h; exact ⟨h i (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩
  rw [hAnyFalse]
  constructor
  · intro h i hid
    exact h i (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hid⟩)
  · intro h i hi
    have hF := List.mem_filter.mp hi
    exact h i (of_decide_eq_true hF.2)

/-- Valid `DagResXor` derivation ending at an arbitrary target linear clause `goal`. -/
structure DagDeriv {n : Nat} (Φ : List (LinClause n)) (goal : LinClause n) where
  lines : List (LinClause n)
  nonempty : 0 < lines.length
  valid : ∀ k : Fin lines.length, DagStep Φ lines k.val (lines.get k)
  last_eq : lines.get ⟨lines.length - 1, by omega⟩ = goal

/-- Two-line derivation of any clause `goal` semantically entailed by an axiom `C ∈ Φ`. -/
def dagDeriv_weaken_axiom {n : Nat} {Φ : List (LinClause n)} (C goal : LinClause n)
    (hC : C ∈ Φ) (hEnt : ∀ x : BitVecN n, evalLinClause C x = true → evalLinClause goal x = true) :
    DagDeriv Φ goal where
  lines := [C, goal]
  nonempty := by simp
  valid := fun k => by
    rcases k with ⟨v, hv⟩
    match v with
    | 0 => exact DagStep.axiomStep hC
    | 1 => exact DagStep.weakenStep ⟨0, by simp⟩ Nat.zero_lt_one hEnt
  last_eq := rfl

/-- Concatenate two valid `DagDeriv` proofs and append their resolvent `goal` on pivot `ℓ`. -/
def dagDeriv_resolve {n : Nat} {Φ : List (LinClause n)} {C0 C1 : LinClause n}
    (D0 : DagDeriv Φ C0) (D1 : DagDeriv Φ C1) (goal : LinClause n) (ℓ : LinEq n)
    (hLeft : ∀ x : BitVecN n, evalLinClause goal x = false → evalLinEq ℓ x = false →
      evalLinClause C0 x = false)
    (hRight : ∀ x : BitVecN n, evalLinClause goal x = false → evalLinEq ℓ x = true →
      evalLinClause C1 x = false) :
    DagDeriv Φ goal where
  lines := D0.lines ++ D1.lines ++ [goal]
  nonempty := by simp; omega
  valid := fun k => by
    let L := D0.lines ++ D1.lines ++ [goal]
    have hLen : L.length = D0.lines.length + D1.lines.length + 1 := by
      simp [L, List.length_append]; omega
    have hGet0 : ∀ (j : Fin D0.lines.length),
        L.get ⟨j.val, by have := j.isLt; omega⟩ = D0.lines.get j := by
      intro j
      simp only [L, List.get_eq_getElem]
      have hj1 : j.val < (D0.lines ++ D1.lines).length := by
        rw [List.length_append]; have := j.isLt; omega
      rw [List.getElem_append_left hj1, List.getElem_append_left j.isLt]
    have hGet1 : ∀ (j : Fin D1.lines.length),
        L.get ⟨D0.lines.length + j.val, by have := j.isLt; omega⟩ = D1.lines.get j := by
      intro j
      simp only [L, List.get_eq_getElem]
      have hj1 : D0.lines.length + j.val < (D0.lines ++ D1.lines).length := by
        rw [List.length_append]; have := j.isLt; omega
      rw [List.getElem_append_left hj1,
          List.getElem_append_right (Nat.le_add_right D0.lines.length j.val)]
      have hSub : D0.lines.length + j.val - D0.lines.length = j.val := by omega
      simp [hSub]
    have hGetLast : L.get ⟨D0.lines.length + D1.lines.length, by omega⟩ = goal := by
      simp only [L, List.get_eq_getElem]
      have hLe : (D0.lines ++ D1.lines).length ≤ D0.lines.length + D1.lines.length := by
        rw [List.length_append]; exact Nat.le_refl _
      rw [List.getElem_append_right hLe]
      simp
    have hkLtL : k.val < L.length := k.isLt
    by_cases hk0 : k.val < D0.lines.length
    · let k0 : Fin D0.lines.length := ⟨k.val, hk0⟩
      have hEqK : L.get k = D0.lines.get k0 := by
        have hFin : k = ⟨k0.val, by dsimp only [k0]; omega⟩ := Fin.ext rfl
        rw [hFin]; exact hGet0 k0
      change DagStep Φ L k.val (L.get k)
      rw [hEqK]
      cases hS : D0.valid k0 with
      | axiomStep hMem => exact DagStep.axiomStep hMem
      | weakenStep j hj hEnt =>
        exact DagStep.weakenStep ⟨j.val, by have := j.isLt; omega⟩ hj
          (fun x hx => by rw [hGet0 j] at hx; exact hEnt x hx)
      | resolveStep ℓ' i j hi hj hL' hR' =>
        exact DagStep.resolveStep ℓ'
          ⟨i.val, by have := i.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ hi hj
          (fun x h1 h2 => by rw [hGet0 i]; exact hL' x h1 h2)
          (fun x h1 h2 => by rw [hGet0 j]; exact hR' x h1 h2)
    · by_cases hk1 : k.val < D0.lines.length + D1.lines.length
      · let k1 : Fin D1.lines.length := ⟨k.val - D0.lines.length, by omega⟩
        have hEqK : L.get k = D1.lines.get k1 := by
          have hFin : k = ⟨D0.lines.length + k1.val, by dsimp only [k1]; omega⟩ := Fin.ext (by dsimp only [k1]; omega)
          rw [hFin]; exact hGet1 k1
        change DagStep Φ L k.val (L.get k)
        rw [hEqK]
        cases hS : D1.valid k1 with
        | axiomStep hMem => exact DagStep.axiomStep hMem
        | weakenStep j hj hEnt =>
          have hj' : D0.lines.length + j.val < k.val := by dsimp only [k1] at hj; omega
          exact DagStep.weakenStep ⟨D0.lines.length + j.val, by have := j.isLt; omega⟩ hj'
            (fun x hx => by rw [hGet1 j] at hx; exact hEnt x hx)
        | resolveStep ℓ' i j hi hj hL' hR' =>
          have hi' : D0.lines.length + i.val < k.val := by dsimp only [k1] at hi; omega
          have hj' : D0.lines.length + j.val < k.val := by dsimp only [k1] at hj; omega
          exact DagStep.resolveStep ℓ'
            ⟨D0.lines.length + i.val, by have := i.isLt; omega⟩
            ⟨D0.lines.length + j.val, by have := j.isLt; omega⟩ hi' hj'
            (fun x h1 h2 => by rw [hGet1 i]; exact hL' x h1 h2)
            (fun x h1 h2 => by rw [hGet1 j]; exact hR' x h1 h2)
      · have hkLast : k.val = D0.lines.length + D1.lines.length := by omega
        have hEqK : L.get k = goal := by
          have hFin : k = ⟨D0.lines.length + D1.lines.length, by omega⟩ := Fin.ext hkLast
          rw [hFin]; exact hGetLast
        change DagStep Φ L k.val (L.get k)
        rw [hEqK]
        have hP0 := D0.nonempty
        have hP1 := D1.nonempty
        let i0 : Fin D0.lines.length := ⟨D0.lines.length - 1, by omega⟩
        let j1 : Fin D1.lines.length := ⟨D1.lines.length - 1, by omega⟩
        exact DagStep.resolveStep ℓ
          ⟨i0.val, by have := i0.isLt; omega⟩
          ⟨D0.lines.length + j1.val, by have := j1.isLt; omega⟩
          (by dsimp only [i0]; omega) (by dsimp only [j1]; omega)
          (fun x h1 h2 => by rw [hGet0 i0, D0.last_eq]; exact hLeft x h1 h2)
          (fun x h1 h2 => by rw [hGet1 j1, D1.last_eq]; exact hRight x h1 h2)
  last_eq := by
    simp only [List.get_eq_getElem]
    have hLe : (D0.lines ++ D1.lines).length ≤ (D0.lines ++ D1.lines ++ [goal]).length - 1 := by
      simp [List.length_append]
    rw [List.getElem_append_right hLe]
    simp

/-- **SEMANTIC COMPLETENESS OF `DagResXor` (`exists_dagResXor_of_unsat`):**
    Every semantically unsatisfiable system `Φ : List (LinClause n)` admits a valid
    `DagResXor Φ` refutation (certifying non-vacuity of all `∀ pf : DagResXor Φ` bounds). -/
theorem exists_dagResXor_of_unsat {n : Nat} (Φ : List (LinClause n))
    (hUnsat : ∀ x : BitVecN n, ∃ C ∈ Φ, evalLinClause C x = false) :
    Nonempty (DagResXor Φ) := by
  have hStep : ∀ (r d : Nat), d + r = n →
      ∀ a : BitVecN n, Nonempty (DagDeriv Φ (prefixClause a d)) := by
    intro r; induction r with
    | zero =>
      intro d hd a
      rcases hUnsat a with ⟨C, hCmem, hCfalse⟩
      refine ⟨dagDeriv_weaken_axiom C (prefixClause a d) hCmem (fun x hCx => ?_)⟩
      cases hP : evalLinClause (prefixClause a d) x with
      | true => rfl
      | false =>
        exfalso
        have hAll := (evalLinClause_prefixClause_false_iff a x d).mp hP
        have hEq : x = a := by funext i; exact hAll i (by omega)
        rw [hEq, hCfalse] at hCx; cases hCx
    | succ r ih =>
      intro d hd a
      let idx : Fin n := ⟨d, by omega⟩
      let a0 : BitVecN n := setBit a idx false
      let a1 : BitVecN n := setBit a idx true
      rcases ih (d + 1) (by omega) a0 with ⟨D0⟩
      rcases ih (d + 1) (by omega) a1 with ⟨D1⟩
      let ℓ : LinEq n := ⟨setBit (zeroVec n) idx true, true⟩
      refine ⟨dagDeriv_resolve D0 D1 (prefixClause a d) ℓ ?_ ?_⟩
      · intro x hxF hℓF
        have hPref := (evalLinClause_prefixClause_false_iff a x d).mp hxF
        have hIdxF : x idx = false := by
          unfold evalLinEq at hℓF; dsimp only [ℓ] at hℓF
          rw [dotF2_comm, dotF2_unit_right] at hℓF
          cases hxi : x idx with | false => rfl | true => rw [hxi] at hℓF; cases hℓF
        refine (evalLinClause_prefixClause_false_iff a0 x (d + 1)).mpr (fun i hid => ?_)
        by_cases hi : i.val < d
        · have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp only [idx] at this; omega
          dsimp only [a0]; rw [setBit_ne a idx i false hne]; exact hPref i hi
        · have hiEq : i = idx := Fin.ext (by dsimp only [idx]; omega)
          rw [hiEq]; dsimp only [a0]; rw [setBit_self, hIdxF]
      · intro x hxF hℓT
        have hPref := (evalLinClause_prefixClause_false_iff a x d).mp hxF
        have hIdxT : x idx = true := by
          unfold evalLinEq at hℓT; dsimp only [ℓ] at hℓT
          rw [dotF2_comm, dotF2_unit_right] at hℓT
          cases hxi : x idx with | true => rfl | false => rw [hxi] at hℓT; cases hℓT
        refine (evalLinClause_prefixClause_false_iff a1 x (d + 1)).mpr (fun i hid => ?_)
        by_cases hi : i.val < d
        · have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp only [idx] at this; omega
          dsimp only [a1]; rw [setBit_ne a idx i true hne]; exact hPref i hi
        · have hiEq : i = idx := Fin.ext (by dsimp only [idx]; omega)
          rw [hiEq]; dsimp only [a1]; rw [setBit_self, hIdxT]
  rcases hStep n 0 (Nat.zero_add n) (zeroVec n) with ⟨D⟩
  refine ⟨⟨D.lines, D.nonempty, D.valid, ?_⟩⟩
  rw [D.last_eq, prefixClause_zero]

/-- **NON-VACUITY CERTIFICATE (`rvwMod3LinCNF_nonempty_refutation`):**
    For every `k : Nat`, `DagResXor (rvwMod3LinCNF k)` is inhabited. -/
theorem rvwMod3LinCNF_nonempty_refutation (k : Nat) :
    Nonempty (DagResXor (rvwMod3LinCNF k)) := by
  refine exists_dagResXor_of_unsat (rvwMod3LinCNF k) (fun x => ?_)
  rcases rvwMod3CNF_unsat k x with ⟨B, hBmem, hBfalse⟩
  refine ⟨boolClauseToLinClause B, List.mem_map.mpr ⟨B, hBmem, rfl⟩, ?_⟩
  rw [evalLinClause_boolClauseToLinClause]; exact hBfalse

/-- **NON-VACUITY CERTIFICATE FOR BIPOLAR DEPTH-3 SEMANTIC PROOFS:**
    For every `k : Nat`, `rvwMod3CNF k` admits a valid `SemanticDagProof` with `Π_3^⊕(1)` lines. -/
theorem rvwMod3CNF_nonempty_bipolar_refutation (k : Nat) :
    ∃ (pf : SemanticDagProof (cnfPolys (rvwMod3CNF k)))
      (rep : Fin pf.lines.length → BipolarDepth3Line (2 * (rotGraphEdges (rvwExpander k)).length)),
      (∀ i, pf.lines.get i = (rep i).eval) ∧ (∀ i, (rep i).topFanIn ≤ 1) := by
  rcases rvwMod3LinCNF_nonempty_refutation k with ⟨pf⟩
  let spf := dagResXor_to_semanticDagProof pf
  let rep : Fin spf.lines.length → BipolarDepth3Line (2 * (rotGraphEdges (rvwExpander k)).length) :=
    fun i => .cnfXor [pf.lines.get ⟨i.val, by have h := i.isLt; simp [spf, dagResXor_to_semanticDagProof] at h; exact h⟩]
  refine ⟨spf, rep, fun i => ?_, fun _ => Nat.le_refl 1⟩
  funext x
  have hiLt : i.val < (pf.lines.map evalLinClause).length := i.isLt
  have hGet : (pf.lines.map evalLinClause).get ⟨i.val, hiLt⟩ =
      evalLinClause (pf.lines.get ⟨i.val, by rw [List.length_map] at hiLt; exact hiLt⟩) := by
    simp [List.get_eq_getElem, List.getElem_map]
  change (pf.lines.map evalLinClause).get ⟨i.val, hiLt⟩ x = _
  rw [hGet]
  simp only [rep, BipolarDepth3Line.eval, List.all_cons, List.all_nil, Bool.and_true]

/-- **UNIFIED MAIN THEOREM (`resXor_and_bipolar_rvw_mod3_tseitin_main`):**
    100% standalone, zero-Mathlib, zero-reals Lean 4.35.0 formalization of:
    1. Explicit infinite constant-degree RVW zig-zag expander family `rvwExpander k`
       (`rvwSize k = (2^40)^(k+1) → ∞`, degree `dExp = 2^20`, `L2NormBound (rvwExpander k) 1 2`);
    2. Explicit semantically-UNSAT, constant-width (`≤ 2 * dExp = 2^21`), linear-variable
       (`262140 * N_k ≤ mE ≤ 524288 * N_k`), linear-clause (`≤ mE + N_k * 3^dExp`) Boolean CNF
       family `rvwMod3CNF k`;
    3. Formal non-vacuity (`Nonempty (DagResXor (rvwMod3LinCNF k))` and existence of a
       `Π_3^⊕(1)` semantic proof DAG for `rvwMod3CNF k`);
    4. Unrestricted DAG-like `Res(⊕)` exponential lower bound
       `2 ^ (rvwSize k / 26215) ≤ pf.size` for every `k : Nat`;
    5. Bounded top-fan-in (`1 ≤ t ≤ 1000`) mixed bipolar depth-3 semantic lower bound
       (`Π_3^⊕(t) ∪ Σ_3^⊕(t)`, arbitrary bottom fan-in):
       `2 ^ (rvwSize k / 26215) ≤ pf.size * t` for every `k : Nat`. -/
theorem resXor_and_bipolar_rvw_mod3_tseitin_main :
    (∀ k : Nat, rvwSize k < rvwSize (k + 1) ∧ L2NormBound (rvwExpander k) 1 2) ∧
    (∀ k : Nat,
      (∀ a, ∃ C ∈ rvwMod3CNF k, evalBoolClause C a = false) ∧
      (∀ C ∈ rvwMod3CNF k, C.length ≤ 2 * dExp) ∧
      (262140 * rvwSize k ≤ (rotGraphEdges (rvwExpander k)).length ∧
       (rotGraphEdges (rvwExpander k)).length ≤ 524288 * rvwSize k) ∧
      ((rvwMod3CNF k).length ≤ (rotGraphEdges (rvwExpander k)).length + rvwSize k * 3 ^ dExp)) ∧
    (∀ k : Nat,
      Nonempty (DagResXor (rvwMod3LinCNF k)) ∧
      ∃ (pf : SemanticDagProof (cnfPolys (rvwMod3CNF k)))
        (rep : Fin pf.lines.length → BipolarDepth3Line (2 * (rotGraphEdges (rvwExpander k)).length)),
        (∀ i, pf.lines.get i = (rep i).eval) ∧ (∀ i, (rep i).topFanIn ≤ 1)) ∧
    (∀ (k : Nat) (pf : DagResXor (rvwMod3LinCNF k)),
      2 ^ (rvwSize k / 26215) ≤ pf.size) ∧
    (∀ (k t : Nat), 1 ≤ t → t ≤ 1000 →
      ∀ (pf : SemanticDagProof (cnfPolys (rvwMod3CNF k)))
        (rep : Fin pf.lines.length → BipolarDepth3Line (2 * (rotGraphEdges (rvwExpander k)).length)),
        (∀ i, pf.lines.get i = (rep i).eval) →
        (∀ i, (rep i).topFanIn ≤ t) →
        2 ^ (rvwSize k / 26215) ≤ pf.size * t) :=
  ⟨fun k => ⟨rvwSize_strict_mono k, rvwExpander_L2NormBound k⟩,
   fun k => ⟨rvwMod3CNF_unsat k, rvwMod3CNF_const_width k, rvwMod3CNF_linear_vars k, rvwMod3CNF_linear_size k⟩,
   fun k => ⟨rvwMod3LinCNF_nonempty_refutation k, rvwMod3CNF_nonempty_bipolar_refutation k⟩,
   fun k pf => unconditional_general_dag_res_xor_exponential_lower_bound_all_k k pf,
   fun k t ht1 htMax pf rep hE hF =>
     explicit_constant_width_linear_cnf_bipolar_depth3_base2_exponential_all_k k t ht1 htMax pf rep hE hF⟩

end ResXorRVWMod3Tseitin
