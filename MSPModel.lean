module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Mechanistic estimation for k-SAT

A clause is a disjunction and a formula is a conjunction. Bits are independent
and uniform. Theorem 4.1 and Corollary 4.2 of *Mechanistic Estimation for k-SAT*
compare a deterministic estimate to the fraction of satisfying assignments.
The squared error is at most the variance of the mean of B independent samples.
The second theorem bounds structural work under a separate hypothesis about
the price of exact counting. Both statements use the same explicit algorithm.
-/

namespace MSP
open Finset

/-! ## The uniform satisfying fraction -/

/-- A variable index paired with the bit that makes the literal true. -/
abbrev Lit := ℕ × Bool
/-- A finite set of literals, satisfied if any one is true. -/
abbrev Clause := Finset Lit
/-- A CNF, satisfied if every clause is satisfied. -/
abbrev Form := Finset Clause
/-- The variable indices in a clause, forgetting signs. -/
def vars (Q : Clause) : Finset ℕ := Q.image Prod.fst
/-- The variable indices occurring anywhere in a formula. -/
def scope (F : Form) : Finset ℕ := F.biUnion vars
/-- The assignment whose true variables form the set u. -/
def assignOf (u : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ u)
/-- Subsets of S that induce satisfying assignments. -/
def models (S : Finset ℕ) (F : Form) : Finset (Finset ℕ) :=
  S.powerset.filter fun u => ∀ Q ∈ F, ∃ l ∈ Q, assignOf u l.1 = l.2
/-- The fraction of assignments on S that satisfy F. -/
def massOn (S : Finset ℕ) (F : Form) : ℚ := ((models S F).card : ℚ) / 2 ^ S.card
/-- The uniform satisfying probability on variables 0 through n − 1. -/
def mass (n : ℕ) (F : Form) : ℚ := massOn (range n) F

/-! ## Packing and splitting -/

/-- Order clauses by their encoding to make the greedy selection deterministic. -/
def orderedClauses (F : Form) : List Clause :=
  F.sort (Encodable.encode' Clause ⁻¹'o (· ≤ ·))
/-- Pack mutually variable-disjoint petals by scanning from the tail. Also return their variables. -/
def greedyScan (C : Clause) : List Clause → Form × Finset ℕ
  | [] => (∅, ∅)
  | Q :: L =>
    let p := greedyScan C L
    let V := vars (Q \ C)
    if Disjoint V p.2 then (insert Q p.1, V ∪ p.2) else p
/-- The selected clauses when the shared core is C. -/
def greedy (F : Form) (C : Clause) : Form := (greedyScan C (orderedClauses F)).1
/-- Take the first h clauses in the fixed order, or all if there are fewer. -/
def firstClauses (F : Form) (h : ℕ) : Form :=
  ((orderedClauses F).take h).toFinset
/-- The residual clauses after deleting the core C. -/
def petals (A : Form) (C : Clause) : Form := A.image (fun Q => Q \ C)
/-- Discard clauses that strictly contain another clause. -/
def pruneSupersets (F : Form) : Form :=
  F.filter fun Q => ¬ ∃ P ∈ F, P ⊂ Q
/-- Discard tautologies and then redundant supersets. -/
def normalize (F : Form) : Form :=
  pruneSupersets (F.filter fun Q => (vars Q).card = Q.card)
/-- The unit clauses forcing every literal in C to be false. -/
def negUnits (C : Clause) : Form :=
  C.image fun l => ({(l.1, !l.2)} : Clause)
/-- The two subproblems impose C or else its negation together with the petals. -/
def child (F A : Form) (C : Clause) (b : Bool) : Form :=
  pruneSupersets (F ∪ (if b then {C} else petals A C ∪ negUnits C))

/-! ## Choosing a sunflower with pairwise variable-disjoint petals -/

/-- Number of width-c clauses containing variable x. -/
def vdeg (F : Form) (c x : ℕ) : ℕ :=
  (F.filter fun Q => Q.card = c ∧ x ∈ vars Q).card
/-- The strict occurrence threshold for width j and h petals. -/
def strongCut (j h : ℕ) : ℕ := 2 ^ j * (j - 1).factorial * h ^ (j - 1)
/-- The occurrence bound at width c, with a separate bound for unit clauses. -/
def dBound (c h : ℕ) := if c = 1 then 2 else strongCut c h + 1
/-- Cumulative sum of the first j insertion coefficients. -/
def strongTotal (k D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let t := strongTotal k D j
    t + dBound (j+1) (D * (1+t)) * (k+t)
/-- The required number of petals at width c. -/
def strongH (k D c : ℕ) : ℕ := D * (1 + strongTotal k D (c-1))
/-- Either stop, or specify the selected family, its core and its clause width. -/
abbrev Pick := Option (Form × Clause × ℕ)

namespace StrongSearch
/-- A tie-breaking code for literals. -/
def lCode (l : Lit) := l.1*2 + if l.2 then 1 else 0
/-- The code distinguishes both variable and sign. -/
theorem lCode_inj : Function.Injective lCode := by
  rintro ⟨x,b⟩ ⟨y,d⟩ h
  have hv := congrArg (fun n : ℕ => n / 2) h
  have hs := congrArg (fun n : ℕ => n % 2) h
  cases b <;> cases d <;>
    simp [lCode, Nat.add_comm, Nat.add_mul_div_right, Nat.add_mul_mod_self_right] at hv hs ⊢ <;>
    exact hv
/-- Number of clauses in A containing a signed literal. -/
def freq (A : Form) (l : Lit) := (A.filter fun Q => l ∈ Q).card
/-- Take a most frequent literal in V, breaking ties by code. Use a default if V is empty. -/
def most (A : Form) (V : Clause) : Lit :=
  -- Fix the order instance so the definition is identical under both import lists.
  let n := @Finset.sup ℕ Lit instDistribLatticeNat.toSemilatticeSup _ V (freq A)
  let R := V.filter (fun l => freq A l = n)
  if hr : R.Nonempty then
    letI : LinearOrder Lit := LinearOrder.lift' lCode lCode_inj
    R.min' hr
  else (0,false)
/-- Both signs of each variable in U. -/
def signed (U : Finset ℕ) : Clause :=
  (U.image fun x => (x,false)) ∪ (U.image fun x => (x,true))
/-- Extend the current core until h disjoint petals are found or the search depth runs out. -/
def grow (h : ℕ) : ℕ → Clause → Form → Form × Clause
  | 0, C, _ => (∅,C)
  | r+1, C, A =>
    let p := greedyScan C (orderedClauses A)
    if h ≤ p.1.card then (firstClauses p.1 h,C)
    else
      let l := most A (signed p.2 \ C)
      grow h r (insert l C) (A.filter fun Q => l ∈ Q)
/-- Choose the more frequent sign of x among its width-j clauses. -/
def extract (F : Form) (j h x : ℕ) : Form × Clause :=
  let W := F.filter (fun Q => Q.card = j ∧ x ∈ vars Q)
  let l := most W (signed {x} \ ∅)
  grow h (j-1) {l} (W.filter fun Q => l ∈ Q)
/-- Variables above the strict occurrence threshold at width c. -/
def eligibleVars (k D : ℕ) (F : Form) (c : ℕ) : Finset ℕ :=
  (F.biUnion vars).filter (fun x => strongCut c (strongH k D c) < vdeg F c x)
/-- Widths from 2 to k having such a variable. -/
def eligibleWidths (k D : ℕ) (F : Form) : Finset ℕ :=
  (range (k+1)).filter (fun c => 2 ≤ c ∧ (eligibleVars k D F c).Nonempty)
end StrongSearch

open StrongSearch
/-- Choose the least eligible width and variable, then extract a sunflower. Stop if none exists. -/
def pickStrong (k D : ℕ) (F : Form) : Pick :=
  let W := eligibleWidths k D F
  if hw : W.Nonempty then
    let c := W.min' hw
    let X := eligibleVars k D F c
    let x := X.min' (mem_filter.mp (W.min'_mem hw)).2.2
    let out := extract F c (strongH k D c) x
    some (out.1,out.2,c)
  else none

/-! ## The estimator and its counters -/

/-- The initial packing cutoff as a function of the budget. -/
def rawCutoff (k A B : ℕ) : ℕ :=
  let x := B.log2 + A
  2^k * (x+x)
/-- Scale the budget by 2^k before computing the cutoff. -/
def cutoff (k A B : ℕ) := rawCutoff k A (2^k*B)
/-- Total number of literal occurrences in the formula. -/
def occurrences (F : Form) : ℕ := ∑ Q ∈ F, Q.card
/-- Enumerate assignments on the variables of F to compute the exact fraction. -/
def exactCube (F : Form) : ℚ := massOn (scope F) F
/-- The number of clauses plus the number of distinct active variables. -/
def querySize (F : Form) : ℕ := F.card + (scope F).card
/-- The estimate, leaf and call counts, and largest exact-query size. -/
structure Output where
  value : ℚ
  leaves : ℕ
  calls : ℕ
  peak : ℕ
  deriving Repr
/-- A single leaf returning a with exact-query size m. If no query is made, m is zero. -/
def leaf (a : ℚ) (m : ℕ) : Output := ⟨a,1,1,m⟩
/-- Add disjoint branch masses and tree sizes, including the current call. -/
def combine (x y : Output) : Output :=
  ⟨x.value + y.value, x.leaves + y.leaves, x.calls + y.calls + 1, max x.peak y.peak⟩
/-- Evaluate trivial cases, prune large packings, then count exactly or split at the selected core. -/
def solveAux (count : Form → ℚ) (pick : Form → Pick) (pack : Form → Form)
    (K : ℕ) : ℕ → Form → Output
  | 0, _ => leaf 0 0 -- unreachable for the initial fuel
  | fuel+1, F =>
    if ∅ ∈ F then leaf 0 0
    else if F = ∅ then leaf 1 0
    else if K ≤ (pack F).card then leaf 0 0
    else match pick F with
    | none => leaf (count F) (querySize F)
    | some (A,C,_) =>
        combine (solveAux count pick pack K fuel (child F A C true))
          (solveAux count pick pack K fuel (child F A C false))
/-- Start the recursion after normalization with one more step than the literal count. -/
def solve (count : Form → ℚ) (pick : Form → Pick) (pack : Form → Form)
    (K : ℕ) (F : Form) : Output :=
  solveAux count pick pack K (occurrences F+1) (normalize F)
/-- A greedy packing of whole clauses for the pruning test. -/
def packClauses (F : Form) := greedy F ∅
/-- Use the chosen selector, the packing test and exact counting on active variables. -/
def estimate (pick : ℕ → Form → Pick) (D K : ℕ) (F : Form) : Output :=
  solve exactCube (pick D) packClauses K F

/-! ## Structural work -/

/-- A clause and a subset of its literals. -/
abbrev Record := Clause × Clause
/-- One record for every clause and every subset of that clause. -/
def records (F : Form) : Finset Record :=
  F.biUnion fun Q => ({Q} : Form) ×ˢ Q.powerset
/-- One unit of overhead plus the number of records. -/
def units (F : Form) := 1 + (records F).card
/-- Charge each call for its records and each exact leaf for the supplied counting price. -/
def tallyAux (work : Form → ℕ) (pick : Form → Pick) (K : ℕ) : ℕ → Form → ℕ
  | 0, F => units F
  | u+1, F =>
    if ∅ ∈ F then units F
    else if F = ∅ then units F
    else if K ≤ (packClauses F).card then units F
    else match pick F with
    | none => units F + work F
    | some (A,C,_) =>
        units F + tallyAux work pick K u (child F A C true) +
          tallyAux work pick K u (child F A C false)
/-- Charge for the input and then the recursion on the normalized formula. -/
def tally (work : Form → ℕ) (pick : ℕ → Form → Pick) (D K : ℕ) (F : Form) :=
  units F + tallyAux work (pick D) K (occurrences F+1) (normalize F)
/-- For every positive exponent u, the u-th power of the price is O(2^m). -/
def SubexpCharge (f : ℕ → ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → ∃ d : ℕ, 1 ≤ d ∧ ∀ m : ℕ, (f m)^u ≤ d * 2^m
/-- Error and tree bounds required in the work theorem. -/
structure Guarantee (t C B n : ℕ) (F : Form) (y : Output) : Prop where
  nonneg : 0 ≤ y.value
  lower : y.value ≤ mass n F
  additive : mass n F - y.value ≤ 1 / (B:ℚ)
  msp : (mass n F - y.value)^2 ≤ mass n F * (1 - mass n F) / (B:ℚ)
  leaves : y.leaves^(2*t) ≤ C*B
  peak : y.peak ≤ C * (B.log2+1)
  calls : y.calls+1 = 2*y.leaves
/-- For any exact-count price with a subexponential size envelope, bound the total charge. -/
def WorkMSP (k t : ℕ) (pick : ℕ → Form → Pick) : Prop :=
  ∀ (work : Form → ℕ) (f : ℕ → ℕ), SubexpCharge f →
    (∀ Q m, querySize Q ≤ m → work Q ≤ f m) →
  ∃ D A C d : ℕ, 2 ≤ D ∧ 1 ≤ A ∧ 1 ≤ C ∧ 1 ≤ d ∧
  ∀ B : ℕ, 1 ≤ B → ∃ K : ℕ, K = cutoff k A B ∧ 1 ≤ K ∧ K ≤ C*(B.log2+1) ∧
  ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
    Guarantee t C B n F (estimate pick D K F) ∧
    (tally work pick D K F)^t ≤ d*(F.card+1)^t*B
end MSP

-- BEGIN discarded
namespace MSP.Fast

/-- Number of leaves dropped at the packing test. -/
def discardedAux (pick : Form → Pick) (K : ℕ) : ℕ → Form → ℕ
  | 0, _ => 0
  | fuel+1, F =>
    if ∅ ∈ F then 0
    else if F = ∅ then 0
    else if K ≤ (packClauses F).card then 1
    else match pick F with
    | none => 0
    | some (A,C,_) =>
        discardedAux pick K fuel (child F A C true) +
          discardedAux pick K fuel (child F A C false)

/-- Count discarded leaves after the same initial normalization as the estimator. -/
def discarded (pick : ℕ → Form → Pick) (D K : ℕ) (F : Form) : ℕ :=
  discardedAux (pick D) K (occurrences F+1) (normalize F)

end MSP.Fast
-- END discarded

namespace MSP.Fast

/-- First successful doubling trial up to the indicated index, if any.
Once a trial succeeds no later test is evaluated. -/
def firstSuccess (test : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if test 0 then some 0 else none
  | j+1 =>
    match firstSuccess test j with
    | some i => some i
    | none => if test (j+1) then some (j+1) else none

end MSP.Fast
