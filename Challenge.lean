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
# Comparison statements for the signed sunflower estimator, Sections 1–6

This file imports only Mathlib. It defines the algorithm, the charged
operations, the accuracy contracts and the individual comparison targets.
All proof holes belong to the statement side of the comparator.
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

namespace MSP.Triple
open Finset

/-- Clauses of the given width containing the proposed core. -/
def group (F : Form) (j : ℕ) (C : Clause) :=
  F.filter (fun Q => Q.card = j ∧ C ⊆ Q)

/-- Signed cores of size i occurring more than b times at width j. -/
def hot (F : Form) (j i b : ℕ) : Form :=
  (F.biUnion fun Q => Q.powerset).filter
    (fun S => S.card = i ∧ b < (group F j S).card)

/-- Use the same deterministic order as the original sunflower algorithm. -/
def first (S : Form) : Clause := (orderedClauses S).headD ∅

/-- Truncate the greedy packing to exactly h petals. -/
def select (F : Form) (j h : ℕ) (C : Clause) : Pick :=
  some (firstClauses (greedy (group F j C) C) h, C, j)

/-- Require D petals at residual width one and D² at residual width two. -/
def pick (D : ℕ) (F : Form) : Pick :=
  if (hot F 2 1 (2*D)).Nonempty then
    select F 2 D (first (hot F 2 1 (2*D)))
  else if (hot F 3 2 (2*D)).Nonempty then
    select F 3 D (first (hot F 3 2 (2*D)))
  else if (hot F 3 1 (8*D^3-1)).Nonempty then
    select F 3 (D^2) (first (hot F 3 1 (8*D^3-1)))
  else none

end MSP.Triple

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

/-- First successful doubling trial up to the indicated index, if any.
Once a trial succeeds no later test is evaluated. -/
def firstSuccess (test : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if test 0 then some 0 else none
  | j+1 =>
    match firstSuccess test j with
    | some i => some i
    | none => if test (j+1) then some (j+1) else none

/-- Count discarded leaves after the same initial normalization as the estimator. -/
def discarded (pick : ℕ → Form → Pick) (D K : ℕ) (F : Form) : ℕ :=
  discardedAux (pick D) K (occurrences F+1) (normalize F)

end MSP.Fast

namespace MSP.Reverse
open Finset

/-- Three distinct approximation contracts, in the order used in Section 5. -/
inductive Mode where
  | lower | twoSided | variance
  deriving DecidableEq, Repr

/-- The requested sampling or additive budget for a formula with r active bits. -/
def budget (m : Mode) (r : ℕ) : ℕ :=
  match m with
  | .lower => 2^(r+1)
  | .twoSided => 2^(r+2)
  | .variance => 2^(2*r+2)

/-- Accuracy at true probability p, for an estimator returning a. -/
def Accuracy (m : Mode) (B : ℕ) (p a : ℚ) : Prop :=
  match m with
  | .lower => a ≤ p ∧ p-a ≤ 1/(B:ℚ)
  | .twoSided => |p-a| ≤ 1/(B:ℚ)
  | .variance => (p-a)^2 ≤ p*(1-p)/(B:ℚ)

/-- The directional estimate rounds up. The symmetric estimates round to
the nearest integer, with ties rounded down. Ties cannot occur here. -/
def recover (m : Mode) (r : ℕ) (a : ℚ) : ℕ :=
  ⌈(2:ℚ)^r*a - (if m = .lower then 0 else 1/2)⌉₊

/-- Use only the active variable count when requesting the estimate. -/
def count (m : Mode) (estimateAt : ℕ → Form → ℚ) (F : Form) : ℕ :=
  let r := (scope F).card
  recover m r (estimateAt (budget m r) F)

/-- Integer formulation of subpower growth, with the same function at all exponents. -/
def Subpower (f : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, 1 ≤ B → (f B)^t ≤ C*B

end MSP.Reverse

namespace MSP

def q (k : ℕ) := 1 - 1 / (2:ℚ)^k

end MSP

namespace MSP.Fast
open Finset

/-- Floor of the binary logarithm, with the usual natural-number convention at zero. -/
def u (x : ℕ) : ℕ := x.log2

/-- Bit length of u, using one bit for zero. -/
def v (x : ℕ) : ℕ := (u x).log2 + 1

/-- The dyadic scale, computed without real-valued logarithms or roots. -/
def D (d x : ℕ) : ℕ := 2 ^ ((u x * (v x)^2).log2 / (2*(d+1)))

/-- Exponent for the branch count and the price of an exact leaf. -/
def energy (d x : ℕ) : ℕ := x * v x / D d x + 1

/-- Input scale taken from the bit length of B with a fixed width-dependent offset. -/
def scale (k A B : ℕ) : ℕ := B.log2 + k + 1 + A

/-- Quantitative cost hypothesis at the actual clause count t. In base two
the exponent is at most c(t+1)/(1+⌊√⌊log₂ t⌋⌋), including t = 0. -/
def ClausePrice (k c : ℕ) (work : Form → ℕ) : Prop :=
  ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
    work F ^ (F.card.log2.sqrt + 1) ≤ 2^(c*(F.card+1))

/-- Test the *discarded* leaves, using an additive budget scaled for the
variance bound. This comparison is on rationals. -/
def passes (k B : ℕ) (pick : ℕ → Form → Pick) (z : ℕ) (F : Form) (i : ℕ) : Bool :=
  decide ((discarded pick z (2^i) F : ℚ) * q k ^ (2^i : ℕ) ≤
    1 / ((2^k * B : ℕ) : ℚ))

/-- The last permitted packing cutoff is strictly above 2·2^k x. -/
def steps (k x : ℕ) := (2^k * (x+x)).log2 + 1

/-- Index of the chosen trial. The fallback at the cap is proved unreachable. -/
def index (pick : ℕ → Form → Pick) (k d A B : ℕ) (F : Form) :=
  let x := scale k A B
  let j := steps k x
  (firstSuccess (passes k B pick (D d x) F) j).getD j

/-- Concrete estimator. No exponent parameter is supplied by its caller. -/
def run (pick : ℕ → Form → Pick) (k d A B : ℕ) (F : Form) : Output :=
  estimate pick (D d (scale k A B)) (2^index pick k d A B F) F

/-- Upper structural charge. Allow two traversals at every cutoff through
the cap, even after success. Include a quadratic allowance in the bit-length
scale per trial for precision bookkeeping. -/
def cost (work : Form → ℕ) (pick : ℕ → Form → Pick) (k d A B : ℕ) (F : Form) : ℕ :=
  let x := scale k A B
  ∑ i ∈ range (steps k x + 1), (2 * tally work pick (D d x) (2^i) F + (x+1)^2)

/-- The uniform estimator meets the scaled additive bound in the introduction.
The weaker bound is also recorded for the intersection estimates in Section 6. -/
def Accurate (k n B : ℕ) (F : Form) (y : Output) : Prop :=
  0 ≤ y.value ∧ y.value ≤ mass n F ∧ mass n F - y.value ≤ 1 / (B:ℚ) ∧
  mass n F - y.value ≤ 1 / ((2^k * B : ℕ) : ℚ) ∧
  (mass n F - y.value)^2 ≤ mass n F * (1 - mass n F) / (B:ℚ)

/-- The search stops at the first passing cutoff. These clauses apply
independently of any work bound for the exact leaf counter. -/
def Success (pick : ℕ → Form → Pick) (k d A B n : ℕ) (F : Form) : Prop :=
  let i := index pick k d A B F
  let t := passes k B pick (D d (scale k A B)) F
  i ≤ steps k (scale k A B) ∧ t i = true ∧ (∀ j < i, t j = false) ∧
    Accurate k n B F (run pick k d A B F)

end MSP.Fast

namespace MSP.Race
open Finset

/-- The first coordinate is D and the second is the offset A. -/
abbrev Entry := ℕ × ℕ

/-- A fixed fallback plus a square of indices given by the bit length of B. -/
def grid (base : Entry) (B : ℕ) : Finset Entry :=
  insert base (((range (B.log2+1)) ×ˢ (range (B.log2+1))).image
    (fun p => (p.1 + 2,p.2 + 1)))

/-- The copy indexed by p uses the original signed sunflower algorithm. -/
def trial (k B : ℕ) (F : Form) (p : Entry) : Output :=
  estimate (pickStrong k) p.1 (cutoff k p.2 B) F

/-- Number of rounds until a given copy finishes its test. -/
def finish (work : Form → ℕ) (k B : ℕ) (F : Form) (p : Entry) : ℕ :=
  tally work (pickStrong k) p.1 (cutoff k p.2 B) F + 1

/-- The fallback has a separate proof of accuracy. Other copies have to
pass a computable test on the number of leaves. -/
def qualified (base : Entry) (k B : ℕ) (F : Form) : Finset Entry :=
  (grid base B).filter fun p => p = base ∨
    ((trial k B F p).leaves:ℚ) * (1 - 1 / (2:ℚ)^k)^(cutoff k p.2 B) ≤
      1 / (↑(2^k*B : ℕ):ℚ)

/-- The round of the first accepted response. -/
def rounds (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) : ℕ :=
  let times := (qualified base k B F).image (finish work k B F)
  if h : times.Nonempty then times.min' h else 0

/-- Valid responses available by the end of round r. -/
def responses (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) (r : ℕ) :
    Finset ℚ :=
  ((qualified base k B F).filter (fun p => finish work k B F p ≤ r)).image
    (fun p => (trial k B F p).value)

/-- Use the smallest answer to break ties in the first successful round. -/
def answer (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) : ℚ :=
  let s := responses base work k B F (rounds base work k B F)
  if h : s.Nonempty then s.min' h else 0

/-- Charge a full unit to every copy each round, even to those already stopped. -/
def raceWork (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) : ℕ :=
  (grid base B).card * rounds base work k B F

end MSP.Race

/-!
# Section 6. Joint truth values of width-bounded CNFs

A truth pattern is the set of indices of the formulas that hold, all on the
same assignment. The moment table queries every conjunction once. The lower
masses and all real-valued outputs use this table without additional queries.
-/

namespace MSP.Joint
open Finset

abbrev Mask (t : ℕ) := Finset (Fin t)
variable {t : ℕ}

/-- Integer precision budget for the individual CNF estimates. -/
def budget (t B : ℕ) := 3^t * (B+1)

/-- Exactly those formulas that hold on the assignment encoded by u. -/
def pattern (n : ℕ) (F : Fin t → Form) (u : Finset ℕ) : Mask t :=
  univ.filter fun i => u ∈ models (range n) (F i)

/-- Probability of one exact truth pattern under the uniform distribution. -/
def probability (n : ℕ) (F : Fin t → Form) (I : Mask t) : ℚ :=
  (((range n).powerset.filter fun u => pattern n F u = I).card : ℚ) / 2^n

/-- Mean of H on the joint distribution. -/
noncomputable def mean (n : ℕ) (F : Fin t → Form) (H : Mask t → ℝ) : ℝ :=
  ∑ I, (probability n F I : ℝ) * H I

/-- Variance of H on the joint distribution. -/
noncomputable def variance (n : ℕ) (F : Fin t → Form) (H : Mask t → ℝ) : ℝ :=
  ∑ I, (probability n F I : ℝ) * (H I - mean n F H)^2

/-- Conjunction is union of clause families, including the empty conjunction. -/
def conjunction (F : Fin t → Form) (I : Mask t) : Form := I.biUnion F

/-- A fixed order of the indices, independent of the inputs. -/
def masks (t : ℕ) : List (Mask t) :=
  univ.sort (Encodable.encode' (Mask t) ⁻¹'o (· ≤ ·))

/-- Query the supplied single-formula estimator once per intersection. -/
def table (oracle : Form → ℚ) (F : Fin t → Form) : List (Mask t × ℚ) :=
  (masks t).map fun I => (I, oracle (conjunction F I))

/-- Read a stored estimate. The default branch is unreachable on a full table. -/
def entry (I : Mask t) : List (Mask t × ℚ) → ℚ
  | [] => 0
  | (J,a) :: tail => if I = J then a else entry I tail

/-- For negative signs use an upper bound on the intersection probability. -/
def signedLower (r : ℕ) (ν x : ℚ) : ℚ :=
  if (-1 : ℚ)^r = 1 then x else -(x+ν)

/-- Nonnegative lower bound on the probability of one exact truth pattern. -/
def retained (B : ℕ) (T : List (Mask t × ℚ)) (I : Mask t) : ℚ :=
  max 0 (∑ J ∈ (univ \ I).powerset,
    signedLower J.card (1 / (budget t B : ℚ)) (entry (I ∪ J) T))

/-- Only the final weighted average needs real arithmetic. -/
noncomputable def jointEstimate (B : ℕ) (oracle : Form → ℚ) (F : Fin t → Form)
    (H : Mask t → ℝ) : ℝ :=
  let T := table oracle F
  let l := retained B T
  (∑ I, (l I : ℝ) * H I) / ∑ I, (l I : ℝ)

/-- Executable exact-arithmetic version for rational score tables. -/
def rationalEstimate (B : ℕ) (oracle : Form → ℚ) (F : Fin t → Form)
    (H : Mask t → ℚ) : ℚ :=
  let T := table oracle F
  let l := retained B T
  (∑ I, l I * H I) / ∑ I, l I

/-- Clause-list size with one unit for the empty input. -/
def size (F : Fin t → Form) := 1 + ∑ i, (F i).card

/-- Proposition 6.1 counts the score table once in addition to the clause lists. -/
def inputSize (F : Fin t → Form) := size F + 2^t

/-- Structural charge for the joint estimator. For each intersection allow
one scan of the input to make the query and the oracle's charge. Each signed
term uses a lookup in the list of at most 2^t entries and scalar arithmetic.
The final term counts the per-pattern operations and final division. -/
def overhead (t : ℕ) := 2^t + (2^t + 4)*3^t + 4*2^t + 1

def totalWork (charge : Form → ℕ) (F : Fin t → Form) : ℕ :=
  (∑ I : Mask t, charge (conjunction F I)) + size F * 2^t +
    (2^t + 4)*(∑ I : Mask t, (univ \ I).powerset.card) + 4*2^t + 1

end MSP.Joint

open MSP Finset

section
open MSP.Fast

/-- Theorem 1.2. Accuracy for every positive precision and the asymptotic
work bound for 0 < ε ≤ 1 under the exact-counting price hypothesis. -/
theorem MSPSubmission.precision_main (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
        scope F ⊆ range n →
        let B := ⌈1 / ε^2⌉₊
        let a : ℝ := (run (pickStrong k) k d A B F).value
        let p : ℝ := mass n F
        0 ≤ a ∧ a ≤ p ∧ p - a ≤ ε^2 ∧ (a - p)^2 ≤ ε^2 * p * (1 - p)) ∧
      ∀ (c : ℕ) (work : Form → ℕ), ClausePrice k c work →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
            scope F ⊆ range n →
            (cost work (pickStrong k) k d A ⌈1 / ε^2⌉₊ F : ℝ) ≤
              ((F.card : ℝ) + 1) * C * ε^(-2 * η) := by
  sorry
end

/-- Lemma 2.1. The extractor returns h distinct width-j clauses. Only
the width-j clauses containing x enter its initial choice of sign. -/
theorem MSPSubmission.sunflower {F : Form} {j h x : ℕ} (hj : 2 ≤ j) (_hh : 2 ≤ h)
    (clean : ∀ Q ∈ F, Q.card = j → Set.InjOn Prod.fst (Q : Set Lit))
    (high : strongCut j h < vdeg F j x) :
    let (A,C) := StrongSearch.extract F j h x
    x ∈ vars C ∧ C.Nonempty ∧ C.card < j ∧ A ⊆ F ∧ A.card = h ∧
    (∀ Q ∈ A, Q.card = j ∧ C ⊆ Q ∧ (Q \ C).Nonempty ∧
      Disjoint (vars (Q \ C)) (vars C)) ∧
    ∀ Q ∈ A, ∀ R ∈ A, Q ≠ R → Disjoint (vars (Q \ C)) (vars (R \ C)) := by
  sorry

/-- Uniform accuracy, dyadic output, query-size and tree bounds for this estimator. -/
theorem MSPSubmission.main_result (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ D A C : ℕ, 2 ≤ D ∧ 1 ≤ A ∧ 1 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B →
    ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
      let y := estimate (pickStrong k) D (cutoff k A B) F
      let p := mass n F
      0 ≤ y.value ∧ y.value ≤ p ∧ p - y.value ≤ 1 / (B : ℚ) ∧
      (p - y.value)^2 ≤ p * (1 - p) / (B : ℚ) ∧
      (∃ m : ℕ, m ≤ 2^y.peak ∧ y.value = (m : ℚ) / 2^y.peak) ∧
      y.peak ≤ C * (B.log2 + 1) ∧ y.leaves^(2*t) ≤ C*B ∧
      y.calls + 1 = 2*y.leaves := by
  sorry

/-- Structural work under the explicit subexponential bound on exact-query prices. -/
theorem MSPSubmission.conditional_work (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    WorkMSP k t (pickStrong k) := by
  sorry

section
open MSP.Fast

/-- Section 5. One choice of parameters works at every precision. -/
theorem MSPSubmission.uniform (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
        scope F ⊆ range n → Success (pickStrong k) k d A B n F) ∧
      ∀ (c : ℕ) (work : Form → ℕ), ClausePrice k c work →
        ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
        ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
          scope F ⊆ range n →
          cost work (pickStrong k) k d A B F ≤ (F.card+1)*g B := by
  sorry
end

section
open MSP.Fast

/-- Section 5. Sharp width-three bound with the fractional powers cleared. -/
theorem MSPSubmission.width_three :
    ∃ A : ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ 3) →
        scope F ⊆ range n → Success Triple.pick 3 3 A B n F) ∧
      ∀ (c : ℕ) (work : Form → ℕ), ClausePrice 3 c work →
        ∃ (C : ℕ) (j : ℕ → ℕ), Reverse.Subpower (fun B => 2^(j B)) ∧
        ∀ B : ℕ, 1 ≤ B →
          let x := scale 3 A B
          (j B)^8 * u x ≤ C * x^8 * (v x)^6 ∧
          ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ 3) → scope F ⊆ range n →
            cost work Triple.pick 3 3 A B F ≤ (F.card+1)*2^(j B) := by
  sorry
end

section
open MSP.Reverse

/-- Section 5. Recovery and subexponential cost for all three error contracts. -/
theorem MSPSubmission.exact_count (m : Mode) (k : ℕ) (estimateAt : ℕ → Form → ℚ)
    (S : Form → ℕ) (work : ℕ → Form → ℕ) (f : ℕ → ℕ) (hf : Subpower f)
    (ha : ∀ B : ℕ, 1 ≤ B → ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      Accuracy m B (exactCube F) (estimateAt B F) ∧ work B F ≤ S F * f B) :
    ∃ g : ℕ → ℕ, SubexpCharge g ∧ ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      count m estimateAt F = (models (scope F) F).card ∧
      work (budget m (scope F).card) F ≤ S F * g (scope F).card := by
  sorry
end

section
open MSP.Race

/-- Section 5. Qualitative subexponential query charges suffice by parallel simulation. -/
theorem MSPSubmission.qualitative (k : ℕ) (hk : 1 ≤ k) :
    ∃ base : Entry, 2 ≤ base.1 ∧ 1 ≤ base.2 ∧ ∀ work : Form → ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
        (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        let a := answer base work k B F
        0 ≤ a ∧ a ≤ mass n F ∧ mass n F - a ≤ 1 / (B:ℚ) ∧
          (mass n F - a)^2 ≤ mass n F * (1-mass n F)/(B:ℚ)) ∧
      (∀ f : ℕ → ℕ, SubexpCharge f →
        (∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → work G ≤ f (querySize G)) →
        ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
          ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
            (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
            raceWork base work k B F ≤ (F.card+1)*g B) := by
  sorry
end

section
open MSP.Fast

/-- Section 6. Arbitrary real scores, with exactness on constant supports. -/
theorem MSPSubmission.joint_accuracy (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ, ∀ (t B : ℕ), 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
      (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
      ∀ H : Joint.Mask t → ℝ,
      let oracle := fun G => (run (pickStrong k) k d A (Joint.budget t B) G).value
      let ans := Joint.jointEstimate B oracle F H
      (ans - Joint.mean n F H)^2 ≤ Joint.variance n F H / (B:ℝ) ∧
      (Joint.variance n F H = 0 → ans = Joint.mean n F H) ∧
      ∀ c : ℝ, (∀ u ⊆ range n, H (Joint.pattern n F u) = c) → ans = c := by
  sorry
end

section
open MSP.Fast

/-- The arity t affects only the constant. The input includes the 2^t scores. -/
theorem MSPSubmission.joint_work (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ, ∀ (c : ℕ) (work : Form → ℕ), ClausePrice k c work →
      ∃ g : ℕ → ℕ, Reverse.Subpower g ∧ ∀ t : ℕ, ∃ C : ℕ, 1 ≤ C ∧
      ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
        (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
        ∀ H : Joint.Mask t → ℝ,
        let oracle := fun G => (run (pickStrong k) k d A (Joint.budget t B) G).value
        let ans := Joint.jointEstimate B oracle F H
        (ans - Joint.mean n F H)^2 ≤ Joint.variance n F H / (B:ℝ) ∧
        (Joint.variance n F H = 0 → ans = Joint.mean n F H) ∧
        Joint.totalWork (cost work (pickStrong k) k d A (Joint.budget t B)) F ≤
          Joint.inputSize F * (C * g B) := by
  sorry
end
