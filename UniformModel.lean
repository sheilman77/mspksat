module

public import Discard
public import Subpower

@[expose] public section

/-!
# The uniform algorithm for Section 5

A width fixes d and A once. For a budget B fix the petal scale from the
bit length, then double the packing cutoff until the measured discarded
mass is small enough. Only the final tree needs exact leaf counts.
-/

namespace MSP.Fast
open Finset

-- BEGIN CHALLENGE DEFINITIONS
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
-- END CHALLENGE DEFINITIONS

theorem success_spec (test : ℕ → Bool) (j : ℕ) :
    (∀ i, firstSuccess test j = some i → i ≤ j ∧ test i = true ∧
      ∀ r < i, test r = false) ∧
    (firstSuccess test j = none → ∀ r ≤ j, test r = false) := by
  induction j with
  | zero =>
    cases h : test 0 <;> simp [firstSuccess,h]
  | succ j ih =>
    rw [firstSuccess]
    cases hs : firstSuccess test j with
    | some i =>
      obtain ⟨hi,ht,hr⟩ := ih.1 i hs
      simp [ht,hi.trans (Nat.le_succ j)]
      exact hr
    | none =>
      have ht := ih.2 hs
      cases h : test (j+1)
      · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_implies,
          forall_const, true_and]
        intro r hr
        by_cases he : r = j+1
        · exact he ▸ h
        · exact ht r (by omega)
      · simp [h]
        exact fun r hr => ht r (by omega)

theorem stopped (test : ℕ → Bool) (j : ℕ) (h : test j = true) :
    let i := (firstSuccess test j).getD j
    firstSuccess test j = some i ∧ i ≤ j ∧ test i = true ∧ ∀ r < i, test r = false := by
  obtain ⟨a,b⟩ := success_spec test j
  cases hs : firstSuccess test j with
  | none => exact False.elim (Bool.false_ne_true ((b hs j le_rfl).symm.trans h))
  | some i => exact ⟨rfl, a i hs⟩

theorem cutoff_bounds {k x : ℕ} (hx : 1 ≤ x) :
    2^k * (x+x) ≤ 2^steps k x ∧ 2^steps k x ≤ (4 * 2^k) * x := by
  unfold steps
  refine ⟨Nat.lt_log2_self.le,?_⟩
  rw [pow_succ]
  exact (Nat.mul_le_mul_right 2 (Nat.log2_self_le (by positivity))).trans_eq (by ring)

theorem scaled_budget (k A B : ℕ) : 2^k * B ≤ 2^scale k A B := by
  rw [show scale k A B = k + (B.log2 + 1) + A by unfold scale; omega,pow_add,pow_add]
  exact (Nat.mul_le_mul_left _ Nat.lt_log2_self.le).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)

end MSP.Fast
