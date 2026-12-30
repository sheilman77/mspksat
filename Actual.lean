module

public import UniformModel

@[expose] public section

/-! # Section 5. Structural charges for the discarded-leaf traversal

The stopping test tallies discarded leaves without computing any nontrivial
exact answers. Only the selected trial is repeated with exact counts.
This section compares the two-pass execution to the envelope in Fast.cost.
-/

namespace MSP.Fast
open Finset

/-- Scan cost of the discarded-leaf count, including normalization.
The traversal is the same as for the estimator, with zero exact-leaf cost. -/
def testsCharge (pick : ℕ → Form → Pick) (z K : ℕ) (F : Form) :=
  tally (fun _ => 0) pick z K F

/-- Charge scans up to and including the first passing trial, and one
full traversal at that index. -/
def stoppedCost (work : Form → ℕ) (pick : ℕ → Form → Pick) (k d A B : ℕ) (F : Form) :=
  let x := scale k A B
  let z := D d x
  let j := index pick k d A B F
  (∑ i ∈ range (j+1), (testsCharge pick z (2^i) F + (x+1)^2)) +
    tally work pick z (2^j) F

theorem testsCharge_bound (work : Form → ℕ) (pick : ℕ → Form → Pick) (z K : ℕ) (F : Form) :
    testsCharge pick z K F ≤ tally work pick z K F := by
  have aux (f : ℕ) (G : Form) :
      tallyAux (fun _ => 0) (pick z) K f G ≤ tallyAux work (pick z) K f G := by
    induction f generalizing G with
    | zero => exact le_rfl
    | succ f ih =>
      rw [tallyAux, tallyAux]
      split
      · exact le_rfl
      split
      · exact le_rfl
      split
      · exact le_rfl
      cases pick z G with
      | none => exact Nat.add_le_add le_rfl (Nat.zero_le _)
      | some v =>
        obtain ⟨A,C,c⟩ := v
        exact Nat.add_le_add (Nat.add_le_add le_rfl (ih _)) (ih _)
  exact Nat.add_le_add le_rfl (aux _ _)

/-- No cap-passing assumption is needed, since even the fallback
uses the same index bound. -/
theorem stoppedCost_bound (work : Form → ℕ) (pick : ℕ → Form → Pick)
    (k d A B : ℕ) (F : Form) :
    stoppedCost work pick k d A B F ≤ cost work pick k d A B F := by
  let x := scale k A B
  let z := D d x
  let j := index pick k d A B F
  let T := passes k B pick z F
  have hj : j ≤ steps k x := by
    change (firstSuccess T (steps k x)).getD (steps k x) ≤ steps k x
    cases h : firstSuccess T (steps k x) with
    | none => exact le_rfl
    | some i => exact ((success_spec T _).1 i h).1
  let W (i : ℕ) := tally work pick z (2^i) F
  let I := range (steps k x + 1)
  have hs : range (j+1) ⊆ I := range_mono (Nat.succ_le_succ hj)
  have hfinal : W j ≤ ∑ i ∈ I, W i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (hs (mem_range.mpr (Nat.lt_succ_self j)))
  have hscan : (∑ i ∈ range (j+1), (testsCharge pick z (2^i) F + (x+1)^2)) ≤
      ∑ i ∈ I, (W i + (x+1)^2) := by
    refine (sum_le_sum fun i _ => Nat.add_le_add_right (testsCharge_bound work pick z (2^i) F) _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  refine (Nat.add_le_add hscan hfinal).trans_eq ?_
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change W i + (x+1)^2 + W i = 2 * W i + (x+1)^2
  omega

/-- Every recursive call on the normalized tree consumes at least one
scan unit, even if it immediately prunes or returns an exact answer. -/
theorem calls_le_tally (work : Form → ℕ) (pick : ℕ → Form → Pick) (z K : ℕ) (F : Form) :
    (estimate pick z K F).calls ≤ tally work pick z K F := by
  have aux (f : ℕ) (G : Form) :
      (solveAux exactCube (pick z) packClauses K f G).calls ≤ tallyAux work (pick z) K f G := by
    have hu : 1 ≤ units G := Nat.le_add_right _ _
    induction f generalizing G with
    | zero => exact hu
    | succ f ih =>
      rw [solveAux, tallyAux]
      split
      · exact hu
      split
      · exact hu
      split
      · exact hu
      cases pick z G with
      | none => exact hu.trans (Nat.le_add_right _ _)
      | some v =>
        obtain ⟨A,C,c⟩ := v
        have hx := ih (child G A C true) (Nat.le_add_right _ _)
        have hy := ih (child G A C false) (Nat.le_add_right _ _)
        simp only [combine]
        omega
  exact (aux (occurrences F+1) (normalize F)).trans (Nat.le_add_left _ _)

/-- Count one call for each recursive visit, in both the discarded-only
traversals through the stopping cutoff and the one exact traversal. -/
def visits (pick : ℕ → Form → Pick) (k d A B : ℕ) (F : Form) :=
  let z := D d (scale k A B)
  let j := index pick k d A B F
  (∑ i ∈ range (j+1), (estimate pick z (2^i) F).calls) + (estimate pick z (2^j) F).calls

theorem visits_bound (work : Form → ℕ) (pick : ℕ → Form → Pick)
    (k d A B : ℕ) (F : Form) :
    visits pick k d A B F ≤ stoppedCost work pick k d A B F := by
  let z := D d (scale k A B)
  let j := index pick k d A B F
  apply Nat.add_le_add _ (calls_le_tally work pick z (2^j) F)
  exact sum_le_sum fun i _ =>
    (calls_le_tally (fun _ => 0) pick z (2^i) F).trans (Nat.le_add_right _ _)

/-- Allow any fixed power of the precision scale at every visited node. -/
def overheadCost (s : ℕ) (work : Form → ℕ) (pick : ℕ → Form → Pick)
    (k d A B : ℕ) (F : Form) :=
  stoppedCost work pick k d A B F + visits pick k d A B F * (scale k A B + 1)^s

/-- The balancing scale is at most 2^(3v), even at the very smallest inputs. -/
theorem dyadic_coarse (d x : ℕ) : D d x ≤ 2^(3*v x) := by
  by_cases h : u x = 0
  · simp [D,h]; exact Nat.one_le_two_pow
  have hD : 1 ≤ D d x := Nat.one_le_two_pow
  calc
    _ ≤ D d x ^ (2*(d+1)) := Nat.le_self_pow (by omega : 2*(d+1) ≠ 0) _
    _ ≤ u x * v x ^ 2 := dyadic_upper d x (by omega)
    _ ≤ 2^v x * (2^v x)^2 :=
      Nat.mul_le_mul Nat.lt_log2_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; ring

theorem scale_rounding {x d : ℕ} (hd : D d x ≤ x) :
    x+1 ≤ 2^(5*energy d x) := by
  have hD : 1 ≤ D d x := Nat.one_le_two_pow
  have hx : 1 ≤ x := hD.trans hd
  have hv : 1 ≤ v x := Nat.succ_pos _
  have hc : x * v x ≤ energy d x * D d x := by
    rw [mul_comm (energy d x), energy]
    exact (Nat.lt_mul_div_succ _ hD).le
  have he : 1 ≤ energy d x := Nat.succ_pos _
  have hve : v x ≤ energy d x := by
    apply Nat.le_of_mul_le_mul_left _ hx
    exact hc.trans ((Nat.mul_le_mul_left _ hd).trans_eq (mul_comm ..))
  calc
    _ ≤ 2 * (energy d x * D d x) := by
      have := (Nat.le_mul_of_pos_right x hv).trans hc
      omega
    _ ≤ 2 * (2^energy d x * 2^(3*energy d x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le
        ((dyadic_coarse d x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hve))))
    _ ≤ _ := by
      rw [← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Polynomial local overhead preserves both the uniform subpower result
and the sharper width-three exponent. -/
theorem overhead_bound {work : Form → ℕ} {pick : ℕ → Form → Pick}
    {k d A B L : ℕ} {F : Form} (s : ℕ) (hd : D d (scale k A B) ≤ scale k A B)
    (hc : cost work pick k d A B F ≤ (F.card+1)*2^(L*energy d (scale k A B))) :
    overheadCost s work pick k d A B F ≤
      (F.card+1)*2^((1+5*s+L)*energy d (scale k A B)) := by
  let e := energy d (scale k A B)
  let M := (F.card+1)*2^(L*e)
  have he : 1 ≤ e := Nat.succ_pos _
  have h₁ : stoppedCost work pick k d A B F ≤ M :=
    (stoppedCost_bound work pick k d A B F).trans hc
  have h₂ := (visits_bound work pick k d A B F).trans h₁
  have h₃ : M ≤ M * (2^(5*e))^s := Nat.le_mul_of_pos_right _ (by positivity)
  have h₄ : 2 ≤ 2^e := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) he
  unfold overheadCost
  calc
    _ ≤ M * (2^(5*e))^s + M * (2^(5*e))^s :=
      Nat.add_le_add (h₁.trans h₃) (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left (scale_rounding hd) _))
    _ ≤ 2^e * (M * (2^(5*e))^s) := by rw [← two_mul]; exact Nat.mul_le_mul_right _ h₄
    _ = _ := by
      change _ = (F.card+1)*2^((1+5*s+L)*e)
      unfold M
      rw [← pow_mul 2 (5*e), show (1+5*s+L)*e = e+(L*e+5*e*s) by ring, pow_add, pow_add]
      ring

end MSP.Fast

