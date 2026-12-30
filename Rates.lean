module

public import Scale
public import TreeRate
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# The exact counter and the cost of a single trial

The price hypothesis is the quantitative counter input of Section 5. It
only applies to width-k queries. Using the total of clauses and active bits
as a size bound allows compact instances to be padded in the estimate.
All exponents, budgets and tests use integer arithmetic.
-/

namespace MSP.Fast
open Finset

-- BEGIN CHALLENGE DEFINITIONS
/-- At most 2^(c(m+1)/(1+floor(sqrt(log₂ m)))) units for any query of size
at most m. This is an assumption about the supplied exact counter. -/
def Price (k c : ℕ) (work : Form → ℕ) : Prop :=
  ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) → ∀ m : ℕ, querySize F ≤ m →
    work F ^ (m.log2.sqrt + 1) ≤ 2^(c*(m+1))
-- END CHALLENGE DEFINITIONS

/-- The selected scale balances the time for exact counting against the
number of branches. This bound holds for all queries at all earlier trials. -/
theorem price_bound {k d c x e : ℕ} {work : Form → ℕ}
    (hp : Price k c work) (hx : 1 ≤ x)
    (hr : x * v x ≤ e * D d x)
    (hd : D d x ^ (2*(d+1)) ≤ u x * (v x)^2)
    (A : ℕ) (hA : 1 ≤ A) (F : Form) (hw : ∀ Q ∈ F, Q.card ≤ k)
    (hF : querySize F ≤ A * D d x ^ d * x) :
    work F ≤ 2^((c * (2*A)) * e) := by
  let m := A * D d x ^ d * x
  let z := m.log2.sqrt + 1
  have hD : 0 < D d x := by unfold D; positivity
  have hxm : x ≤ m := Nat.le_mul_of_pos_left _ (Nat.mul_pos hA (Nat.pow_pos hD))
  have hm := hx.trans hxm
  have hu : u x ≤ m.log2 := by
    unfold u
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right hxm
  have hz : D d x ^ (d+1) ≤ z * v x := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm (d+1), mul_pow]
    exact hd.trans (Nat.mul_le_mul_right _ (hu.trans (Nat.lt_succ_sqrt' _).le))
  have hv : 0 < v x := Nat.succ_pos _
  have hscale : D d x ^ d * x ≤ e * z := by
    apply Nat.le_of_mul_le_mul_right _ hv
    calc
      _ = D d x ^ d * (x * v x) := by ring
      _ ≤ D d x ^ d * (e * D d x) := Nat.mul_le_mul_left _ hr
      _ = e * D d x ^ (d+1) := by ring
      _ ≤ e * (z * v x) := Nat.mul_le_mul_left _ hz
      _ = _ := by ring
  have hmx : m ≤ A * (e * z) := by
    unfold m
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hscale
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero m.log2.sqrt)).mp
  rw [← pow_mul]
  refine (hp F hw m hF).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ ≤ c * (2*(A * (e * z))) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by change _ = _ * z; ring

/-- The tally proof works at an upper bound on the query size, without
a monotonicity or a time hypothesis on arbitrary higher-width formulas. -/
theorem capped_tally {k D R : ℕ} {p : Policy k D R} {F : Form}
    {pick : ℕ → Form → Pick} {work : Form → ℕ}
    (sel : ValidSelector p (pick D)) (K : ℕ)
    (hw : ∀ Q ∈ F, Q.card ≤ k) (M price : ℕ)
    (bill : ∀ Q : Form, (∀ T ∈ Q, T.card ≤ k) → querySize Q ≤ M → work Q ≤ price)
    (peak : (estimate pick D K F).peak ≤ M) :
    tally work pick D K F ≤
      (estimate pick D K F).calls * (scanFactor k * (F.card+1)) +
        (estimate pick D K F).leaves * price := by
  let y := estimate pick D K F
  have hc : 1 ≤ y.calls := solveAux_positive (pick D) K (occurrences F+1) (normalize F)
  have bound := tallyAux_bound (work := work) sel K (occurrences F+1)
    (occurrences F) M price (fun Q h => hw Q (normalize_sub F h))
    (normalize_reduced F) (normalize_clean F) (occurrences_mono (normalize_sub F))
    bill peak
  let U := (1 + 2^k)*(occurrences F+1)
  have hu : U ≤ (1+2^k)*(k+1)*(F.card+1) := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith [occurrences_width hw]
  refine (Nat.add_le_add (units_bound hw) bound).trans ?_
  change U + (y.calls * U + y.leaves * price) ≤
    y.calls * (scanFactor k * (F.card+1)) + y.leaves * price
  rw [← add_assoc]
  apply Nat.add_le_add_right
  refine (Nat.add_le_add (Nat.le_mul_of_pos_left U hc) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_left y.calls hu)
    (Nat.mul_le_mul_left y.calls hu)).trans_eq ?_
  unfold scanFactor
  ring

/-- Convert a fixed coefficient into extra bits in the envelope. -/
theorem absorb (a : ℕ) {e : ℕ} (he : 1 ≤ e) : a ≤ 2^(a*e) :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ he))

theorem tally_exponent {l calls s w b f e : ℕ} (he : 1 ≤ e)
    (hl : l ≤ 2^(b*e)) (hc : calls+1 = 2*l) :
    calls * (w * (s+1)) + l * 2^(f*e) ≤
      (s+1)*2^((2*w+1+b+f)*e) := by
  have hh : calls ≤ 2*l := by omega
  have hp : 1 ≤ (2:ℕ)^(f*e) := Nat.one_le_two_pow
  calc
    _ ≤ (2*l)*(w*(s+1)) * 2^(f*e) + (s+1)*(l*2^(f*e)) :=
      Nat.add_le_add ((Nat.mul_le_mul_right _ hh).trans (Nat.le_mul_of_pos_right _ hp))
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    _ = (s+1)*((2*w+1)*l*2^(f*e)) := by ring
    _ ≤ (s+1)*(2^((2*w+1)*e)*2^(b*e)*2^(f*e)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (absorb _ he) hl))
    _ = _ := by rw [← pow_add,← pow_add]; ring_nf

end MSP.Fast
