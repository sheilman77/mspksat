module

public import Reverse
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Section 5. Dyadic choices of the sunflower parameter

The thresholds use only integer bit lengths. If the leaf-size multiplier is
of order D^d, balance the cost of branching with the cost of exact counting by
choosing the largest power of two whose 2(d+1)-st power is at most u v².
At d = 3 these are the eighth and quarter powers of the two logarithms.
-/
namespace MSP.Fast

-- BEGIN CHALLENGE DEFINITIONS
/-- Floor of the binary logarithm, with the usual natural-number convention at zero. -/
def u (x : ℕ) : ℕ := x.log2

/-- Bit length of u, using one bit for zero. -/
def v (x : ℕ) : ℕ := (u x).log2 + 1

/-- The dyadic scale, computed without real-valued logarithms or roots. -/
def D (d x : ℕ) : ℕ := 2 ^ ((u x * (v x)^2).log2 / (2*(d+1)))
-- END CHALLENGE DEFINITIONS

/-- The dyadic approximation loses at most a factor of two. -/
theorem dyadic_lower (d x : ℕ) :
    u x * (v x)^2 ≤ (2 * D d x)^(2*(d+1)) := by
  let a := u x * (v x)^2
  let p := 2*(d+1)
  have hp : 0 < p := by unfold p; omega
  have he : a.log2 + 1 ≤ (a.log2 / p + 1)*p :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  unfold D
  rw [← Nat.pow_succ', ← Nat.pow_mul]
  exact (Nat.lt_log2_self (n := a)).le.trans (Nat.pow_le_pow_right (by decide) he)

/-- The defining upper bound whenever the scale has a nonzero input. -/
theorem dyadic_upper (d x : ℕ) (hu : 1 ≤ u x) :
    D d x ^ (2*(d+1)) ≤ u x * (v x)^2 := by
  have hv : 1 ≤ v x := by unfold v; omega
  have hp : 0 < u x * (v x)^2 := Nat.mul_pos hu (Nat.pow_pos hv)
  unfold D
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.div_mul_le_self _ _)).trans
    (Nat.log2_self_le hp.ne')

private theorem square_bound {w : ℕ} (hw : 4 ≤ w) : w*w ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left n hn]

/-- The slow logarithm has a square bounded by its own binary exponential. -/
private theorem scale_le (d x : ℕ) (hu : 1 ≤ u x) (hv : 4 ≤ v x) :
    D d x ≤ 2^(v x) := by
  have hp : 1 ≤ D d x := Nat.one_le_two_pow
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  calc
    D d x ^ 2 ≤ D d x ^ (2*(d+1)) := Nat.pow_le_pow_right hp (by omega)
    _ ≤ u x * (v x)^2 := dyadic_upper d x hu
    _ ≤ (2^v x)^2 := by
      rw [sq, sq]
      exact Nat.mul_le_mul (Nat.lt_log2_self (n := u x)).le (square_bound hv)

/-- Elementary polynomial versus exponential bound. First dominate n by a
power of two, then compare exponents using the square bound at log₂ n. -/
private theorem poly_bound (L p n : ℕ) (hw : 2*L + 2*p + 4 ≤ n.log2) :
    (2*L*n)^p ≤ 2^(n-1) := by
  let w := n.log2
  have h₀ : 4 ≤ w := by unfold w; omega
  have hn : n ≠ 0 := by
    intro h
    rw [h, Nat.log2_zero] at hw
    omega
  have h₁ : 2*L+w+1 ≤ 2*w := by unfold w; omega
  have h₂ : (2*L+w+1)*p < n := by
    calc
      _ ≤ 2*w*p := Nat.mul_le_mul_right _ h₁
      _ = w*(2*p) := by ring
      _ < w*w := Nat.mul_lt_mul_of_pos_left (by unfold w; omega) (by omega)
      _ ≤ 2^w := square_bound h₀
      _ ≤ n := Nat.log2_self_le hn
  calc
    _ ≤ (2^(2*L)*2^(w+1))^p :=
      Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_log2_self.le) p
    _ = 2^((2*L+w+1)*p) := by rw [← pow_add, ← pow_mul, add_assoc]
    _ ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- For each constant L the chosen threshold eventually dominates L times
the iterated logarithm. The algorithm itself never uses L or the onset. -/
theorem eventual (d L : ℕ) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, 1 ≤ x ∧ 2 ≤ D d x ∧ L * v x ≤ D d x ∧ D d x ≤ x ∧
      D d x ^ (2*(d+1)) ≤ u x * (v x)^2 ∧ D d x ≤ 2^(v x) := by
  let p := 2*(d+1)
  let W := 2*(L+2) + 2*p + 4
  refine ⟨2^(2^(2^W)),fun x hx => ?_⟩
  have hx₁ : 1 ≤ x := Nat.one_le_two_pow.trans hx
  have hu : 2^(2^W) ≤ u x := (Nat.le_log2 (by omega : x ≠ 0)).mpr hx
  have hu₁ : 1 ≤ u x := Nat.one_le_two_pow.trans hu
  have hu₂ : 2^W ≤ (u x).log2 := (Nat.le_log2 (by omega : u x ≠ 0)).mpr hu
  have hv : 2^W ≤ v x := hu₂.trans (Nat.le_succ _)
  have hv₄ : 4 ≤ v x := by
    have hlo : 4 ≤ W := by unfold W; omega
    exact hlo.trans (Nat.lt_two_pow_self.le.trans hv)
  have hw : W ≤ (v x).log2 := (Nat.le_log2 (by omega : v x ≠ 0)).mpr hv
  have hbig : (L+2)*v x ≤ D d x := by
    have hp : p ≠ 0 := by unfold p; omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
    apply (Nat.pow_le_pow_iff_left hp).mp
    calc
      (2*((L+2)*v x))^p ≤ 2^(v x-1) := by
        rw [← mul_assoc]
        exact poly_bound (L+2) p (v x) hw
      _ ≤ u x := by
        rw [v, Nat.add_sub_cancel]
        exact Nat.log2_self_le (by omega)
      _ ≤ u x * (v x)^2 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ (2 * D d x)^p := dyadic_lower d x
  have hmax := scale_le d x hu₁ hv₄
  have hvu : v x ≤ u x :=
    (Nat.lt_two_pow_self (n := (u x).log2)).trans_le (Nat.log2_self_le (by omega))
  have hdx : D d x ≤ x := hmax.trans
    ((Nat.pow_le_pow_right (by decide) hvu).trans (Nat.log2_self_le (by omega)))
  rw [add_mul] at hbig
  exact ⟨hx₁, by omega, by omega, hdx, dyadic_upper d x hu₁, hmax⟩

end MSP.Fast
