module

public import Scale

@[expose] public section

/-!
# Section 5. Width-three exponent

The eighth-power form has no radicals and applies directly to integer costs.
With u = floor(log₂ x) and v its bit length, it is the bound
e ≤ 4 x v^(3/4) / u^(1/8) whenever u > 0.
-/
namespace MSP.Fast

/-- Integer form of the sharper width-three rate, including the unit loss
from rounding the tree exponent. -/
theorem width_three_rate (x e : ℕ) (hx : 1 ≤ x) (hd : D 3 x ≤ x)
    (he : e = x * v x / D 3 x + 1) :
    e^8 * u x ≤ 2^16 * x^8 * (v x)^6 := by
  have hv : 1 ≤ v x := by unfold v; omega
  have hxv : 1 ≤ x * v x := Nat.mul_pos hx hv
  have hc : e * D 3 x ≤ 2*x*v x := by
    rw [he, add_mul, one_mul]
    have h₁ := Nat.div_mul_le_self (x*v x) (D 3 x)
    have h₂ := hd.trans (Nat.le_mul_of_pos_right x hv)
    rw [mul_assoc]
    omega
  have hl : u x * (v x)^2 ≤ (2 * D 3 x)^8 := dyadic_lower 3 x
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hv : 0 < (v x)^2)
  calc
    e^8 * u x * (v x)^2 ≤ e^8 * (2 * D 3 x)^8 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hl
    _ = 2^8 * (e * D 3 x)^8 := by ring
    _ ≤ 2^8 * (2*x*v x)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 8)
    _ = 2^16 * x^8 * (v x)^6 * (v x)^2 := by ring

end MSP.Fast
