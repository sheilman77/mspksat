module

public import MSP

@[expose] public section

/-! # Section 5. Uniform tree bound with a growing sunflower threshold -/

namespace MSP.Fast

/-- A biased-path estimate, uniform in the threshold D. Clearing denominators
by raising the root inequality to power D keeps the full proof in ℕ. -/
theorem tree_bound (a d C P : ℕ) :
    ∃ b : ℕ, ∀ x v D Z K l e : ℕ, 1 ≤ x → 1 ≤ v → 2 ≤ D → D ≤ x →
      D ≤ 2^v → x*v ≤ e*D → Z ≤ a*D^d → K ≤ P*x →
      Paths (Z*K) (C*K/D) 0 0 l → l ≤ 2^(b*e) := by
  let A := 2*(a+1)+1
  let T := A+(d+1)
  let b := T + P + T*C*P
  refine ⟨b,?_⟩
  intro x v D Z K l e _ hv hd hx hlog hrate hZ hK paths
  let m := 2*(a+1)*D^(d+1)
  have hm : 1 ≤ m := by change 0 < m; unfold m; positivity
  have hsize : m+1 ≤ 2^(T*v) := by
    calc
      _ ≤ A*D^(d+1) := by
        unfold m A
        rw [add_mul,one_mul]
        exact Nat.add_le_add le_rfl (Nat.pow_pos (by omega : 0 < D))
      _ ≤ 2^(A*v) * (2^v)^(d+1) := by
        exact Nat.mul_le_mul
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
            (Nat.le_mul_of_pos_right A hv))) (Nat.pow_le_pow_left hlog _)
      _ = _ := by
        rw [← pow_mul,← pow_add]
        congr 1
        unfold T
        ring
  have hsmall : 2 * (Z*D) ≤ m := by
    unfold m
    rw [pow_succ,mul_assoc 2, ← Nat.mul_assoc (a+1)]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D
      (hZ.trans (Nat.mul_le_mul_right (D^d) (Nat.le_succ _))))
  have hlow : (m+1)^(Z*K*D) ≤ 2^K * m^(Z*K*D) := by
    rw [show Z*K*D = Z*D*K by ring, pow_mul, pow_mul m, ← mul_pow]
    exact Nat.pow_le_pow_left (short_power hm hsmall) K
  have hhigh : m^(C*K/D*D) ≤ (m+1)^(C*K) :=
    (Nat.pow_le_pow_right hm (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_le_pow_left (Nat.le_succ m) _)
  have hex : T*v*D + K + T*v*(C*K) ≤ b*e*D := by
    have h1 : T*v*D ≤ T*(e*D) := by
      rw [mul_assoc T v, Nat.mul_comm v D]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right v hx).trans hrate)
    have h2 : K ≤ P*(e*D) :=
      hK.trans (Nat.mul_le_mul_left P ((Nat.le_mul_of_pos_right x hv).trans hrate))
    have h3 : T*v*(C*K) ≤ T*C*P*(e*D) := by
      calc
        _ = T*C*(K*v) := by ring
        _ ≤ T*C*(P*x*v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right v hK)
        _ = T*C*P*(x*v) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hrate
    exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq (by unfold b; ring)
  have h := Nat.pow_le_pow_left (paths.root_weight hm) D
  rw [mul_pow, ← pow_mul m, mul_pow _ _ D, mul_pow _ _ D, ← pow_mul (m+1) (Z*K),
      ← pow_mul m (C*K/D)] at h
  apply (Nat.pow_le_pow_iff_left (show D ≠ 0 by omega)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm : 0 < m^(Z*K*D))
  calc
    _ ≤ _ := h
    _ ≤ (m+1)^D * (2^K * m^(Z*K*D)) * (m+1)^(C*K) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hlow) hhigh
    _ = ((m+1)^D * 2^K * (m+1)^(C*K)) * m^(Z*K*D) := by ring
    _ ≤ ((2^(T*v))^D * 2^K * (2^(T*v))^(C*K)) * m^(Z*K*D) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize _)) (Nat.pow_le_pow_left hsize _))
    _ = 2^(T*v*D+K+T*v*(C*K)) * m^(Z*K*D) := by rw [pow_add,pow_add,pow_mul 2 _ D,pow_mul 2 _ (C*K)]
    _ ≤ _ := by
      rw [← pow_mul 2 (b*e)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hex)

end MSP.Fast
