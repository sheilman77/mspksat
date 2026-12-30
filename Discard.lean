module

public import MSP

@[expose] public section

/-! # The a posteriori error test in Section 5
The counter follows the recursion of the original estimator. Only the
packing cutoff increases the count. Empty-clause failures are exact.
-/

namespace MSP.Fast
open Finset

theorem discardedAux_spec {k D R n K : ℕ} {p : Policy k D R}
    {pick : Form → Pick} {F : Form}
    (sel : ValidSelector p pick)
    (fuel : ℕ) (fuelOK : occurrences F < fuel)
    (red : Reduced F) (hc : ∀ Q ∈ F, Clean Q)
    (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n) :
    discardedAux pick K fuel F ≤ (solveAux exactCube pick packClauses K fuel F).leaves ∧
      mass n F - (solveAux exactCube pick packClauses K fuel F).value ≤
        (discardedAux pick K fuel F : ℚ) * q k ^ K := by
  induction fuel generalizing F with
  | zero => omega
  | succ f ih =>
    rw [discardedAux, solveAux]
    by_cases hem : ∅ ∈ F
    · simp [hem,leaf,mass_zero n hem]
    by_cases hnil : F = ∅
    · subst F
      simp [leaf,mass_empty]
    rw [ite_eq_right hem,ite_eq_right hem,ite_eq_right hnil,ite_eq_right hnil]
    by_cases big : K ≤ (packClauses F).card
    · obtain ⟨sub,dis,_⟩ := pack_valid F
      have hpr := mass_prune sub (fun Q h => hc Q (sub h)) (fun Q h => hw Q (sub h))
        dis ((scope_mono sub).trans hn)
      rw [ite_eq_left big,ite_eq_left big]
      refine ⟨le_rfl,?_⟩
      simp only [leaf,Nat.cast_one,one_mul,sub_zero]
      exact hpr.trans (pow_le_pow_of_le_one (q_range k).1 (q_range k).2 big)
    rw [ite_eq_right big,ite_eq_right big]
    have hp := sel F red hc hw
    cases h : pick F with
    | none =>
      simp [leaf,mass_active hn,exactCube]
    | some v =>
      obtain ⟨A,C,c⟩ := v
      rw [h] at hp
      obtain ⟨s,ha,_⟩ := hp
      have aux (b : Bool) := ih (F := child F A C b)
        (Nat.lt_of_lt_of_le (s.child_decreases b ha) (Nat.le_of_lt_succ fuelOK))
        (s.child_reduced b) (s.child_clean b) (s.child_width b hw) ((child_scope s b).trans hn)
      refine ⟨Nat.add_le_add (aux true).1 (aux false).1,?_⟩
      simp only [combine,mass_split n s.partition s.exclusive,Nat.cast_add,add_mul]
      linarith only [(aux true).2,(aux false).2]

/-- The doubled-cutoff stopping test is justified by exactly the number of
discarded leaves, while the total leaf count gives a sufficient bound. -/
theorem discarded_spec {k D R n K : ℕ} {p : Policy k D R} {pick : ℕ → Form → Pick}
    {F : Form} (_hd : 2 ≤ D) (sel : ValidSelector p (pick D))
    (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ Finset.range n) :
    discarded pick D K F ≤ (estimate pick D K F).leaves ∧
      mass n F - (estimate pick D K F).value ≤ (discarded pick D K F : ℚ) * q k ^ K := by
  have sub := normalize_sub F
  have h := discardedAux_spec (K := K) sel (occurrences F+1)
    (Nat.lt_succ_of_le (occurrences_mono sub))
    (normalize_reduced F) (normalize_clean F) (fun Q hQ => hw Q (sub hQ))
    ((scope_mono sub).trans hn)
  rw [← mass_normalize n F]
  exact h

end MSP.Fast
