module

public import MSP
public import JointModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-!
# Section 6. Proof of the joint estimator guarantee

Inclusion–exclusion is applied to a table of lower estimates for all joint
intersections, with upper endpoints used in negative terms. The variance
argument uses two nonnegative squares, avoiding division by the discarded
mass and covering zero variance and zero discarded mass directly.
-/

namespace MSP.Joint
open Finset
variable {t k n B : ℕ} {F : Fin t → Form}

theorem budget_pos (t B : ℕ) : 0 < budget t B := by
  unfold budget
  positivity

theorem conjunction_ok (hw : ∀ i, ∀ Q ∈ F i, Q.card ≤ k)
    (hn : ∀ i, scope (F i) ⊆ range n) (I : Mask t) :
    (∀ Q ∈ conjunction F I, Q.card ≤ k) ∧ scope (conjunction F I) ⊆ range n := by
  constructor
  · intro Q hQ
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hQ
    exact hw i Q h
  · intro x hx
    obtain ⟨Q,hQ,hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hQ
    exact hn i (mem_biUnion.mpr ⟨Q,h,hx⟩)

theorem masks_spec (t : ℕ) : (masks t).toFinset = univ := by
  simp [masks]

theorem table_length (oracle : Form → ℚ) (F : Fin t → Form) :
    (table oracle F).length = 2^t := by
  simp [table, masks, Mask]

private theorem entry_map (I : Mask t) (g : Mask t → ℚ) (L : List (Mask t))
    (h : I ∈ L) : entry I (L.map fun J => (J, g J)) = g I := by
  induction L with
  | nil => simp at h
  | cons J L ih =>
    by_cases he : I = J
    · subst J
      simp [entry]
    · simp only [List.map_cons, entry, ite_eq_right he]
      exact ih ((List.mem_cons.mp h).resolve_left he)

theorem entry_table (I : Mask t) (oracle : Form → ℚ) (F : Fin t → Form) :
    entry I (table oracle F) = oracle (conjunction F I) := by
  exact entry_map I (fun A => oracle (conjunction F A)) (masks t)
    (List.mem_toFinset.mp (by rw [masks_spec]; exact mem_univ I))

theorem term_count (t : ℕ) :
    (∑ I : Mask t, (univ \ I).powerset.card) = 3^t := by
  simp only [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ]
  simpa using Fintype.sum_pow_mul_eq_add_pow (Fin t) (1 : ℕ) 2

/-- Each assignment contributes unit weight to just one pattern. -/
theorem probability_sum (n : ℕ) (F : Fin t → Form) :
    (∑ I, probability n F I) = 1 := by
  simp only [probability, div_eq_mul_inv, ← sum_mul]
  simp_rw [← sum_boole]
  rw [sum_comm]
  simp

theorem probability_nonneg (n : ℕ) (F : Fin t → Form) (I : Mask t) :
    0 ≤ probability n F I := by
  unfold probability
  positivity

private theorem conjunction_mass (n : ℕ) (F : Fin t → Form) (I : Mask t) :
    mass n (conjunction F I) =
    (∑ u ∈ (range n).powerset, if I ⊆ pattern n F u then (1 : ℚ) else 0) *
      ((2:ℚ)^n)⁻¹ := by
  have he : models (range n) (conjunction F I) =
      (range n).powerset.filter fun u => I ⊆ pattern n F u := by
    ext u
    rw [mem_models, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hu,h⟩
      refine ⟨hu,fun i hi => mem_filter.mpr ⟨mem_univ _, mem_models.mpr ⟨hu,?_⟩⟩⟩
      exact fun Q hQ => h Q (mem_biUnion.mpr ⟨i,hi,hQ⟩)
    · rintro ⟨hu,h⟩
      refine ⟨hu,?_⟩
      intro Q hQ
      obtain ⟨i,hi,hQi⟩ := mem_biUnion.mp hQ
      exact (mem_models.mp (mem_filter.mp (h hi)).2).2 Q hQi
  rw [mass, massOn, he, card_range, sum_boole, div_eq_mul_inv]

/-- Pointwise inclusion–exclusion with a set T of forbidden indices. -/
private theorem indicator (I P T : Mask t) :
    (∑ J ∈ T.powerset, (-1:ℚ)^J.card * (if I ∪ J ⊆ P then 1 else 0)) =
    if I ⊆ P ∧ (∀ i ∈ T, i ∉ P) then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_powerset_insert hi]
    by_cases hip : i ∈ P
    · rw [← sum_add_distrib]
      have hn : ¬(I ⊆ P ∧ (∀ j ∈ insert i T, j ∉ P)) :=
        fun h => h.2 i (mem_insert_self ..) hip
      rw [ite_eq_right hn]
      apply sum_eq_zero
      intro J hJ
      have h : i ∉ J := fun h => hi (mem_powerset.mp hJ h)
      simp [union_subset_iff, insert_subset_iff, hip, card_insert_of_notMem h, pow_succ]
      split <;> simp
    · simp only [union_subset_iff, insert_subset_iff, hip, false_and, and_false, ite_false,
        mul_zero, sum_const_zero, add_zero] at ih ⊢
      simpa [hip] using ih

/-- Exact probability of an arbitrary truth pattern, with no independence assumption. -/
theorem inclusion_exclusion (n : ℕ) (F : Fin t → Form) (I : Mask t) :
    probability n F I =
      ∑ J ∈ (univ \ I).powerset, (-1:ℚ)^J.card * mass n (conjunction F (I ∪ J)) := by
  simp only [probability, div_eq_mul_inv, conjunction_mass, ← mul_assoc, ← sum_mul]
  rw [← sum_boole]
  simp_rw [mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [indicator]
  have he : pattern n F u = I ↔ I ⊆ pattern n F u ∧
      (∀ i ∈ univ \ I, i ∉ pattern n F u) := by
    constructor
    · rintro h
      rw [h]
      exact ⟨Subset.refl _,fun _ hi => (mem_sdiff.mp hi).2⟩
    · rintro ⟨h₁,h₂⟩
      exact Subset.antisymm (fun i hi => by
        by_contra hn
        exact h₂ i (mem_sdiff.mpr ⟨mem_univ _,hn⟩) hi) h₁
  simp only [he]

private theorem signed_error (r : ℕ) {x m ν : ℚ}
    (hlo : x ≤ m) (hhi : m-x ≤ ν) :
    signedLower r ν x ≤ (-1:ℚ)^r * m ∧ (-1:ℚ)^r * m - signedLower r ν x ≤ ν := by
  have hs : (-1:ℚ)^r = 1 ∨ (-1:ℚ)^r = -1 := by
    induction r with
    | zero => simp
    | succ r ih => rcases ih with h | h <;> simp [pow_succ, h]
  rcases hs with h | h <;> norm_num [signedLower,h] <;> constructor <;> linarith

variable {oracle : Form → ℚ}

/-- Pointwise error of the nonnegative lower bound. -/
theorem retained_bound
    (accuracy : ∀ A, let q := conjunction F A
                     oracle q ≤ mass n q ∧ mass n q - oracle q ≤ 1 / (budget t B : ℚ))
    (I : Mask t) :
    0 ≤ retained B (table oracle F) I ∧
    retained B (table oracle F) I ≤ probability n F I ∧
    probability n F I - retained B (table oracle F) I ≤
      ((univ \ I).powerset.card : ℚ) * (1 / (budget t B : ℚ)) := by
  let ν : ℚ := 1 / (budget t B : ℚ)
  let X (J : Mask t) := signedLower J.card ν (entry (I ∪ J) (table oracle F))
  let Y (J : Mask t) := (-1:ℚ)^J.card * mass n (conjunction F (I ∪ J))
  have hb (J : Mask t) : X J ≤ Y J ∧ Y J - X J ≤ ν := by
    obtain ⟨hl,hh⟩ := accuracy (I ∪ J)
    unfold X Y
    rw [entry_table]
    exact signed_error _ hl hh
  let S := (univ \ I).powerset
  have he : probability n F I = ∑ J ∈ S, Y J := inclusion_exclusion n F I
  change 0 ≤ max 0 (∑ J ∈ S, X J) ∧ max 0 (∑ J ∈ S, X J) ≤ probability n F I ∧
    probability n F I - max 0 (∑ J ∈ S, X J) ≤ (S.card:ℚ) * ν
  refine ⟨le_max_left ..,max_le (probability_nonneg ..) ?_,?_⟩
  · rw [he]
    exact sum_le_sum fun J _ => (hb J).1
  · rw [he]
    apply (sub_le_sub_left (le_max_right (0:ℚ) (∑ J ∈ S, X J)) _).trans
    rw [← sum_sub_distrib]
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul S (fun J => Y J - X J) ν (fun J _ => (hb J).2)

/-- At most 1/(B+1) of the law is discarded. -/
theorem lost_mass
    (accuracy : ∀ A, let q := conjunction F A
                     oracle q ≤ mass n q ∧ mass n q - oracle q ≤ 1 / (budget t B : ℚ)) :
    (1:ℚ) - ∑ I, retained B (table oracle F) I ≤ 1 / ((B:ℚ)+1) := by
  calc
    _ = ∑ I, (probability n F I - retained B (table oracle F) I) := by
      rw [sum_sub_distrib, probability_sum]
    _ ≤ ∑ I : Mask t, ((univ \ I).powerset.card : ℚ) * (1 / (budget t B : ℚ)) :=
      sum_le_sum fun I _ => (retained_bound accuracy I).2.2
    _ = 1 / ((B:ℚ)+1) := by
      rw [← sum_mul, ← Nat.cast_sum, term_count, budget, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc, mul_one,
        div_self (by positivity)]

/-- Structural accounting for all intersections and signed terms. -/
theorem totalWork_bound {charge : Form → ℕ} {w : ℕ}
    (hw : ∀ i, ∀ Q ∈ F i, Q.card ≤ k) (hn : ∀ i, scope (F i) ⊆ range n)
    (cost : ∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → scope G ⊆ range n →
      charge G ≤ (G.card + 1) * w) :
    totalWork charge F ≤ size F * (2^t * w + overhead t) := by
  have hc : (∑ I : Mask t, charge (conjunction F I)) ≤ 2^t * (size F * w) := by
    have point (I : Mask t) (_ : I ∈ univ) : charge (conjunction F I) ≤ size F * w := by
      obtain ⟨h,h'⟩ := conjunction_ok hw hn I
      apply (cost _ h h').trans
      apply Nat.mul_le_mul_right
      have : (conjunction F I).card ≤ ∑ i, (F i).card :=
        card_biUnion_le.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      unfold size
      omega
    simpa [Mask] using sum_le_card_nsmul univ (fun I => charge (conjunction F I)) (size F * w) point
  have hs : 1 ≤ size F := by unfold size; omega
  have hq := Nat.mul_le_mul_right ((2^t+4)*3^t + 4*2^t + 1) hs
  unfold totalWork overhead
  rw [term_count]
  nlinarith only [hc,hq]


/-- Nonnegative residual squares, weighted by the retained and discarded
masses respectively. This identity does not need a positive variance. -/
private theorem two_squares {p l : ℝ} (hl : 0 ≤ l) (hp : l ≤ p) (b x y : ℝ) :
    2*(b+1)*x*(l*y) - 2*b*x*(p*y) - (b*x)^2*p + (b^2-1)*x^2*l ≤ p*y^2 := by
  have h₁ := mul_nonneg hl (sq_nonneg (y-x))
  have h₂ := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (y+b*x))
  linarith only [h₁,h₂]

/-- For any finite law and any lower masses retaining at least b/(b+1)
of its weight, normalization incurs squared error at most variance/b. -/
theorem mixture {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (p l H : ι → ℝ) (hp : ∑ i, p i = 1) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ p i)
    (hlost : 1 - ∑ i, l i ≤ 1 / (b+1)) :
    let μ := ∑ i, p i * H i
    let a := (∑ i, l i * H i) / ∑ i, l i
    (a-μ)^2 ≤ (∑ i, p i * (H i - μ)^2) / b := by
  intro μ a
  let W := ∑ i, l i
  let x := a-μ
  let y (i : ι) := H i - μ
  have hW : b ≤ (b+1)*W := by
    have h := (le_div_iff₀ (by positivity : 0 < b+1)).mp hlost
    unfold W
    linarith only [h]
  have hw : 0 < W := pos_of_mul_pos_right (hb.trans_le hW) (by positivity)
  have ha : a * W = ∑ i, l i * H i := div_mul_cancel₀ _ hw.ne'
  have hp' : ∑ i, p i * y i = 0 := by
    simp only [y, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, μ, sub_self]
  have hl' : ∑ i, l i * y i = x * W := by
    simp only [y, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [← ha]
    change a * W - W * μ = (a-μ) * W
    ring
  have hsum := sum_le_sum (s := univ) fun i _ =>
    two_squares (hl i).1 (hl i).2 b x (y i)
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hp', hl', hp] at hsum
  apply (le_div_iff₀ hb).mpr
  change x^2*b ≤ ∑ i, p i * (y i)^2
  apply le_trans _ hsum
  have hx := mul_le_mul_of_nonneg_right hW
    (mul_nonneg (by positivity : 0 ≤ b+1) (sq_nonneg x))
  change x^2*b ≤ 2*(b+1)*x*(x*W) - 2*b*x*0 - (b*x)^2*1 + (b^2-1)*x^2*W
  linarith only [hx]

/-- Accuracy of Proposition 6.1 for any single-CNF oracle with the specified
one-sided accuracy. No independence or positivity of the variance is needed. -/
theorem guarantee (hB : 1 ≤ B) (hw : ∀ i, ∀ Q ∈ F i, Q.card ≤ k)
    (hn : ∀ i, scope (F i) ⊆ range n)
    (accuracy : ∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → scope G ⊆ range n →
      oracle G ≤ mass n G ∧ mass n G - oracle G ≤ 1 / (budget t B : ℚ))
    (H : Mask t → ℝ) :
    (jointEstimate B oracle F H - mean n F H)^2 ≤ variance n F H / (B:ℝ) := by
  have ha (I : Mask t) := accuracy _ (conjunction_ok hw hn I).1 (conjunction_ok hw hn I).2
  apply mixture (by positivity : 0 < (B:ℝ))
    (fun I => (probability n F I : ℝ))
    (fun I => (retained B (table oracle F) I : ℝ)) H
  · rw [← Rat.cast_sum, probability_sum, Rat.cast_one]
  · intro I
    have h := retained_bound ha I
    exact ⟨Rat.cast_nonneg.mpr h.1, Rat.cast_le.mpr h.2.1⟩
  · have h := Rat.cast_le (K := ℝ) |>.mpr (lost_mass ha)
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_div, Rat.cast_add,
      Rat.cast_natCast] using h

/-- In particular a variance of zero forces exactness, even when the table H
is nonconstant off the support of the joint distribution. -/
theorem exact_of_zero_variance (hB : 1 ≤ B) (hw : ∀ i, ∀ Q ∈ F i, Q.card ≤ k)
    (hn : ∀ i, scope (F i) ⊆ range n)
    (accuracy : ∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → scope G ⊆ range n →
      oracle G ≤ mass n G ∧ mass n G - oracle G ≤ 1 / (budget t B : ℚ))
    (H : Mask t → ℝ) (hzero : variance n F H = 0) :
    jointEstimate B oracle F H = mean n F H := by
  have h := guarantee hB hw hn accuracy H
  rw [hzero, zero_div] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- The executable rational result computes the real estimator exactly. -/
theorem rationalEstimate_cast (B : ℕ) (oracle : Form → ℚ) (F : Fin t → Form)
    (H : Mask t → ℚ) : (rationalEstimate B oracle F H : ℝ) =
    jointEstimate B oracle F (fun I => (H I : ℝ)) := by
  simp only [rationalEstimate, jointEstimate, Rat.cast_div, Rat.cast_sum, Rat.cast_mul]

/-- Unconditional accuracy with the original sunflower estimator from Section 4.
The same fixed thresholds work for every number of formulas, since only
the input budget of each intersection call changes. -/
theorem matching_joint (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ D A : ℕ, 2 ≤ D ∧ 1 ≤ A ∧
    ∀ (t B : ℕ), 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
    (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
    ∀ H : Mask t → ℝ,
    let oracle := fun G => (estimate (pickStrong k) D (cutoff k A (budget t B)) G).value
    (jointEstimate B oracle F H - mean n F H)^2 ≤ variance n F H / (B:ℝ) ∧
    (variance n F H = 0 → jointEstimate B oracle F H = mean n F H) := by
  obtain ⟨D,A,_,hd,ha,_,h⟩ := matching_sampling k r hk hr
  refine ⟨D,A,hd,ha,?_⟩
  intro t B hB n F hw hn H oracle
  have acc (G : Form) (w : ∀ Q ∈ G, Q.card ≤ k) (s : scope G ⊆ range n) :
      oracle G ≤ mass n G ∧ mass n G - oracle G ≤ 1 / (budget t B : ℚ) := by
    have h' := h (budget t B) (budget_pos t B) n G w s
    exact ⟨h'.2.1,h'.2.2.1⟩
  exact ⟨guarantee hB hw hn acc H, exact_of_zero_variance hB hw hn acc H⟩


/-- The law used above is the pushforward of the uniform bit law under the
joint truth pattern. This identity tests it against every real score table. -/
theorem mean_uniform (n : ℕ) (F : Fin t → Form) (H : Mask t → ℝ) :
    mean n F H =
      (∑ u ∈ (range n).powerset, H (pattern n F u)) / (2:ℝ)^n := by
  unfold mean
  have prob (I : Mask t) : (probability n F I : ℝ) =
      (∑ u ∈ (range n).powerset, if pattern n F u = I then (1:ℝ) else 0) / (2:ℝ)^n := by
    have he : (((2:ℚ)^n : ℚ) : ℝ) = ((2:ℚ):ℝ)^n := map_pow (Rat.castHom ℝ) 2 n
    simp [sum_boole, probability, he]
  simp only [prob, div_eq_mul_inv, mul_assoc, sum_mul]
  rw [sum_comm]
  simp [mul_comm]

/-- The variance is the average squared deviation on shared inputs. -/
theorem variance_uniform (n : ℕ) (F : Fin t → Form) (H : Mask t → ℝ) :
    variance n F H =
    (∑ u ∈ (range n).powerset, (H (pattern n F u) - mean n F H)^2) / (2:ℝ)^n :=
  mean_uniform n F (fun I => (H I - mean n F H)^2)

/-- If dependencies between the formulas make the score constant on all
assignments, the output equals that constant, including for nonconstant H. -/
theorem exact_on_support (hB : 1 ≤ B) (hw : ∀ i, ∀ Q ∈ F i, Q.card ≤ k)
    (hn : ∀ i, scope (F i) ⊆ range n)
    (accuracy : ∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → scope G ⊆ range n →
      oracle G ≤ mass n G ∧ mass n G - oracle G ≤ 1 / (budget t B : ℚ))
    (H : Mask t → ℝ) (c : ℝ) (hc : ∀ u ⊆ range n, H (pattern n F u) = c) :
    jointEstimate B oracle F H = c := by
  have hm : mean n F H = c := by
    rw [mean_uniform, sum_congr rfl (g := fun _ => c) (fun u hu => hc u (mem_powerset.mp hu)),
      sum_const, card_powerset, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  have hv : variance n F H = 0 := by
    rw [variance_uniform, hm, sum_eq_zero, zero_div]
    exact fun u hu => by rw [hc u (mem_powerset.mp hu), sub_self]; norm_num
  exact (exact_of_zero_variance hB hw hn accuracy H hv).trans hm

end MSP.Joint
