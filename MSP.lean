import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mechanistic Estimation for k-SAT

Lean 4.21.0 with Mathlib v4.21.0. This file contains the proof for sunflowers
with pairwise variable-disjoint petals. It has no local imports.

The main statement is `MSP.matching_sampling`. It collects the additive
and squared error estimates, dyadic output, tree size and query size.
`MSP.strong_work` bounds structural work given a subexponential cost envelope
for exact queries. The implementation here uses exhaustive counting at the
leaves. It is intended to specify the algorithm and run small examples.
-/

/-! ## 1. CNF syntax and semantics -/

section
/-! A literal is satisfied when its variable equals its Boolean sign.
The distinct-variable hypothesis excludes tautologies in a finite set of literals. -/
namespace MSP

abbrev Lit := ℕ × Bool
abbrev Clause := Finset Lit
abbrev Form := Finset Clause
def vars (Q : Clause) : Finset ℕ := Q.image Prod.fst
def Clean (Q : Clause) : Prop := Set.InjOn Prod.fst (Q : Set Lit)
def Hits (a : ℕ → Bool) (Q : Clause) : Prop := ∃ l ∈ Q, a l.1 = l.2
def Sat (a : ℕ → Bool) (F : Form) : Prop := ∀ Q ∈ F, Hits a Q
def deg (F : Form) (c : ℕ) (C : Clause) : ℕ :=
  (F.filter fun Q => Q.card = c ∧ C ⊆ Q).card
def vdeg (F : Form) (c x : ℕ) : ℕ :=
  (F.filter fun Q => Q.card = c ∧ x ∈ vars Q).card
def petals (A : Form) (C : Clause) : Form := A.image (fun Q => Q \ C)

end MSP
end

/-! ## 2. Packing and covering -/

section
/-! Greedy packing versus covering, for whole clauses and for residual petals. -/
namespace MSP
open Finset

def PetalPacking (C : Clause) (A : Form) : Prop :=
  ∀ Q ∈ A, ∀ R ∈ A, Q ≠ R → Disjoint (vars (Q \ C)) (vars (R \ C))

/-- Greedy maximal packing, in arbitrary enumeration order.
Every rejected petal conflicts with one of the accepted ones. -/
theorem maximal_petal_packing (C : Clause) (A : Form) :
    ∃ P ⊆ A, PetalPacking C P ∧
      ∀ Q ∈ A, Q ∈ P ∨ ∃ R ∈ P, ¬ Disjoint (vars (Q \ C)) (vars (R \ C)) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp [PetalPacking], by simp⟩
  | @insert Q A _ ih =>
    obtain ⟨P, sub, pack, cover⟩ := ih
    by_cases good : ∀ R ∈ P, Disjoint (vars (Q \ C)) (vars (R \ C))
    · refine ⟨insert Q P, insert_subset_insert Q sub, ?_, ?_⟩
      · intro R hR S hS ne
        rcases mem_insert.mp hR with rfl | hr
        · rcases mem_insert.mp hS with rfl | hs
          · exact (ne rfl).elim
          · exact good _ hs
        · rcases mem_insert.mp hS with rfl | hs
          · exact (good _ hr).symm
          · exact pack _ hr _ hs ne
      · intro R hR
        rcases mem_insert.mp hR with rfl | hr
        · exact Or.inl (mem_insert_self ..)
        rcases cover R hr with h | ⟨S, hs, col⟩
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr ⟨S, mem_insert_of_mem hs, col⟩
    · refine ⟨P, sub.trans (subset_insert Q A), pack, ?_⟩
      intro R hR
      rcases mem_insert.mp hR with rfl | hr
      · right
        by_contra no
        exact good (fun S hS => by
          by_contra bad
          exact no ⟨S, hS, bad⟩)
      · exact cover R hr

/-- A short maximal packing covers all petals, including its own. -/
theorem petal_packing_or_cover (A : Form) (C : Clause) (r h : ℕ)
    (width : ∀ Q ∈ A, (Q \ C).card ≤ r)
    (nonempty : ∀ Q ∈ A, (Q \ C).Nonempty) :
    (∃ P ⊆ A, P.card = h ∧ PetalPacking C P) ∨
    (∃ U : Finset ℕ, U.card ≤ r * h ∧ ∀ Q ∈ A, ∃ x ∈ U, x ∈ vars (Q \ C)) := by
  obtain ⟨P, sub, pack, cov⟩ := maximal_petal_packing C A
  by_cases big : h ≤ P.card
  · obtain ⟨B,hB,hc⟩ := exists_subset_card_eq big
    exact Or.inl ⟨B,hB.trans sub,hc,fun Q hQ R hR => pack Q (hB hQ) R (hB hR)⟩
  right
  refine ⟨P.biUnion (fun Q => vars (Q \ C)), ?_, ?_⟩
  · rw [Nat.mul_comm r h]
    refine (card_biUnion_le_card_mul P (fun Q => vars (Q \ C)) r ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro Q hQ
    exact (show (vars (Q \ C)).card ≤ (Q \ C).card from card_image_le).trans (width Q (sub hQ))
  · intro Q hQ
    rcases cov Q hQ with sel | ⟨R,hR,bad⟩
    · obtain ⟨l,hl⟩ := nonempty Q hQ
      have hv : l.1 ∈ vars (Q \ C) := mem_image_of_mem Prod.fst hl
      exact ⟨l.1,mem_biUnion.mpr ⟨Q,sel,hv⟩,hv⟩
    · obtain ⟨x,hx,hr⟩ := not_disjoint_iff.mp bad
      exact ⟨x,mem_biUnion.mpr ⟨R,hR,hr⟩,hx⟩

theorem packing_or_cover (F : Form) (k K : ℕ)
    (width : ∀ Q ∈ F, Q.card ≤ k) (nonempty : ∀ Q ∈ F, Q.Nonempty) :
    (∃ P ⊆ F, P.card = K ∧ ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint (vars Q) (vars R)) ∨
    (∃ U : Finset ℕ, U.card ≤ k * K ∧ ∀ Q ∈ F, ∃ x ∈ U, x ∈ vars Q) := by
  simpa [PetalPacking] using
    (petal_packing_or_cover F ∅ k K (by simpa using width) (by simpa using nonempty))

end MSP
end

/-! ## 3. Greedy packing -/

section
/-!
### A deterministic greedy packing

The packing procedure works on an arbitrary list, tracking the variables already
claimed. We order a finite set by an injective encoding only to make the answer
unambiguous when the input is presented as a Finset. All correctness arguments
apply to the original enumeration order as well.
-/
namespace MSP
open Finset

def orderedClauses (F : Form) : List Clause :=
  F.sort (Encodable.encode' Clause ⁻¹'o (· ≤ ·))

@[simp] theorem orderedClauses_spec (F : Form) : (orderedClauses F).toFinset = F := by
  simp [orderedClauses]

@[simp] theorem mem_orderedClauses {Q : Clause} {F : Form} :
    Q ∈ orderedClauses F ↔ Q ∈ F := by
  simp [orderedClauses]

@[simp] theorem orderedClauses_length (F : Form) :
    (orderedClauses F).length = F.card := by
  simp [orderedClauses]

theorem orderedClauses_nodup (F : Form) : (orderedClauses F).Nodup :=
  Finset.sort_nodup _ _

/-- The order of scanning is from the tail toward the head. -/
def greedyScan (C : Clause) : List Clause → Form × Finset ℕ
  | [] => (∅, ∅)
  | Q :: L =>
    let p := greedyScan C L
    let V := vars (Q \ C)
    if Disjoint V p.2 then (insert Q p.1, V ∪ p.2) else p

theorem greedyScan_spec (C : Clause) (L : List Clause) :
    (greedyScan C L).1 ⊆ L.toFinset ∧
    PetalPacking C (greedyScan C L).1 ∧
    (greedyScan C L).2 = (greedyScan C L).1.biUnion (fun Q => vars (Q \ C)) ∧
    ∀ Q ∈ L.toFinset, Q ∈ (greedyScan C L).1 ∨
      ∃ x ∈ (greedyScan C L).2, x ∈ vars (Q \ C) := by
  induction L with
  | nil => simp [greedyScan, PetalPacking]
  | cons Q L ih =>
    obtain ⟨sub, pack, used, cov⟩ := ih
    rw [greedyScan, List.toFinset_cons]
    by_cases h : Disjoint (vars (Q \ C)) (greedyScan C L).2
    · simp only [if_pos h]
      refine ⟨insert_subset_insert Q sub, ?_, ?_, ?_⟩
      · have good : ∀ R ∈ (greedyScan C L).1,
            Disjoint (vars (Q \ C)) (vars (R \ C)) := by
          intro R hr
          refine disjoint_left.mpr fun x hx hy => disjoint_left.mp h hx ?_
          rw [used]
          exact mem_biUnion.mpr ⟨R, hr, hy⟩
        intro R hR S hS ne
        rcases mem_insert.mp hR with rfl | hr
        · rcases mem_insert.mp hS with rfl | hs
          · exact (ne rfl).elim
          · exact good S hs
        · rcases mem_insert.mp hS with rfl | hs
          · exact (good R hr).symm
          · exact pack R hr S hs ne
      · rw [biUnion_insert, used]
      · intro R hR
        rcases mem_insert.mp hR with rfl | hr
        · exact Or.inl (mem_insert_self ..)
        rcases cov R hr with hsel | ⟨x, hx, hx'⟩
        · exact Or.inl (mem_insert_of_mem hsel)
        · exact Or.inr ⟨x, mem_union_right _ hx, hx'⟩
    · simp only [if_neg h]
      refine ⟨sub.trans (subset_insert Q _), pack, used, ?_⟩
      intro R hR
      rcases mem_insert.mp hR with rfl | hr
      · obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
        exact Or.inr ⟨x,hy,hx⟩
      · exact cov R hr

def greedy (F : Form) (C : Clause) : Form := (greedyScan C (orderedClauses F)).1

theorem greedy_sub (F : Form) (C : Clause) : greedy F C ⊆ F := by
  simpa only [greedy, orderedClauses_spec] using (greedyScan_spec C (orderedClauses F)).1

theorem greedy_pack (F : Form) (C : Clause) : PetalPacking C (greedy F C) :=
  (greedyScan_spec C (orderedClauses F)).2.1

/-- A directly computed hitting set for the residual clauses. -/
def greedyVars (F : Form) (C : Clause) : Finset ℕ := (greedyScan C (orderedClauses F)).2

theorem greedyVars_spec (F : Form) (C : Clause) (k : ℕ)
    (width : ∀ Q ∈ F, (Q \ C).card ≤ k) (hne : ∀ Q ∈ F, (Q \ C).Nonempty) :
    (greedyVars F C).card ≤ k * (greedy F C).card ∧
      ∀ Q ∈ F, ∃ x ∈ greedyVars F C, x ∈ vars (Q \ C) := by
  obtain ⟨sub, _, used, cov⟩ := greedyScan_spec C (orderedClauses F)
  rw [orderedClauses_spec] at sub cov
  unfold greedyVars greedy
  constructor
  · rw [used, Nat.mul_comm]
    apply card_biUnion_le_card_mul
    intro Q hQ
    exact (show (vars (Q \ C)).card ≤ (Q \ C).card from card_image_le).trans
      (width Q (sub hQ))
  · intro Q hQ
    rcases cov Q hQ with sel | col
    · obtain ⟨l,hl⟩ := hne Q hQ
      have hv : l.1 ∈ vars (Q \ C) := mem_image_of_mem Prod.fst hl
      rw [used]
      exact ⟨l.1, mem_biUnion.mpr ⟨Q,sel,hv⟩, hv⟩
    · exact col

theorem greedy_cover (F : Form) (C : Clause) (k K : ℕ)
    (width : ∀ Q ∈ F, (Q \ C).card ≤ k) (hne : ∀ Q ∈ F, (Q \ C).Nonempty)
    (h : (greedy F C).card < K) :
    ∃ U : Finset ℕ, U.card ≤ k * K ∧ ∀ Q ∈ F, ∃ x ∈ U, x ∈ vars (Q \ C) := by
  obtain ⟨bound, cov⟩ := greedyVars_spec F C k width hne
  exact ⟨greedyVars F C, bound.trans (Nat.mul_le_mul_left k h.le), cov⟩

/-- A deterministic truncation when only h members of a large packing are wanted. -/
def firstClauses (F : Form) (h : ℕ) : Form :=
  ((orderedClauses F).take h).toFinset

theorem firstClauses_sub (F : Form) (h : ℕ) : firstClauses F h ⊆ F := by
  intro Q hQ
  exact mem_orderedClauses.mp (List.mem_of_mem_take (List.mem_toFinset.mp hQ))

theorem firstClauses_card (F : Form) (h : ℕ) (hh : h ≤ F.card) :
    (firstClauses F h).card = h := by
  rw [firstClauses, List.toFinset_card_of_nodup
    ((orderedClauses_nodup F).sublist (List.take_sublist _ _)), List.length_take,
    orderedClauses_length, min_eq_left hh]

end MSP
end

/-! ## 4. Lemma 2.1. Existence of a signed sunflower -/

section
/-!
### Signed sunflowers with variable-disjoint petals

The high-degree lemma of Section 2. The recursion remembers the original
clauses. Its state consists of a shared core C, an active subfamily A, and
the residual width r. We never count two signs as disjoint variables.
-/
namespace MSP
open Finset

def strongCut (j h : ℕ) : ℕ := 2 ^ j * (j - 1).factorial * h ^ (j - 1)

/-- A literal removed from a clean clause takes its variable with it. -/
theorem petal_avoids_core {Q C : Clause} (clean : Clean Q) (sub : C ⊆ Q) :
    Disjoint (vars (Q \ C)) (vars C) := by
  apply Finset.disjoint_left.mpr
  intro x hx hc
  obtain ⟨p, hp, hpx⟩ := mem_image.mp hx
  obtain ⟨q, hq, hqx⟩ := mem_image.mp hc
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hp
  have he : p = q := clean hin (sub hq) (hpx.trans hqx.symm)
  exact hout (he.symm ▸ hq)

/-- Signed pigeonhole principle. If U hits every residual clause, some
signed literal in the residual clauses occurs more than t times. -/
private theorem popular_sign (C : Clause) (A : Form) (U : Finset ℕ) (t : ℕ)
    (hit : ∀ Q ∈ A, ∃ x ∈ U, x ∈ vars (Q \ C))
    (many : 2 * U.card * t < A.card) :
    ∃ l : Lit, l.1 ∈ U ∧ l ∉ C ∧ t < (A.filter fun Q => l ∈ Q).card := by
  classical
  let V := (U.image fun x => (x,false)) ∪ (U.image fun x => (x,true))
  have size : V.card ≤ 2 * U.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have v_mem (l : Lit) : l ∈ V ↔ l.1 ∈ U := by
    rcases l with ⟨x, _ | _⟩ <;> simp [V]
  let T := V \ C
  let f (l : Lit) := A.filter fun Q => l ∈ Q
  have cov : A ⊆ T.biUnion f := by
    intro Q hQ
    obtain ⟨x,hx,hs⟩ := hit Q hQ
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hl
    exact mem_biUnion.mpr ⟨l, mem_sdiff.mpr ⟨(v_mem l).mpr hx, hout⟩,
      mem_filter.mpr ⟨hQ,hin⟩⟩
  by_contra no
  have small : ∀ l ∈ T, (f l).card ≤ t := by
    intro l hl
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hl
    exact Nat.le_of_not_gt (fun h => no ⟨l,(v_mem l).mp hin,hout,h⟩)
  have bound : T.card ≤ 2 * U.card :=
    (card_le_card (show T ⊆ V from sdiff_subset)).trans size
  exact (Nat.not_le_of_lt many) ((card_le_card cov).trans
    ((card_biUnion_le_card_mul T f t small).trans (Nat.mul_le_mul_right _ bound)))

private def residualCut (h r : ℕ) := 2 ^ r * r.factorial * h ^ r

private theorem residual_step (h r : ℕ) :
    residualCut h (r+1) = 2 * ((r+1) * h) * residualCut h r := by
  unfold residualCut
  rw [pow_succ, pow_succ, Nat.factorial_succ]
  ac_rfl

/-- If the packing is short, enlarge the current core by one literal.
At residual width zero, duplicate removal gives the contradiction. -/
private theorem grow_core {j h : ℕ} (r : ℕ) (C : Clause) (A : Form)
    (width : C.card + r = j)
    (family : ∀ Q ∈ A, Q.card = j ∧ C ⊆ Q)
    (many : residualCut h r < A.card) :
    ∃ (D : Clause) (P : Form), C ⊆ D ∧ D.card < j ∧ P ⊆ A ∧ P.card = h ∧
      (∀ Q ∈ P, Q.card = j ∧ D ⊆ Q) ∧ PetalPacking D P := by
  induction r generalizing C A with
  | zero =>
    have sub : A ⊆ {C} := by
      intro Q hQ
      obtain ⟨he,hs⟩ := family Q hQ
      exact mem_singleton.mpr (eq_of_subset_of_card_le hs (by omega)).symm
    have small := card_le_card sub
    simp [residualCut] at many
    rw [card_singleton] at small
    omega
  | succ r ih =>
    have size : ∀ Q ∈ A, (Q \ C).card = r+1 := by
      intro Q hQ
      obtain ⟨he,hs⟩ := family Q hQ
      rw [card_sdiff hs]; omega
    rcases petal_packing_or_cover A C (r+1) h (fun Q hQ => (size Q hQ).le)
        (fun Q hQ => card_pos.mp (by rw [size Q hQ]; omega)) with
      ⟨B,hB,hc,hpack⟩ | ⟨U,hU,hit⟩
    · exact ⟨C,B,Subset.rfl,by omega,hB,hc,fun Q hQ => family Q (hB hQ),hpack⟩
    rw [residual_step] at many
    obtain ⟨l,_,hout,hlarge⟩ := popular_sign C A U (residualCut h r) hit
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)) many)
    have hwidth : (insert l C).card + r = j := by rw [card_insert_of_notMem hout]; omega
    have hfam : ∀ Q ∈ A.filter (fun Q => l ∈ Q), Q.card = j ∧ insert l C ⊆ Q := by
      intro Q hQ
      obtain ⟨ha,hl⟩ := mem_filter.mp hQ
      obtain ⟨he,hs⟩ := family Q ha
      exact ⟨he,insert_subset hl hs⟩
    obtain ⟨D,B,hD,hj,hB,hc,hfam',hpack⟩ := ih (insert l C) _ hwidth hfam hlarge
    exact ⟨D,B,(subset_insert l C).trans hD,hj,hB.trans (filter_subset _ _),hc,hfam',hpack⟩

/-- The manuscript's degree threshold suffices, even when both signs of x occur. -/
theorem strong_exists {F : Form} {j h x : ℕ} (hj : 2 ≤ j) (_hh : 2 ≤ h)
    (high : strongCut j h < vdeg F j x) :
    ∃ (C : Clause) (A : Form), x ∈ vars C ∧ C.Nonempty ∧ C.card < j ∧
      A ⊆ F ∧ A.card = h ∧ (∀ Q ∈ A, Q.card = j ∧ C ⊆ Q) ∧ PetalPacking C A := by
  let W := F.filter (fun Q => Q.card = j ∧ x ∈ vars Q)
  have hit : ∀ Q ∈ W, ∃ y ∈ ({x} : Finset ℕ), y ∈ vars (Q \ ∅) := by
    intro Q hQ
    exact ⟨x,mem_singleton_self _,by simpa using (mem_filter.mp hQ).2.2⟩
  have hs : 2 * ({x} : Finset ℕ).card * residualCut h (j-1) = strongCut j h := by
    rw [card_singleton, mul_one]
    unfold strongCut residualCut
    conv => rhs; lhs; lhs; rw [show j = (j-1)+1 by omega, pow_succ]
    ac_rfl
  obtain ⟨l,hx,_,hlarge⟩ := popular_sign ∅ W {x} (residualCut h (j-1)) hit (by rw [hs]; exact high)
  have hfam : ∀ Q ∈ W.filter (fun Q => l ∈ Q), Q.card = j ∧ ({l} : Clause) ⊆ Q := by
    intro Q hQ
    obtain ⟨ha,hl⟩ := mem_filter.mp hQ
    exact ⟨(mem_filter.mp ha).2.1, singleton_subset_iff.mpr hl⟩
  obtain ⟨D,B,hD,hd,hB,hc,hfam',hpack⟩ := grow_core (j-1) {l} _
    (by rw [card_singleton]; omega) hfam hlarge
  have hl := singleton_subset_iff.mp hD
  exact ⟨D,B,mem_image.mpr ⟨l,hl,mem_singleton.mp hx⟩,⟨l,hl⟩,hd,
    hB.trans ((filter_subset _ W).trans (filter_subset _ F)),hc,hfam',hpack⟩

/-- Each variable can occur in at most one new petal of a fixed width. -/
theorem petal_vdeg_le_one {C : Clause} {A : Form} (pack : PetalPacking C A) (j x : ℕ) :
    vdeg (petals A C) j x ≤ 1 := by
  unfold vdeg
  apply card_le_one.mpr
  intro P hP Q hQ
  obtain ⟨ha,_,hx⟩ := mem_filter.mp hP
  obtain ⟨hb,_,hy⟩ := mem_filter.mp hQ
  obtain ⟨R,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hb
  by_cases e : R = S
  · rw [e]
  · exact (Finset.disjoint_left.mp (pack R hr S hs e) hx hy).elim

theorem petal_deg_le_one {C S : Clause} {A : Form} (pack : PetalPacking C A)
    (j : ℕ) (hne : S.Nonempty) : deg (petals A C) j S ≤ 1 := by
  obtain ⟨l,hl⟩ := hne
  refine le_trans (card_le_card ?_) (petal_vdeg_le_one pack j l.1)
  intro Q hQ
  obtain ⟨hin,he,hs⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨hin,he,mem_image_of_mem Prod.fst (hs hl)⟩

end MSP
end

/-! ## 5. Algorithm 3.2. Normalization and splitting -/

section
/-!
### Clause normalization and the counting-preserving split

The raw children keep the old clauses. Each selected clause is subsumed by its core
or by its petal and disappears during normalization. The partition follows by splitting on the
truth value of the core.
-/
namespace MSP

def Reduced (F : Form) : Prop := ∀ P ∈ F, ∀ Q ∈ F, P ⊆ Q → P = Q

def pruneSupersets (F : Form) : Form :=
  F.filter fun Q => ¬ ∃ P ∈ F, P ⊂ Q

def normalize (F : Form) : Form :=
  pruneSupersets (F.filter fun Q => (vars Q).card = Q.card)

def negUnits (C : Clause) : Form :=
  C.image fun l => ({(l.1, !l.2)} : Clause)

def child (F A : Form) (C : Clause) (b : Bool) : Form :=
  pruneSupersets (F ∪ (if b then {C} else petals A C ∪ negUnits C))

structure SplitOK (F A : Form) (C : Clause) (c : ℕ) : Prop where
  reduced : Reduced F
  clean : ∀ Q ∈ F, Clean Q
  sub : A ⊆ F
  sel : A.Nonempty
  core : C.Nonempty
  small : C.card < c
  shape : ∀ Q ∈ A, Q.card = c ∧ C ⊆ Q

variable {F G A : Form} {C Q P : Clause} {c k : ℕ}

theorem pruneSupersets_sub (F : Form) : pruneSupersets F ⊆ F :=
  Finset.filter_subset _ _

theorem pruneSupersets_reduced (F : Form) : Reduced (pruneSupersets F) := by
  intro P hP Q hQ hPQ
  apply Finset.Subset.antisymm hPQ
  by_contra h
  exact (Finset.mem_filter.mp hQ).2 ⟨P, pruneSupersets_sub F hP, hPQ, h⟩

theorem pruneSupersets_min (hQ : Q ∈ F) : ∃ P ∈ pruneSupersets F, P ⊆ Q := by
  let L := F.filter fun R => R ⊆ Q
  have h : L.Nonempty := ⟨Q, Finset.mem_filter.mpr ⟨hQ, Finset.Subset.refl _⟩⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image L Finset.card h
  obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hP
  refine ⟨P, Finset.mem_filter.mpr ⟨hp, ?_⟩, hs⟩
  rintro ⟨R, hr, hlt⟩
  exact (not_lt_of_ge (hmin R (Finset.mem_filter.mpr
    ⟨hr, Finset.Subset.trans hlt.1 hs⟩))) (Finset.card_lt_card hlt)

theorem hits_mono {a : ℕ → Bool} (hPQ : P ⊆ Q) (hp : Hits a P) : Hits a Q := by
  obtain ⟨l, hl, ht⟩ := hp
  exact ⟨l, hPQ hl, ht⟩

theorem sat_pruneSupersets (a : ℕ → Bool) (F : Form) :
    Sat a (pruneSupersets F) ↔ Sat a F := by
  constructor
  · intro h Q hQ
    obtain ⟨P, hp, hs⟩ := pruneSupersets_min hQ
    exact hits_mono hs (h P hp)
  · intro h Q hQ
    exact h Q (pruneSupersets_sub F hQ)

theorem normalize_sub (F : Form) : normalize F ⊆ F :=
  Finset.Subset.trans (pruneSupersets_sub _) (Finset.filter_subset _ _)

theorem normalize_reduced (F : Form) : Reduced (normalize F) :=
  pruneSupersets_reduced _

theorem normalize_clean (F : Form) : ∀ Q ∈ normalize F, Clean Q := by
  intro Q hQ
  have hm : Q ∈ F.filter (fun R => (vars R).card = R.card) := pruneSupersets_sub _ hQ
  exact Finset.card_image_iff.mp (Finset.mem_filter.mp hm).2

theorem clean_of_not_hits {a : ℕ → Bool} (h : ¬ Hits a Q) : Clean Q := by
  rintro ⟨x, b⟩ hx ⟨y, d⟩ hy he
  change x = y at he
  subst y
  have hb : a x ≠ b := fun e => h ⟨(x,b), hx, e⟩
  have hd : a x ≠ d := fun e => h ⟨(x,d), hy, e⟩
  cases b <;> cases d <;> cases ha : a x <;> simp_all

theorem sat_normalize (a : ℕ → Bool) (F : Form) : Sat a (normalize F) ↔ Sat a F := by
  rw [normalize, sat_pruneSupersets]
  constructor
  · intro h Q hQ
    by_contra bad
    have hc : (vars Q).card = Q.card := Finset.card_image_iff.mpr (clean_of_not_hits bad)
    exact bad (h Q (Finset.mem_filter.mpr ⟨hQ, hc⟩))
  · intro h Q hQ
    exact h Q (Finset.mem_filter.mp hQ).1

theorem negUnit_width (h : Q ∈ negUnits C) : Q.card = 1 := by
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.card_singleton _

theorem sat_negUnits (a : ℕ → Bool) (C : Clause) :
    Sat a (negUnits C) ↔ ¬ Hits a C := by
  constructor
  · intro h
    rintro ⟨l, hl, ha⟩
    have hm : ({(l.1,!l.2)} : Clause) ∈ negUnits C := Finset.mem_image_of_mem _ hl
    obtain ⟨x, hx, he⟩ := h _ hm
    obtain rfl := Finset.mem_singleton.mp hx
    have bad : a l.1 = (!l.2) := he
    rw [ha] at bad
    cases hbit : l.2 <;> simp [hbit] at bad
  · intro h R hr
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
    have hn : a l.1 ≠ l.2 := fun he => h ⟨l, hl, he⟩
    refine ⟨(l.1,!l.2), Finset.mem_singleton_self _, ?_⟩
    change a l.1 = (!l.2)
    cases ha : a l.1 <;> cases hb : l.2 <;> simp_all

theorem sat_union_iff (a : ℕ → Bool) (F G : Form) :
    Sat a (F ∪ G) ↔ Sat a F ∧ Sat a G := by
  constructor
  · intro h
    exact ⟨fun Q hQ => h Q (Finset.mem_union_left _ hQ),
           fun Q hQ => h Q (Finset.mem_union_right _ hQ)⟩
  · rintro ⟨hf, hg⟩ Q hQ
    exact (Finset.mem_union.mp hQ).elim (hf Q) (hg Q)

theorem sat_pos (a : ℕ → Bool) (F A : Form) (C : Clause) :
    Sat a (child F A C true) ↔ Sat a F ∧ Hits a C := by
  simp only [child, if_true, sat_pruneSupersets, sat_union_iff]
  simp [Sat]

namespace SplitOK

variable (s : SplitOK F A C c)
include s

theorem sat_neg (a : ℕ → Bool) :
    Sat a (child F A C false) ↔ Sat a F ∧ ¬ Hits a C := by
  simp only [child, Bool.false_eq_true, if_false, sat_pruneSupersets, sat_union_iff,
    sat_negUnits]
  constructor
  · rintro ⟨hf, _, hn⟩
    exact ⟨hf, hn⟩
  · rintro ⟨hf, hn⟩
    refine ⟨hf, ?_, hn⟩
    intro R hr
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨l, hl, ht⟩ := hf Q (s.sub hQ)
    exact ⟨l, Finset.mem_sdiff.mpr ⟨hl, fun hc => hn ⟨l, hc, ht⟩⟩, ht⟩

theorem partition (a : ℕ → Bool) :
    Sat a F ↔ Sat a (child F A C true) ∨ Sat a (child F A C false) := by
  rw [sat_pos, s.sat_neg]
  exact ⟨fun h => (Classical.em (Hits a C)).imp (fun e => ⟨h, e⟩) (fun e => ⟨h, e⟩),
    fun h => h.elim And.left And.left⟩

theorem exclusive (a : ℕ → Bool) :
    Sat a (child F A C true) → Sat a (child F A C false) → False := by
  rw [sat_pos, s.sat_neg]
  exact fun h g => g.2 h.2

/-- An old clause cannot be contained in a proper subset of a selected clause. -/
theorem no_old {R : Clause} (hR : R ∈ A) (hl : P ⊂ R) (hQ : Q ∈ F) : ¬ Q ⊆ P := by
  intro hs
  have he := s.reduced Q hQ R (s.sub hR) (Finset.Subset.trans hs hl.1)
  subst Q
  exact hl.2 hs

theorem core_strict (hQ : Q ∈ A) : C ⊂ Q := by
  obtain ⟨hw, hs⟩ := s.shape Q hQ
  exact ⟨hs, fun hb => (not_le_of_gt s.small) (hw ▸ Finset.card_le_card hb)⟩

theorem petal_strict (hQ : Q ∈ A) : Q \ C ⊂ Q := by
  obtain ⟨l, hl⟩ := s.core
  exact ⟨Finset.sdiff_subset, fun hb =>
    (Finset.mem_sdiff.mp (hb ((s.shape Q hQ).2 hl))).2 hl⟩

theorem petal_width (hP : P ∈ petals A C) : P.card = c - C.card := by
  obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hP
  rw [Finset.card_sdiff (s.shape R hr).2, (s.shape R hr).1]

theorem petals_card : (petals A C).card = A.card := by
  apply Finset.card_image_iff.mpr
  intro P hP Q hQ h
  have hp := (s.shape P hP).2
  have hq := (s.shape Q hQ).2
  change P \ C = Q \ C at h
  calc
    P = P \ C ∪ C := (Finset.sdiff_union_of_subset hp).symm
    _ = Q \ C ∪ C := by rw [h]
    _ = Q := Finset.sdiff_union_of_subset hq

theorem units_avoid_petals (hQ : Q ∈ negUnits C) (hP : P ∈ petals A C) : ¬ Q ⊆ P := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hP
  intro hs
  have hmem := (Finset.mem_sdiff.mp (hs (Finset.mem_singleton_self _))).1
  have he := s.clean R (s.sub hr) hmem ((s.shape R hr).2 hl) rfl
  have he' : (!l.2) = l.2 := congrArg Prod.snd he
  cases hb : l.2 <;> simp [hb] at he'

theorem core_fresh : C ∈ child F A C true \ F := by
  obtain ⟨R, hr⟩ := s.sel
  have hn : ∀ Q ∈ F, ¬ Q ⊆ C := fun _ hQ => s.no_old hr (s.core_strict hr) hQ
  refine Finset.mem_sdiff.mpr ⟨?_, fun hc => hn C hc (Finset.Subset.refl _)⟩
  simp only [child, if_true, pruneSupersets]
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
  rintro ⟨Q, hQ, hl⟩
  rcases Finset.mem_union.mp hQ with h|h
  · exact hn Q h hl.1
  · obtain rfl := Finset.mem_singleton.mp h
    exact hl.2 (Finset.Subset.refl _)

theorem petals_fresh : petals A C ⊆ child F A C false \ F := by
  intro P hP
  obtain ⟨R, hr, he⟩ := Finset.mem_image.mp hP
  change R \ C = P at he
  have hn : ∀ Q ∈ F, ¬ Q ⊆ P := by
    rw [← he]
    exact fun _ hQ => s.no_old hr (s.petal_strict hr) hQ
  refine Finset.mem_sdiff.mpr ⟨?_, fun hp => hn P hp (Finset.Subset.refl _)⟩
  simp only [child, Bool.false_eq_true, if_false, pruneSupersets]
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ hP), ?_⟩
  rintro ⟨Q, hQ, hl⟩
  rcases Finset.mem_union.mp hQ with h|h
  · exact hn Q h hl.1
  rcases Finset.mem_union.mp h with hp|hu
  · exact (Nat.ne_of_lt (Finset.card_lt_card hl))
      ((s.petal_width hp).trans (s.petal_width hP).symm)
  · exact s.units_avoid_petals hu hP hl.1

omit s in
theorem fresh_sub (_s : SplitOK F A C c) (b : Bool) :
    child F A C b \ F ⊆ (if b then {C} else petals A C ∪ negUnits C) := by
  intro Q hQ
  obtain ⟨hc, hn⟩ := Finset.mem_sdiff.mp hQ
  exact (Finset.mem_union.mp (pruneSupersets_sub _ hc)).resolve_left hn

theorem removed (b : Bool) (h : Q ∈ F \ child F A C b) :
    ∃ P ∈ child F A C b \ F, P ⊂ Q := by
  obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨P, hp, hs⟩ := pruneSupersets_min (F := F ∪ (if b then {C} else petals A C ∪ negUnits C))
    (Finset.mem_union_left _ hq)
  have hnew : P ∉ F := by
    intro ho
    have he := s.reduced P ho Q hq hs
    subst P
    exact hn hp
  exact ⟨P, Finset.mem_sdiff.mpr ⟨hp, hnew⟩, hs, fun hback =>
    hnew ((Finset.Subset.antisymm hs hback).symm ▸ hq)⟩

omit s in
theorem child_reduced (_s : SplitOK F A C c) (b : Bool) : Reduced (child F A C b) := pruneSupersets_reduced _

/-- New clauses are cores, petals or units. In particular no new clause is empty. -/
theorem fresh_width (b : Bool) (hQ : Q ∈ child F A C b \ F) :
    1 ≤ Q.card ∧ Q.card < c := by
  have h1 := Finset.card_pos.mpr s.core
  have h2 := s.small
  have h := s.fresh_sub b hQ
  cases b
  · rcases Finset.mem_union.mp h with hp|hu
    · rw [s.petal_width hp]
      omega
    · rw [negUnit_width hu]
      omega
  · obtain rfl := Finset.mem_singleton.mp h
    omega

theorem child_nonempty (b : Bool) (hne : ∀ R ∈ F, R.Nonempty) :
    ∀ Q ∈ child F A C b, Q.Nonempty := by
  intro Q hQ
  by_cases ho : Q ∈ F
  · exact hne Q ho
  · exact Finset.card_pos.mp (s.fresh_width b (Finset.mem_sdiff.mpr ⟨hQ, ho⟩)).1

theorem child_width (b : Bool) (hw : ∀ R ∈ F, R.card ≤ k) :
    ∀ Q ∈ child F A C b, Q.card ≤ k := by
  obtain ⟨R, hr⟩ := s.sel
  have hc : c ≤ k := (s.shape R hr).1 ▸ hw R (s.sub hr)
  intro Q hQ
  by_cases ho : Q ∈ F
  · exact hw Q ho
  · exact le_trans (s.fresh_width b (Finset.mem_sdiff.mpr ⟨hQ, ho⟩)).2.le hc

theorem child_clean (b : Bool) : ∀ Q ∈ child F A C b, Clean Q := by
  intro Q hQ
  by_cases ho : Q ∈ F
  · exact s.clean Q ho
  have h := s.fresh_sub b (Finset.mem_sdiff.mpr ⟨hQ, ho⟩)
  cases b
  · rcases Finset.mem_union.mp h with hp|hu
    · obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hp
      exact Set.InjOn.mono (Finset.coe_subset.mpr Finset.sdiff_subset) (s.clean R (s.sub hr))
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
      rw [Clean, Finset.coe_singleton]
      exact Set.injOn_singleton _ _
  · obtain rfl := Finset.mem_singleton.mp h
    obtain ⟨R, hr⟩ := s.sel
    exact Set.InjOn.mono (Finset.coe_subset.mpr (s.shape R hr).2) (s.clean R (s.sub hr))

theorem child_vars (b : Bool) :
    ∀ Q ∈ child F A C b, ∃ R ∈ F, vars Q ⊆ vars R := by
  intro Q hQ
  by_cases ho : Q ∈ F
  · exact ⟨Q, ho, Finset.Subset.refl _⟩
  have h := s.fresh_sub b (Finset.mem_sdiff.mpr ⟨hQ, ho⟩)
  cases b
  · rcases Finset.mem_union.mp h with hp|hu
    · obtain ⟨R, hr, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨R, s.sub hr, Finset.image_subset_image Finset.sdiff_subset⟩
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨R, hr⟩ := s.sel
      refine ⟨R, s.sub hr, ?_⟩
      intro x hx
      obtain ⟨m, hm, hx⟩ := Finset.mem_image.mp hx
      obtain rfl := Finset.mem_singleton.mp hm
      exact Finset.mem_image.mpr ⟨l, (s.shape R hr).2 hl, hx⟩
  · obtain rfl := Finset.mem_singleton.mp h
    obtain ⟨R, hr⟩ := s.sel
    exact ⟨R, s.sub hr, Finset.image_subset_image (s.shape R hr).2⟩

end SplitOK
end MSP
end

/-! ## 6. Strict decrease and termination -/

section
/-!
### A decreasing size measure for sparsification

A selected family of at least two clauses suffices for strict decrease. In the false
branch the selected clauses lose more literals than the new units add.
-/

namespace MSP

def occurrences (F : Form) : ℕ := ∑ Q ∈ F, Q.card

variable {F A : Form} {C : Clause} {c : ℕ}

theorem occurrences_mono (h : A ⊆ F) : occurrences A ≤ occurrences F :=
  Finset.sum_le_sum_of_subset h

theorem occurrences_union_le (F A : Form) :
    occurrences (F ∪ A) ≤ occurrences F + occurrences A := by
  have he : occurrences (F ∪ A) + occurrences (F ∩ A) = occurrences F + occurrences A :=
    Finset.sum_union_inter
  omega

theorem occurrences_eq {n : ℕ} (h : ∀ Q ∈ A, Q.card = n) :
    occurrences A = A.card * n := by
  rw [occurrences, Finset.sum_eq_card_nsmul h]
  simp

theorem occurrences_negUnits (C : Clause) : occurrences (negUnits C) ≤ C.card := by
  rw [occurrences_eq (fun _ h => negUnit_width h), mul_one]
  exact Finset.card_image_le

theorem occurrences_card (h : ∀ Q ∈ F, Q.Nonempty) : F.card ≤ occurrences F := by
  have hc : (∑ _ ∈ F, (1 : ℕ)) ≤ occurrences F :=
    Finset.sum_le_sum (fun _ hQ => Finset.card_pos.mpr (h _ hQ))
  simpa using hc

theorem occurrences_width {k : ℕ} (h : ∀ Q ∈ F, Q.card ≤ k) :
    occurrences F ≤ F.card * k := by
  simpa [occurrences] using (Finset.sum_le_card_nsmul F Finset.card k h)

namespace SplitOK
variable (s : SplitOK F A C c)
include s

theorem not_selected (b : Bool) {Q : Clause} (hQ : Q ∈ child F A C b) : Q ∉ A := by
  intro hA
  have hn := (Finset.mem_filter.mp hQ).2
  cases b
  · exact hn ⟨Q \ C, Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hA)), s.petal_strict hA⟩
  · exact hn ⟨C, Finset.mem_union_right _ (Finset.mem_singleton_self _), s.core_strict hA⟩

theorem child_subset (b : Bool) :
    child F A C b ⊆ (F \ A) ∪ (if b then {C} else petals A C ∪ negUnits C) := by
  intro Q hQ
  by_cases h : Q ∈ F
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, s.not_selected b hQ⟩)
  · exact Finset.mem_union_right _ (s.fresh_sub b (Finset.mem_sdiff.mpr ⟨hQ, h⟩))

theorem child_occurrences (b : Bool) :
    occurrences (child F A C b) + A.card * C.card ≤ occurrences F + C.card := by
  have ho : occurrences (F \ A) + occurrences A = occurrences F := Finset.sum_sdiff s.sub
  rw [occurrences_eq (fun Q hQ => (s.shape Q hQ).1)] at ho
  have hb := (occurrences_mono (s.child_subset b)).trans (occurrences_union_le _ _)
  have hm : A.card * C.card ≤ A.card * c := Nat.mul_le_mul_left _ s.small.le
  cases b
  · have hp := occurrences_union_le (petals A C) (negUnits C)
    rw [occurrences_eq (fun Q hQ => s.petal_width hQ), s.petals_card, Nat.mul_sub] at hp
    have hu := occurrences_negUnits C
    simp only [Bool.false_eq_true, if_false] at hb
    omega
  · have he : occurrences {C} = C.card := by simp [occurrences]
    simp only [if_true] at hb
    omega

theorem child_decreases (b : Bool) (hA : 2 ≤ A.card) :
    occurrences (child F A C b) < occurrences F := by
  have h1 := s.child_occurrences b
  have h2 := Nat.mul_le_mul_right C.card hA
  have h3 := Finset.card_pos.mpr s.core
  omega

end SplitOK
end MSP
end

/-! ## 7. Satisfying fractions under the uniform measure -/

section
/-!
### Counting models on a finite cube

An assignment is encoded by the set of indices set to true. We prove independence
on disjoint supports by a bijection, including the exact factor for unused bits.
The variable-disjointness in the error estimate is that of the packing.
-/
namespace MSP
open Finset
section

def scope (F : Form) : Finset ℕ := F.biUnion vars
def assignOf (u : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ u)
def models (S : Finset ℕ) (F : Form) : Finset (Finset ℕ) :=
  S.powerset.filter fun u => ∀ Q ∈ F, ∃ l ∈ Q, assignOf u l.1 = l.2

theorem mem_models {u S : Finset ℕ} {F : Form} :
    u ∈ models S F ↔ u ⊆ S ∧ Sat (assignOf u) F := by
  simp only [models, mem_filter, mem_powerset, Sat, Hits]

def massOn (S : Finset ℕ) (F : Form) : ℚ := ((models S F).card : ℚ) / 2 ^ S.card
def mass (n : ℕ) (F : Form) : ℚ := massOn (range n) F

theorem massOn_nonneg (S : Finset ℕ) (F : Form) : 0 ≤ massOn S F :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by decide : (0 : ℚ) ≤ 2) _)

theorem mass_nonneg (n : ℕ) (F : Form) : 0 ≤ mass n F := massOn_nonneg _ _

theorem massOn_empty (S : Finset ℕ) : massOn S ∅ = 1 := by
  have hm : models S ∅ = S.powerset := by ext; simp [mem_models, Sat]
  rw [massOn, hm, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
    div_self (pow_ne_zero _ (by decide : (2 : ℚ) ≠ 0))]

theorem mass_empty (n : ℕ) : mass n ∅ = 1 := massOn_empty _

theorem mass_zero (n : ℕ) {F : Form} (h : ∅ ∈ F) : mass n F = 0 := by
  have hm : models (range n) F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hh := (mem_models.mp ha).2 ∅ h
    simp [Hits] at hh
  simp [mass, massOn, hm]

theorem massOn_antitone (S : Finset ℕ) {F G : Form} (h : F ⊆ G) :
    massOn S G ≤ massOn S F := by
  have hs : models S G ⊆ models S F := by
    intro u hu
    obtain ⟨hu, ha⟩ := mem_models.mp hu
    exact mem_models.mpr ⟨hu, fun Q hq => ha Q (h hq)⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (pow_nonneg (by decide : (0 : ℚ) ≤ 2) _)

theorem mass_antitone (n : ℕ) {F G : Form} (h : F ⊆ G) : mass n G ≤ mass n F :=
  massOn_antitone _ h

theorem mass_le_one (n : ℕ) (F : Form) : mass n F ≤ 1 :=
  (mass_antitone n (empty_subset F)).trans_eq (mass_empty n)

/-- Additivity for a split with disjoint solution sets. -/
theorem mass_split (n : ℕ) {F G H : Form}
    (hs : ∀ a, Sat a F ↔ Sat a G ∨ Sat a H)
    (hd : ∀ a, Sat a G → Sat a H → False) :
    mass n F = mass n G + mass n H := by
  let S := range n
  have h : models S F = models S G ∪ models S H := by
    ext u
    simp only [mem_union, mem_models, hs, and_or_left]
  have d : Disjoint (models S G) (models S H) := by
    rw [disjoint_left]
    intro u hg hh
    exact hd _ (mem_models.mp hg).2 (mem_models.mp hh).2
  change massOn S F = massOn S G + massOn S H
  unfold massOn
  rw [h, card_union_of_disjoint d, Nat.cast_add, add_div]

/-- Values outside the support do not affect evaluation. -/
theorem sat_agree {F : Form} {u v : Finset ℕ}
    (h : ∀ x ∈ scope F, x ∈ u ↔ x ∈ v) (hu : Sat (assignOf u) F) :
    Sat (assignOf v) F := by
  intro Q hQ
  obtain ⟨l, hl, hv⟩ := hu Q hQ
  have hm : l.1 ∈ scope F := mem_biUnion.mpr ⟨Q, hQ, mem_image_of_mem _ hl⟩
  refine ⟨l, hl, ?_⟩
  simpa only [assignOf, h _ hm] using hv

private theorem restrict_left {S T u v : Finset ℕ} (d : Disjoint S T)
    (hu : u ⊆ S) (hv : v ⊆ T) : (u ∪ v) ∩ S = u := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hs⟩
    · exact hx
    · exact (disjoint_left.mp d hs (hv hx)).elim
  · exact fun hx => ⟨Or.inl hx, hu hx⟩

private theorem merge_restrict {w S T : Finset ℕ} (h : w ⊆ S ∪ T) :
    (w ∩ S) ∪ (w ∩ T) = w := by
  ext x
  simp only [mem_union, mem_inter, ← and_or_left]
  exact and_iff_left_of_imp (fun hx => mem_union.mp (h hx))


/-- The model count factors by disjointness of the sets of input coordinates. -/
theorem models_product {S T : Finset ℕ} {F G : Form} (d : Disjoint S T)
    (hf : scope F ⊆ S) (hg : scope G ⊆ T) :
    (models (S ∪ T) (F ∪ G)).card = (models S F).card * (models T G).card := by
  rw [← card_product]
  symm
  refine card_nbij' (fun p => p.1 ∪ p.2) (fun w => (w ∩ S, w ∩ T)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := mem_product.mp h
    obtain ⟨us, fu⟩ := mem_models.mp hu
    obtain ⟨vt, gv⟩ := mem_models.mp hv
    refine mem_models.mpr ⟨union_subset_union us vt, ?_⟩
    have hu' : Sat (assignOf (u ∪ v)) F := by
      apply sat_agree _ fu
      intro x hx
      have hn : x ∉ v := fun hy => disjoint_left.mp d (hf hx) (vt hy)
      simp [hn]
    have hv' : Sat (assignOf (u ∪ v)) G := by
      apply sat_agree _ gv
      intro x hx
      have hn : x ∉ u := fun hy => disjoint_left.mp d (us hy) (hg hx)
      simp [hn]
    intro Q hQ
    exact (mem_union.mp hQ).elim (hu' Q) (hv' Q)
  · intro w hw
    have sat := (mem_models.mp hw).2
    refine mem_product.mpr ⟨mem_models.mpr ⟨inter_subset_right, ?_⟩,
      mem_models.mpr ⟨inter_subset_right, ?_⟩⟩
    · have f : Sat (assignOf w) F := fun Q hq => sat Q (mem_union_left _ hq)
      exact sat_agree (fun x hx => by simp [hf hx]) f
    · have g : Sat (assignOf w) G := fun Q hq => sat Q (mem_union_right _ hq)
      exact sat_agree (fun x hx => by simp [hg hx]) g
  · rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have us := (mem_models.mp hu).1
    have vt := (mem_models.mp hv).1
    refine Prod.ext (restrict_left d us vt) ?_
    change (u ∪ v) ∩ T = v
    rw [union_comm, restrict_left d.symm vt us]
  · exact fun w hw => merge_restrict (mem_models.mp hw).1

theorem massOn_product {S T : Finset ℕ} {F G : Form} (d : Disjoint S T)
    (hf : scope F ⊆ S) (hg : scope G ⊆ T) :
    massOn (S ∪ T) (F ∪ G) = massOn S F * massOn T G := by
  unfold massOn
  rw [models_product d hf hg, Nat.cast_mul, card_union_of_disjoint d, pow_add,
    div_mul_div_comm]

/-- Counting on the active variables gives exactly the ambient density. -/
theorem mass_active {n : ℕ} {F : Form} (hn : scope F ⊆ range n) :
    mass n F = massOn (scope F) F := by
  have h := massOn_product (F := F) (G := ∅) (T := range n \ scope F)
    disjoint_sdiff (Subset.refl (scope F)) (by simp [scope])
  rw [union_sdiff_of_subset hn, union_empty, massOn_empty, mul_one] at h
  exact h

private def bad (Q : Clause) : Finset ℕ :=
  (Q.filter fun l => l.2 = false).image Prod.fst

private theorem bad_mem (Q : Clause) : bad Q ⊆ vars Q := by
  intro x hx
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem _ (mem_filter.mp hl).1

private theorem bad_misses {Q : Clause} (hc : Clean Q) :
    ¬Hits (assignOf (bad Q)) Q := by
  rintro ⟨⟨i, b⟩, hi, hv⟩
  cases b with
  | false =>
    have hm : i ∈ bad Q := mem_image.mpr ⟨(i, false), mem_filter.mpr ⟨hi, rfl⟩, rfl⟩
    simp [assignOf, hm] at hv
  | true =>
    have hn : i ∉ bad Q := by
      intro h
      obtain ⟨l, hl, he⟩ := mem_image.mp h
      obtain ⟨hl, hfalse⟩ := mem_filter.mp hl
      have hlt : l = (i, true) := hc hl hi he
      simp [hlt] at hfalse
    simp [assignOf, hn] at hv

private theorem misses_bad {Q : Clause} {u : Finset ℕ} (hu : u ⊆ vars Q)
    (hm : ¬Hits (assignOf u) Q) : u = bad Q := by
  ext i
  constructor
  · intro hi
    obtain ⟨⟨x,b⟩, hx, he⟩ := mem_image.mp (hu hi)
    change x = i at he
    subst x
    cases b with
    | false => exact mem_image.mpr ⟨(i, false), mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
    | true => exact (hm ⟨(i, true), hx, by simp [assignOf, hi]⟩).elim
  · intro hi
    obtain ⟨⟨x,b⟩, hx, he⟩ := mem_image.mp hi
    change x = i at he
    subst x
    obtain ⟨hx, hb⟩ := mem_filter.mp hx
    change b = false at hb
    subst b
    by_contra h
    exact hm ⟨(i, false), hx, by simp [assignOf, h]⟩


/-- A clean clause forbids precisely one local assignment, also at width zero. -/
theorem massOn_clause {Q : Clause} (hc : Clean Q) :
    massOn (vars Q) {Q} = 1 - 1 / (2 : ℚ)^Q.card := by
  have hg : models (vars Q) {Q} = (vars Q).powerset.erase (bad Q) := by
    ext u
    simp only [mem_models, Sat, mem_singleton, forall_eq, mem_erase, mem_powerset]
    constructor
    · rintro ⟨hu, hh⟩
      exact ⟨fun he => bad_misses hc (he ▸ hh), hu⟩
    · rintro ⟨hne, hu⟩
      exact ⟨hu, Classical.byContradiction fun hh => hne (misses_bad hu hh)⟩
  have he := card_erase_add_one (mem_powerset.mpr (bad_mem Q))
  have hcard : (vars Q).card = Q.card := card_image_of_injOn hc
  rw [card_powerset, hcard] at he
  have hi : (((vars Q).powerset.erase (bad Q)).card : ℚ) + 1 = (2 : ℚ)^Q.card := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ℚ)) he
  rw [massOn, hg, hcard, eq_sub_iff_add_eq.mpr hi, sub_div,
    div_self (pow_ne_zero _ (by decide : (2 : ℚ) ≠ 0))]

theorem mass_clause {n k : ℕ} {F : Form} {Q : Clause} (hq : Q ∈ F)
    (hc : Clean Q) (hw : Q.card ≤ k) (hn : vars Q ⊆ range n) :
    mass n F ≤ 1 - 1 / (2 : ℚ)^k := by
  have hs : scope {Q} = vars Q := by simp [scope]
  apply (mass_antitone n (singleton_subset_iff.mpr hq)).trans
  rw [mass_active (by rwa [hs]), hs, massOn_clause hc]
  exact sub_le_sub_left (one_div_le_one_div_of_le (pow_pos (by decide) _)
    (pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) hw)) _

theorem massOn_packing {k : ℕ} {P : Form}
    (hc : ∀ Q ∈ P, Clean Q) (hw : ∀ Q ∈ P, Q.card ≤ k)
    (hd : (P : Set Clause).Pairwise (fun A B => Disjoint (vars A) (vars B))) :
    massOn (scope P) P ≤ (1 - 1 / (2 : ℚ)^k)^P.card := by
  induction P using Finset.induction_on with
  | empty => simp [massOn_empty]
  | @insert Q P hq ih =>
    have old : P ⊆ insert Q P := subset_insert _ _
    have ih' := ih (fun A ha => hc A (old ha)) (fun A ha => hw A (old ha))
      (fun _ ha _ hb hn => hd (old ha) (old hb) hn)
    have d : Disjoint (vars Q) (scope P) := by
      rw [disjoint_left]
      intro i hi hj
      obtain ⟨A, ha, hj⟩ := mem_biUnion.mp hj
      exact disjoint_left.mp (hd (mem_insert_self _ _) (old ha)
        (fun he => hq (he.symm ▸ ha))) hi hj
    have hs : scope {Q} = vars Q := by simp [scope]
    have hu : scope (insert Q P) = vars Q ∪ scope P := by simp [scope]
    have hq' : massOn (vars Q) {Q} ≤ 1 - 1 / (2 : ℚ)^k := by
      rw [massOn_clause (hc Q (mem_insert_self _ _))]
      exact sub_le_sub_left (one_div_le_one_div_of_le (pow_pos (by decide) _)
        (pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2) (hw Q (mem_insert_self _ _)))) _
    have m := massOn_product (F := {Q}) (G := P) d (by rw [hs]) (Subset.refl _)
    have he : ({Q} : Form) ∪ P = insert Q P := by ext; simp
    rw [he] at m
    rw [hu, m, card_insert_of_notMem hq, pow_succ']
    exact mul_le_mul hq' ih' (massOn_nonneg _ _) ((massOn_nonneg _ _).trans hq')

theorem mass_prune {n k : ℕ} {F P : Form} (hp : P ⊆ F)
    (hc : ∀ Q ∈ P, Clean Q) (hw : ∀ Q ∈ P, Q.card ≤ k)
    (hd : (P : Set Clause).Pairwise (fun A B => Disjoint (vars A) (vars B)))
    (hn : scope P ⊆ range n) :
    mass n F ≤ (1 - 1 / (2 : ℚ)^k)^P.card := by
  apply (mass_antitone n hp).trans
  rw [mass_active hn]
  exact massOn_packing hc hw hd

end
end MSP
end

/-! ## 8. From additive error to squared error -/

section
/-! # From one-sided additive accuracy to pointwise matching sampling -/
namespace MSP

/-- The two bounds on the error are used once each. -/
theorem variance_of_additive {p a : ℚ} {B k : ℕ}
    (hb : 1 ≤ B) (ha : 0 ≤ a) (hlo : a ≤ p)
    (hadd : p - a ≤ 1 / (↑(2^k * B : ℕ) : ℚ))
    (hgap : p ≤ 1 - 1 / (2 : ℚ)^k) :
    (p - a)^2 ≤ p * (1 - p) / (B : ℚ) := by
  have he : p - a ≤ (1-p) / (B : ℚ) := by
    apply hadd.trans
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div]
    exact (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < B)).mpr (by linarith)
  rw [sq, mul_div_assoc]
  exact mul_le_mul (sub_le_self p ha) he (sub_nonneg.mpr hlo) (ha.trans hlo)

/-- A nonempty normalized CNF has a uniform gap from density one. -/
theorem variance_bound {n k B : ℕ} {F : Form} {a : ℚ}
    (hb : 1 ≤ B) (ha : 0 ≤ a) (hlo : a ≤ mass n F)
    (hadd : mass n F - a ≤ 1 / (↑(2^k * B : ℕ) : ℚ))
    (hc : ∀ Q ∈ F, Clean Q) (hw : ∀ Q ∈ F, Q.card ≤ k)
    (hn : scope F ⊆ Finset.range n) (hne : F.Nonempty) :
    (mass n F - a)^2 ≤ mass n F * (1 - mass n F) / (B : ℚ) := by
  obtain ⟨Q, hq⟩ := hne
  apply variance_of_additive hb ha hlo hadd
  apply mass_clause hq (hc Q hq) (hw Q hq)
  exact fun _ hx => hn (Finset.mem_biUnion.mpr ⟨Q, hq, hx⟩)

end MSP
end

/-! ## 9. Counting marked clauses and charging deletions -/

section
/-! Only fresh clauses are marked.
The index j counts width j+1. -/
namespace MSP
open Finset
def layer (F : Form) (j : ℕ) : Form := F.filter fun Q => Q.card = j + 1
def marks (L F G : Form) : Form := (L ∩ G) ∪ (G \ F)
abbrev Cap := ℕ → ℕ → ℕ
def Bounded (w : Cap) (L : Form) : Prop :=
  ∀ (j : ℕ) (S : Clause), S.Nonempty → S.card < j → deg L j S ≤ w j S.card
def Fits (w : Cap) (F N : Form) : Prop :=
  ∀ (j : ℕ) (S : Clause), S.Nonempty → S.card < j → 0 < deg N j S →
    deg F j S + deg N j S ≤ w j S.card

theorem deg_mono {F H : Form} (sub : F ⊆ H) (j : ℕ) (S : Clause) :
    deg F j S ≤ deg H j S :=
  card_le_card (filter_subset_filter _ sub)

theorem marks_bounded {w : Cap} {F G L : Form} (hl : L ⊆ F)
    (hb : Bounded w L) (hf : Fits w F (G \ F)) : Bounded w (marks L F G) := by
  intro j S hs hsj
  have hun : deg (marks L F G) j S ≤ deg L j S + deg (G \ F) j S := by
    unfold marks deg
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      (card_le_card (filter_subset_filter _ inter_subset_left)) _)
  by_cases h : 0 < deg (G \ F) j S
  · exact hun.trans ((Nat.add_le_add_right (deg_mono hl _ _) _).trans (hf _ _ hs hsj h))
  · have := hb j S hs hsj
    omega

def Covered (F : Form) (m : ℕ) : Prop :=
  ∃ U : Finset ℕ, U.card ≤ m ∧ ∀ Q ∈ F, ∃ x ∈ U, x ∈ vars Q

theorem literal_bound {w : Cap} {L : Form} (hb : Bounded w L)
    (hw : ∀ j, 1 ≤ w (j+1) 1) (j : ℕ) (l : Lit) :
    deg L (j+1) {l} ≤ w (j+1) 1 := by
  cases j with
  | zero =>
    apply le_trans _ (hw 0)
    apply card_le_one.mpr
    intro P hP Q hQ
    obtain ⟨_,hp,sp⟩ := mem_filter.mp hP
    obtain ⟨_,hq,sq⟩ := mem_filter.mp hQ
    exact (eq_of_subset_of_card_le sp (by simp [hp])).symm.trans
      (eq_of_subset_of_card_le sq (by simp [hq]))
  | succ j =>
    simpa using hb (j+1+1) {l} (singleton_nonempty _) (by simp)

theorem cover_layer {F L : Form} {m d j : ℕ} (hs : L ⊆ F)
    (hc : Covered F m) (hd : ∀ l : Lit, deg L (j+1) {l} ≤ d) :
    (layer L j).card ≤ m * (2*d) := by
  obtain ⟨U,hu,hit⟩ := hc
  let T := fun x : ℕ => fun b : Bool =>
    L.filter (fun Q => Q.card = j+1 ∧ ({(x,b)} : Clause) ⊆ Q)
  have hsub : layer L j ⊆ U.biUnion (fun x => T x false ∪ T x true) := by
    intro Q hq
    obtain ⟨hL,hj⟩ := mem_filter.mp hq
    obtain ⟨x,hx,hl⟩ := hit Q (hs hL)
    obtain ⟨⟨v,b⟩,hv,rfl⟩ := mem_image.mp hl
    apply mem_biUnion.mpr
    refine ⟨v,hx,mem_union.mpr ?_⟩
    cases b
    · exact Or.inl (mem_filter.mpr ⟨hL,hj,singleton_subset_iff.mpr hv⟩)
    · exact Or.inr (mem_filter.mpr ⟨hL,hj,singleton_subset_iff.mpr hv⟩)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _x ∈ U, (2*d) := by
      apply sum_le_sum
      intro x _
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (hd (x,false)) (hd (x,true)))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*d) hu

def Removal (F G : Form) : Prop :=
  ∀ Q ∈ F \ G, ∃ P ∈ G \ F, P ⊂ Q

theorem lost_bound {F G L : Form} {w : Cap} (hs : L ⊆ F)
    (hb : Bounded w L) (hr : Removal F G) (hne : ∀ P ∈ G, P.Nonempty)
    (j : ℕ) :
    (layer L j \ layer G j).card ≤
    ∑ i ∈ range j, w (j+1) (i+1) * (layer (G \ F) i).card := by
  let N := G \ F
  let D := fun P : Clause => L.filter fun Q => Q.card = j+1 ∧ P ⊆ Q
  have sub : layer L j \ layer G j ⊆
      (range j).biUnion (fun i => (layer N i).biUnion D) := by
    intro Q hq
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hq
    obtain ⟨hl,hj⟩ := mem_filter.mp ha
    obtain ⟨P,hP,hPQ⟩ := hr Q (mem_sdiff.mpr ⟨hs hl, fun h => hb' (mem_filter.mpr ⟨h,hj⟩)⟩)
    have hlt := card_lt_card hPQ
    have hpos := card_pos.mpr (hne P (mem_sdiff.mp hP).1)
    exact mem_biUnion.mpr ⟨P.card-1, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hP,by omega⟩,mem_filter.mpr ⟨hl,hj,hPQ.1⟩⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro i hi
  refine card_biUnion_le.trans ?_
  rw [Nat.mul_comm]
  apply le_trans (b := ∑ _P ∈ layer N i, w (j+1) (i+1)) _ (by simp [N])
  apply sum_le_sum
  intro P hp
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  rw [← he]
  exact hb _ _ (hne _ (mem_sdiff.mp hp').1)
    (by have := mem_range.mp hi; omega)

def Ledger (w : Cap) (L : Form) (T : ℕ → ℕ) : Prop :=
  ∀ j, T j ≤ (layer L j).card + ∑ i ∈ range j, w (j+1) (i+1) * T i

theorem ledger_step {w : Cap} {F G L : Form} {T : ℕ → ℕ}
    (hs : L ⊆ F) (hb : Bounded w L) (hr : Removal F G)
    (hne : ∀ P ∈ G, P.Nonempty) (hl : Ledger w L T) :
    Ledger w (marks L F G) (fun i => T i + (layer (G \ F) i).card) := by
  intro j
  have hsum : (layer (marks L F G) j).card =
      (layer L j ∩ layer G j).card + (layer (G \ F) j).card := by
    have he : layer (marks L F G) j = (layer L j ∩ layer G j) ∪ layer (G \ F) j := by
      ext Q
      simp only [layer, marks,mem_filter,mem_inter,mem_union,mem_sdiff]
      tauto
    rw [he,card_union_of_disjoint]
    exact disjoint_left.mpr fun _ ha hb' =>
      (mem_sdiff.mp (mem_filter.mp hb').1).2 (hs (mem_filter.mp (mem_inter.mp ha).1).1)
  simp only [hsum, Nat.mul_add, sum_add_distrib]
  have a := hl j
  have b := lost_bound hs hb hr hne j
  have d := card_sdiff_add_card_inter (layer L j) (layer G j)
  omega

theorem ledger_bound {w : Cap} {F L : Form} {T B : ℕ → ℕ} {k K : ℕ}
    (hw : ∀ j, 1 ≤ w (j+1) 1)
    (hb : Bounded w L) (hs : L ⊆ F) (hc : Covered F (k*K))
    (hl : Ledger w L T)
    (budget : ∀ j, k * (2 * w (j+1) 1) + (∑ i ∈ range j, w (j+1) (i+1) * B i) ≤ B j) :
    ∀ j, T j ≤ B j * K := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hv := cover_layer hs hc (literal_bound hb hw j)
    calc
      _ ≤ _ := hl j
      _ ≤ (k*K)*(2*w (j+1) 1) + ∑ i ∈ range j, w (j+1) (i+1)*(B i*K) := by
        exact Nat.add_le_add hv (sum_le_sum fun i hi => Nat.mul_le_mul_left _ (ih i (mem_range.mp hi)))
      _ = (k*(2*w (j+1) 1) + ∑ i ∈ range j, w (j+1) (i+1)*B i)*K := by
        rw [add_mul,sum_mul]
        simp only [mul_assoc]
        ring
      _ ≤ _ := Nat.mul_le_mul_right K (budget j)
end MSP
end

/-! ## 10. Admissible splits -/

section
/-! Specification of admissible split choices. -/
namespace MSP
open Finset
structure Policy (k D R : ℕ) where
  w : Cap
  B : ℕ → ℕ
  one : ∀ j, 1 ≤ w (j+1) 1
  pos : ∀ j, 0 < B j
  budget : ∀ j, k * (2 * w (j+1) 1) + (∑ i ∈ range j, w (j+1) (i+1) * B i) ≤ B j
  choose : ∀ (F : Form), Reduced F → (∀ Q ∈ F, Clean Q) → (∀ Q ∈ F, Q.card ≤ k) →
    Bounded w F ∨ ∃ (A : Form) (C : Clause) (c : ℕ), SplitOK F A C c ∧ 2 ≤ A.card ∧
      (∀ b, Fits w F (child F A C b \ F)) ∧ D * B (c-C.card-1) ≤ R * A.card

variable {F A : Form} {C : Clause} {c : ℕ}

theorem SplitOK.fresh_degree (s : SplitOK F A C c)
    (b : Bool) (j : ℕ) (S : Clause) (hj : 1 < j) :
    deg (child F A C b \ F) j S ≤ if b then 1 else deg (petals A C) j S := by
  cases b
  · refine card_le_card ?_
    intro P hp
    obtain ⟨h,hq⟩ := mem_filter.mp hp
    have hu : P ∈ petals A C ∪ negUnits C := s.fresh_sub false h
    have hc := (mem_union.mp hu).resolve_right fun hn => by
      have := negUnit_width hn
      exact (Nat.ne_of_gt hj) (hq.1.symm.trans this)
    exact mem_filter.mpr ⟨hc,hq⟩
  · have hu : child F A C true \ F ⊆ {C} := s.fresh_sub true
    exact (card_le_card ((filter_subset _ _).trans hu)).trans_eq (card_singleton _)

theorem SplitOK.fresh_lt (s : SplitOK F A C c)
    (b : Bool) {j : ℕ} {S : Clause} (h : 0 < deg (child F A C b \ F) j S) :
    j < c := by
  obtain ⟨P,hp⟩ := card_pos.mp h
  obtain ⟨hp,he,_⟩ := mem_filter.mp hp
  exact he ▸ (s.fresh_width b hp).2

end MSP
end

/-! ## 11. The selector specification -/

section
/-! Specification of an executable split selection function. -/
namespace MSP
abbrev Pick := Option (Form × Clause × ℕ)
def ValidPick {k D R : ℕ} (p : Policy k D R) (F : Form) : Pick → Prop
  | none => Bounded p.w F
  | some (A,C,c) => SplitOK F A C c ∧ 2 ≤ A.card ∧
      (∀ b, Fits p.w F (child F A C b \ F)) ∧ D * p.B (c-C.card-1) ≤ R * A.card

def ValidSelector {k D R : ℕ} (p : Policy k D R) (pick : Form → Pick) : Prop :=
  ∀ F, Reduced F → (∀ Q ∈ F, Clean Q) → (∀ Q ∈ F, Q.card ≤ k) → ValidPick p F (pick F)

end MSP
end

/-! ## 12. The thresholds and insertion budgets -/

section
/-!
### Numerical bounds for the disjoint-petal argument

The prefix total T(j) = C₁ + ... + Cⱼ determines the next sunflower threshold
and the next insertion coefficient without any mutually recursive definitions.
The manuscript uses one bound per variable. The tree estimate sums over signed
literals instead, so we use the upper bounds 2 Cⱼ for the insertion counts.
-/
namespace MSP
open Finset

/-- The degree bound for marks on a variable, as a function of the width and threshold. -/
private def dBound (c h : ℕ) := if c = 1 then 2 else strongCut c h + 1

/-- Sum of the first j manuscript coefficients. -/
def strongTotal (k D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let t := strongTotal k D j
    t + dBound (j+1) (D * (1+t)) * (k+t)

/-- The petal threshold h_c, indexed by the actual width c. -/
def strongH (k D c : ℕ) : ℕ := D * (1 + strongTotal k D (c-1))

/-- The occurrence bound D_c works for every nonempty set of i literals. -/
def strongW (k D c _i : ℕ) : ℕ := dBound c (strongH k D c)

/-- Width j+1 has insertion budget 2 C_{j+1} per unit of packing cutoff. -/
def strongB (k D j : ℕ) : ℕ :=
  2 * (strongW k D (j+1) 1 * (k + strongTotal k D j))

theorem strongW_one (k D i : ℕ) : strongW k D 1 i = 2 := by
  simp [strongW,dBound]

theorem strongW_eq (k D c i : ℕ) (hc : 2 ≤ c) :
    strongW k D c i = strongCut c (strongH k D c) + 1 := by
  simp [strongW,dBound,show c ≠ 1 by omega]

theorem strongW_ge (k D j : ℕ) : 1 ≤ strongW k D (j+1) 1 := by
  unfold strongW dBound
  split <;> omega

theorem strongH_ge (k D : ℕ) (hd : 2 ≤ D) (c : ℕ) : 2 ≤ strongH k D c := by
  exact hd.trans (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _))

theorem strongB_pos (k D : ℕ) (hk : 1 ≤ k) (j : ℕ) : 0 < strongB k D j :=
  Nat.mul_pos (by decide) (Nat.mul_pos (strongW_ge k D j) (Nat.add_pos_left hk _))

theorem strongTotal_succ (k D j : ℕ) :
    strongTotal k D (j+1) =
      strongTotal k D j + strongW k D (j+1) 1 * (k + strongTotal k D j) := by
  simp [strongTotal,strongW,strongH]

theorem strongB_sum (k D j : ℕ) :
    (∑ i ∈ range j, strongB k D i) = 2 * strongTotal k D j := by
  induction j with
  | zero => simp [strongTotal]
  | succ j ih =>
    rw [sum_range_succ, ih, strongTotal_succ, Nat.mul_add]
    rfl

/-- The right side of the insertion recurrence is within the budget. -/
theorem strong_budget (k D j : ℕ) :
    k * (2 * strongW k D (j+1) 1) +
      (∑ i ∈ range j, strongW k D (j+1) (i+1) * strongB k D i) ≤ strongB k D j := by
  change k * (2 * strongW k D (j+1) 1) +
    (∑ i ∈ range j, strongW k D (j+1) 1 * strongB k D i) ≤
      2 * (strongW k D (j+1) 1 * (k + strongTotal k D j))
  rw [← Finset.mul_sum, strongB_sum]
  exact le_of_eq (by ring)

/-- All possible smaller widths taken together can pay for the negative branches. -/
theorem strong_pay_sum (k D c : ℕ) :
    D * (∑ i ∈ range (c-1), strongB k D i) ≤ 2 * strongH k D c := by
  rw [strongB_sum, strongH, mul_left_comm D]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem strong_pay (k D c i : ℕ) (h : i+1 < c) :
    D * strongB k D i ≤ 2 * strongH k D c := by
  have hi : i ∈ range (c-1) := mem_range.mpr (by omega)
  exact le_trans (Nat.mul_le_mul_left _ (single_le_sum
    (f := strongB k D) (fun _ _ => Nat.zero_le _) hi)) (strong_pay_sum k D c)

/- Polynomial closure is only needed on D ≥ 2. This absorbs any fixed coefficient. -/
private def PowerBound (f : ℕ → ℕ) : Prop := ∃ r : ℕ, ∀ D ≥ 2, f D ≤ D ^ r

private theorem poly_const (a : ℕ) : PowerBound (fun _ => a) :=
  ⟨a,fun _ hd => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd a)⟩

private theorem poly_id : PowerBound (fun D => D) := ⟨1,by simp⟩

private theorem poly_add {f g : ℕ → ℕ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun D => f D + g D) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun D hd => ?_⟩
  have hpos : 0 < D := by omega
  have h1 := (ha D hd).trans (Nat.pow_le_pow_right hpos (show a ≤ a+b by omega))
  have h2 := (hb D hd).trans (Nat.pow_le_pow_right hpos (show b ≤ a+b by omega))
  rw [Nat.pow_succ]
  exact (Nat.add_le_add h1 h2).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hd)

private theorem poly_mul {f g : ℕ → ℕ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun D => f D * g D) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun D hd => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha D hd) (hb D hd)

private theorem poly_pow {f : ℕ → ℕ} (hf : PowerBound f) (b : ℕ) :
    PowerBound (fun D => (f D)^b) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*b,fun D hd => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ha D hd) _

private theorem poly_deg (c : ℕ) {f : ℕ → ℕ} (hf : PowerBound f) :
    PowerBound (fun D => dBound c (f D)) := by
  by_cases hc : c = 1
  · simpa only [dBound,hc,if_true] using poly_const 2
  simp only [dBound,hc,if_false,strongCut]
  exact poly_add (poly_mul (poly_const _) (poly_pow hf _)) (poly_const 1)

private theorem poly_total (k j : ℕ) : PowerBound (fun D => strongTotal k D j) := by
  induction j with
  | zero => exact poly_const 0
  | succ j ih =>
    simp only [strongTotal]
    exact poly_add ih (poly_mul (poly_deg _ (poly_mul poly_id (poly_add (poly_const 1) ih)))
      (poly_add (poly_const k) ih))

/-- For every fixed width, the coefficient multiplying K in the path length
is bounded by a fixed power of D, uniformly for D ≥ 2. -/
theorem strong_polynomial (k : ℕ) :
    ∃ r : ℕ, ∀ D ≥ 2, (∑ i ∈ range k, strongB k D i) ≤ D ^ r := by
  simp only [strongB_sum]
  exact poly_mul (poly_const 2) (poly_total k k)

end MSP
end

/-! ## 13. Admissibility of the sunflower rule -/

section
/-! The variable-disjoint sunflower rule as a policy for the common recursion. -/
namespace MSP
open Finset

/-- A positive-degree variable witnesses the degree of any nonempty subclause. -/
theorem deg_le_vdeg_of_mem {F : Form} {C : Clause} {l : Lit} (j : ℕ) (hl : l ∈ C) :
    deg F j C ≤ vdeg F j l.1 := by
  apply card_le_card
  intro Q hQ
  obtain ⟨hq,he,hs⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨hq,he,mem_image_of_mem Prod.fst (hs hl)⟩

private def heavyWidth (k D : ℕ) (F : Form) (c : ℕ) : Prop :=
  2 ≤ c ∧ ∃ x, strongCut c (strongH k D c) < vdeg F c x

/-- Choosing the least eligible width bounds every old lower-width degree. -/
private theorem below_cut {k D j : ℕ} {F : Form} {S : Clause}
    (low : ¬heavyWidth k D F j) (hs : S.Nonempty) (hj : S.card < j) :
    deg F j S ≤ strongCut j (strongH k D j) := by
  have hpos := card_pos.mpr hs
  obtain ⟨l,hl⟩ := hs
  refine (deg_le_vdeg_of_mem j hl).trans ?_
  exact Nat.le_of_not_gt fun h => low ⟨by omega,l.1,h⟩

/-- The disjoint petals give the signed-literal incidence bound.
The factor two in the payment bound comes from summing over both signs. -/
def strongPolicy (k D : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ D) : Policy k D 2 where
  w := strongW k D
  B := strongB k D
  one := strongW_ge k D
  pos := strongB_pos k D hk
  budget := strong_budget k D
  choose := by
    classical
    intro F red clean _
    by_cases heavy : ∃ c, heavyWidth k D F c
    · right
      let c := Nat.find heavy
      obtain ⟨hc,x,hx⟩ : heavyWidth k D F c := Nat.find_spec heavy
      obtain ⟨C,A,_,hne,hsmall,sub,hcard,shape,pack⟩ :=
        strong_exists hc (strongH_ge k D hd c) hx
      have hsize : 2 ≤ A.card := hcard.symm ▸ strongH_ge k D hd c
      have s : SplitOK F A C c :=
        ⟨red,clean,sub,card_pos.mp (by omega),hne,hsmall,shape⟩
      refine ⟨A,C,c,s,hsize,?_,?_⟩
      · intro b j S hs hj hnew
        have hlt : j < c := s.fresh_lt b hnew
        have hpos := card_pos.mpr hs
        have hj2 : 2 ≤ j := by omega
        have old := below_cut (Nat.find_min heavy hlt) hs hj
        have fresh : deg (child F A C b \ F) j S ≤ 1 := by
          refine (s.fresh_degree b j S hj2).trans ?_
          cases b
          · exact petal_deg_le_one pack j hs
          · exact le_rfl
        rw [strongW_eq k D j _ hj2]
        exact Nat.add_le_add old fresh
      · rw [hcard]
        have hpos := card_pos.mpr hne
        exact strong_pay k D c _ (by omega)
    · left
      intro j S hs hj
      have hpos := card_pos.mpr hs
      rw [strongW_eq k D j _ (by omega)]
      exact (below_cut (fun h => heavy ⟨j,h⟩) hs hj).trans (Nat.le_succ _)

end MSP
end

/-! ## 14. Algorithm 3.2. Deterministic sunflower extraction -/

section
/-!
### Executable disjoint-petal selection

Choose the least eligible width and then the least high-degree variable.
Start with its more frequent sign. At each residual width run the greedy
packing on the remaining petals. If it is short, use its variable cover to
choose a frequent additional sign and descend. Width zero is proved
unreachable whenever we enter the search at a high-degree variable.

The finite-set sorts, filtering operations, and repeated degree scans specify
deterministic tie breaking. They are reference implementations of the choices,
with no claim on the word-operation cost of these reference procedures.
-/
namespace MSP
open Finset
namespace StrongSearch

private def lCode (l : Lit) := l.1*2 + if l.2 then 1 else 0
private theorem lCode_inj : Function.Injective lCode := by
  rintro ⟨x,b⟩ ⟨y,d⟩ h
  cases b <;> cases d <;> simp [lCode] at * <;> omega
def freq (A : Form) (l : Lit) := (A.filter fun Q => l ∈ Q).card
def most (A : Form) (V : Clause) : Lit :=
  let n := V.sup (freq A)
  let R := V.filter (fun l => freq A l = n)
  if hr : R.Nonempty then
    letI : LinearOrder Lit := LinearOrder.lift' lCode lCode_inj
    R.min' hr
  else (0,false)
theorem most_spec (A : Form) (V : Clause) (h : V.Nonempty) :
    most A V ∈ V ∧ ∀ l ∈ V, freq A l ≤ freq A (most A V) := by
  obtain ⟨l,hl,heq⟩ := exists_mem_eq_sup V h (freq A)
  let R := V.filter (fun x => freq A x = V.sup (freq A))
  have hr : R.Nonempty := ⟨l,mem_filter.mpr ⟨hl,heq.symm⟩⟩
  have hh : most A V ∈ R := by
    letI : LinearOrder Lit := LinearOrder.lift' lCode lCode_inj
    unfold most; dsimp only; rw [dif_pos hr]
    exact R.min'_mem hr
  obtain ⟨hv,hv'⟩ := mem_filter.mp hh
  exact ⟨hv,fun _ h' => (le_sup h').trans hv'.ge⟩

def signed (U : Finset ℕ) : Clause :=
  (U.image fun x => (x,false)) ∪ (U.image fun x => (x,true))

theorem signed_mem (l : Lit) (U : Finset ℕ) : l ∈ signed U ↔ l.1 ∈ U := by
  rcases l with ⟨x, _ | _⟩ <;> simp [signed]

/-- Quantitative pigeonhole bound for the particular signed literal chosen by most. -/
theorem most_frequent (C : Clause) (A : Form) (U : Finset ℕ) (t : ℕ)
    (hit : ∀ Q ∈ A, ∃ x ∈ U, x ∈ vars (Q \ C))
    (many : 2 * U.card * t < A.card) :
    let l := most A (signed U \ C)
    l.1 ∈ U ∧ l ∉ C ∧ t < freq A l := by
  let V := signed U \ C
  have size : V.card ≤ 2 * U.card := by
    rw [two_mul]
    refine (card_le_card (show V ⊆ signed U from sdiff_subset)).trans ?_
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let f (l : Lit) := A.filter fun Q => l ∈ Q
  have cov : A ⊆ V.biUnion f := by
    intro Q hQ
    obtain ⟨x,hx,hs⟩ := hit Q hQ
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hl
    exact mem_biUnion.mpr ⟨l, mem_sdiff.mpr ⟨(signed_mem l U).mpr hx, hout⟩,
      mem_filter.mpr ⟨hQ,hin⟩⟩
  have ne : V.Nonempty := by
    obtain ⟨Q,hQ⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨l,hl,_⟩ := mem_biUnion.mp (cov hQ)
    exact ⟨l,hl⟩
  obtain ⟨hv,hgreatest⟩ := most_spec A V ne
  obtain ⟨hin,hout⟩ := mem_sdiff.mp hv
  refine ⟨(signed_mem _ _).mp hin,hout,?_⟩
  by_contra! small
  have hbound : ∀ l ∈ V, (f l).card ≤ t := fun l hl => (hgreatest l hl).trans small
  exact (Nat.not_le_of_lt many) ((card_le_card cov).trans
    ((card_biUnion_le_card_mul V f t hbound).trans (Nat.mul_le_mul_right _ size)))

def cost (h r : ℕ) := 2 ^ r * r.factorial * h ^ r

theorem cost_step (h r : ℕ) : cost h (r+1) = 2 * ((r+1) * h) * cost h r := by
  unfold cost
  rw [pow_succ, pow_succ, Nat.factorial_succ]
  ac_rfl

/-- Scan and extend the core. The scan returns the selected family and its variable set. -/
def grow (h : ℕ) : ℕ → Clause → Form → Form × Clause
  | 0, C, _ => (∅,C)
  | r+1, C, A =>
    let p := greedyScan C (orderedClauses A)
    if h ≤ p.1.card then (firstClauses p.1 h,C)
    else
      let l := most A (signed p.2 \ C)
      grow h r (insert l C) (A.filter fun Q => l ∈ Q)

/-- Contract describing the exact size and the actual petals of a successful search. -/
def Found (F : Form) (j h : ℕ) (C : Clause) (out : Form × Clause) : Prop :=
  C ⊆ out.2 ∧ out.2.card < j ∧ out.1 ⊆ F ∧ out.1.card = h ∧
  (∀ Q ∈ out.1, Q.card = j ∧ out.2 ⊆ Q) ∧ PetalPacking out.2 out.1

theorem grow_spec {j h : ℕ} (r : ℕ) (C : Clause) (A : Form)
    (width : C.card + r = j)
    (family : ∀ Q ∈ A, Q.card = j ∧ C ⊆ Q)
    (many : cost h r < A.card) :
    Found A j h C (grow h r C A) := by
  induction r generalizing C A with
  | zero =>
    have sub : A ⊆ {C} := by
      intro Q hQ
      obtain ⟨he,hs⟩ := family Q hQ
      exact mem_singleton.mpr (eq_of_subset_of_card_le hs (by omega)).symm
    have small := card_le_card sub
    simp [cost] at many
    rw [card_singleton] at small
    omega
  | succ r ih =>
    have size : ∀ Q ∈ A, (Q \ C).card = r+1 := by
      intro Q hQ
      obtain ⟨he,hs⟩ := family Q hQ
      rw [card_sdiff hs]; omega
    rw [grow]
    change Found A j h C (if h ≤ (greedy A C).card then (firstClauses (greedy A C) h,C)
      else let l := most A (signed (greedyVars A C) \ C)
           grow h r (insert l C) (A.filter fun Q => l ∈ Q))
    by_cases big : h ≤ (greedy A C).card
    · rw [if_pos big]
      have hs := firstClauses_sub (greedy A C) h
      have sub := hs.trans (greedy_sub A C)
      exact ⟨Subset.rfl,by simpa using (show C.card < j by omega),sub,firstClauses_card _ _ big,
        fun Q hQ => family Q (sub hQ),fun Q hQ R hR => greedy_pack A C Q (hs hQ) R (hs hR)⟩
    rw [if_neg big]
    obtain ⟨bound,hit⟩ := greedyVars_spec A C (r+1) (fun Q hQ => (size Q hQ).le)
        (fun Q hQ => card_pos.mp (by rw [size Q hQ]; omega))
    have hU := bound.trans (Nat.mul_le_mul_left _ (show (greedy A C).card ≤ h by omega))
    rw [cost_step] at many
    obtain ⟨_,hout,hlarge⟩ := most_frequent C A _ (cost h r) hit
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)) many)
    let l := most A (signed (greedyVars A C) \ C)
    have hwidth : (insert l C).card + r = j := by
      rw [card_insert_of_notMem (show l ∉ C from hout)]
      omega
    have hfam : ∀ Q ∈ A.filter (fun Q => l ∈ Q), Q.card = j ∧ insert l C ⊆ Q := by
      intro Q hQ
      obtain ⟨ha,hl⟩ := mem_filter.mp hQ
      obtain ⟨he,hs⟩ := family Q ha
      exact ⟨he,insert_subset hl hs⟩
    obtain ⟨hD,hj,hB,hc,hfam',hpack⟩ := ih (insert l C) _ hwidth hfam hlarge
    exact ⟨(subset_insert l C).trans hD,hj,hB.trans (filter_subset _ _),hc,hfam',hpack⟩

/-- Restrict to the most popular sign of x, and then extend the core as needed. -/
def extract (F : Form) (j h x : ℕ) : Form × Clause :=
  let W := F.filter (fun Q => Q.card = j ∧ x ∈ vars Q)
  let l := most W (signed {x} \ ∅)
  grow h (j-1) {l} (W.filter fun Q => l ∈ Q)

theorem extract_spec {F : Form} {j h x : ℕ} (hj : 2 ≤ j)
    (high : strongCut j h < vdeg F j x) :
    let out := extract F j h x
    x ∈ vars out.2 ∧ out.2.Nonempty ∧ out.2.card < j ∧ out.1 ⊆ F ∧
      out.1.card = h ∧ (∀ Q ∈ out.1, Q.card = j ∧ out.2 ⊆ Q) ∧
      PetalPacking out.2 out.1 := by
  let W := F.filter (fun Q => Q.card = j ∧ x ∈ vars Q)
  have hit : ∀ Q ∈ W, ∃ y ∈ ({x} : Finset ℕ), y ∈ vars (Q \ ∅) := by
    intro Q hQ
    exact ⟨x,mem_singleton_self _,by simpa using (mem_filter.mp hQ).2.2⟩
  have hs : 2 * ({x} : Finset ℕ).card * cost h (j-1) = strongCut j h := by
    rw [card_singleton, mul_one]
    unfold strongCut cost
    conv => rhs; lhs; lhs; rw [show j = (j-1)+1 by omega, pow_succ]
    ac_rfl
  obtain ⟨hx,_,hlarge⟩ := most_frequent ∅ W {x} (cost h (j-1)) hit (by rw [hs]; exact high)
  let l := most W (signed {x} \ ∅)
  have hfam : ∀ Q ∈ W.filter (fun Q => l ∈ Q), Q.card = j ∧ ({l} : Clause) ⊆ Q := by
    intro Q hQ
    obtain ⟨ha,hl⟩ := mem_filter.mp hQ
    exact ⟨(mem_filter.mp ha).2.1, singleton_subset_iff.mpr hl⟩
  obtain ⟨hD,hd,hB,hc,hfam',hpack⟩ := grow_spec (j-1) {l} _
    (by rw [card_singleton]; omega) hfam hlarge
  have hl := singleton_subset_iff.mp hD
  exact ⟨mem_image.mpr ⟨l,hl,mem_singleton.mp hx⟩,⟨l,hl⟩,hd,
    hB.trans ((filter_subset _ W).trans (filter_subset _ F)),hc,hfam',hpack⟩

def eligibleVars (k D : ℕ) (F : Form) (c : ℕ) : Finset ℕ :=
  (F.biUnion vars).filter (fun x => strongCut c (strongH k D c) < vdeg F c x)

def eligibleWidths (k D : ℕ) (F : Form) : Finset ℕ :=
  (range (k+1)).filter (fun c => 2 ≤ c ∧ (eligibleVars k D F c).Nonempty)

theorem below_threshold {k D j : ℕ} {F : Form} {S : Clause}
    (hw : ∀ Q ∈ F, Q.card ≤ k) (low : j ∉ eligibleWidths k D F)
    (hs : S.Nonempty) (hj : S.card < j) :
    deg F j S ≤ strongCut j (strongH k D j) := by
  have hpos := card_pos.mpr hs
  obtain ⟨l,hl⟩ := hs
  refine (deg_le_vdeg_of_mem j hl).trans ?_
  by_contra! high
  obtain ⟨Q,hQ⟩ := card_pos.mp (show 0 < vdeg F j l.1 by omega)
  obtain ⟨hF,hj',hv⟩ := mem_filter.mp hQ
  have hk := hw Q hF
  exact low (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,l.1,
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q,hF,hv⟩,high⟩⟩)

end StrongSearch

open StrongSearch in
def pickStrong (k D : ℕ) (F : Form) : Pick :=
  let W := eligibleWidths k D F
  if hw : W.Nonempty then
    let c := W.min' hw
    let X := eligibleVars k D F c
    let x := X.min' (mem_filter.mp (W.min'_mem hw)).2.2
    let out := extract F c (strongH k D c) x
    some (out.1,out.2,c)
  else none

open StrongSearch in
theorem pickStrong_spec (k D : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ D) (F : Form)
    (hr : Reduced F) (hc : ∀ Q ∈ F, Clean Q) (hw : ∀ Q ∈ F, Q.card ≤ k) :
    ValidPick (strongPolicy k D hk hd) F (pickStrong k D F) := by
  let W := eligibleWidths k D F
  unfold pickStrong
  dsimp only
  by_cases h : W.Nonempty
  · rw [dif_pos h]
    let c := W.min' h
    obtain ⟨_,hcl,hx⟩ := mem_filter.mp (show c ∈ eligibleWidths k D F from W.min'_mem h)
    let X := eligibleVars k D F c
    let x := X.min' hx
    let A := (extract F c (strongH k D c) x).1
    let C := (extract F c (strongH k D c) x).2
    have high : strongCut c (strongH k D c) < vdeg F c x :=
      (mem_filter.mp (X.min'_mem hx)).2
    obtain ⟨_,hne,hsmall,sub,hcard,shape,pack⟩ := extract_spec hcl high
    have hsize : 2 ≤ A.card := (strongH_ge k D hd c).trans hcard.ge
    have s : SplitOK F A C c :=
      ⟨hr,hc,sub,card_pos.mp (by omega),hne,hsmall,shape⟩
    change SplitOK F A C c ∧ 2 ≤ A.card ∧
      (∀ b, Fits (strongW k D) F (child F A C b \ F)) ∧
      D * strongB k D (c-C.card-1) ≤ 2 * A.card
    refine ⟨s,hsize,?_,?_⟩
    · intro b j S hs hj hnew
      have hlt : j < c := s.fresh_lt b hnew
      have low : j ∉ W := fun hj' => Nat.not_le_of_lt hlt (W.min'_le j hj')
      have hpos := card_pos.mpr hs
      have hj2 : 2 ≤ j := by omega
      have old := below_threshold hw low hs hj
      have fresh : deg (child F A C b \ F) j S ≤ 1 := by
        refine (s.fresh_degree b j S hj2).trans ?_
        cases b
        · exact petal_deg_le_one pack j hs
        · exact le_rfl
      rw [strongW_eq k D j _ hj2]
      exact Nat.add_le_add old fresh
    · have hpos := card_pos.mpr s.core
      have hlt := s.small
      exact le_trans (strong_pay k D c _ (by omega)) (Nat.mul_le_mul_left _ hcard.ge)
  · rw [dif_neg h]
    change Bounded (strongW k D) F
    intro j S hs hj
    have hpos := card_pos.mpr hs
    have low : j ∉ W := fun hmem => h ⟨j,hmem⟩
    rw [strongW_eq k D j _ (by omega)]
    exact (below_threshold hw low hs hj).trans (Nat.le_succ _)

theorem strong_validSelector (k D : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ D) :
    ValidSelector (strongPolicy k D hk hd) (pickStrong k D) :=
  pickStrong_spec k D hk hd

end MSP
end

/-! ## 15. Length and false choices along a branching path -/

section
/-!
### Bounding paths in the actual CNF recursion

A trace records its endpoint, length and number of negative choices. Each endpoint
with a cover of size at most kK admits the same two bounds, irrespective of the
covers at any earlier formulas. The final edge into an uncovered leaf is excluded.
-/
namespace MSP
open Finset

inductive Trace {k D R : ℕ} (p : Policy k D R) : Form → ℕ → ℕ → Prop where
  | start (F : Form) : Trace p F 0 0
  | step {F A C c t r} (prev : Trace p F t r) (s : SplitOK F A C c)
      (hw : ∀ Q ∈ F, Q.card ≤ k) (he : ∀ Q ∈ F, Q.Nonempty)
      (fits : ∀ b, Fits p.w F (child F A C b \ F))
      (pay : D * p.B (c-C.card-1) ≤ R * A.card) (b : Bool) :
      Trace p (child F A C b) (t+1) (if b then r else r+1)

variable {k D R : ℕ} {p : Policy k D R} {F A : Form} {C : Clause} {c t r K : ℕ}

/-- Every step creates a new clause in a positive width at most k. -/
theorem SplitOK.fresh_sum (s : SplitOK F A C c)
    (hw : ∀ Q ∈ F, Q.card ≤ k) (b : Bool) :
    1 ≤ ∑ i ∈ range k, (layer (child F A C b \ F) i).card := by
  obtain ⟨P,hP⟩ := s.sel
  have hck : c ≤ k := (s.shape P hP).1 ▸ hw _ (s.sub hP)
  have fresh : (child F A C b \ F).Nonempty := by
    cases b
    · exact ⟨P \ C, s.petals_fresh (mem_image_of_mem _ hP)⟩
    · exact ⟨C, s.core_fresh⟩
  obtain ⟨Q,hQ⟩ := fresh
  obtain ⟨hq,hlt⟩ := s.fresh_width b hQ
  have hx : Q.card-1 ∈ range k := mem_range.mpr (by omega)
  refine le_trans ?_ (single_le_sum (f := fun i => (layer (child F A C b \ F) i).card)
    (fun _ _ => Nat.zero_le _) hx)
  exact card_pos.mpr ⟨Q,mem_filter.mpr ⟨hQ,by omega⟩⟩

/-- The negative branch creates at least one fresh clause for each selected clause,
all in the layer indexed by the petal width minus one. -/
theorem SplitOK.petals_count (s : SplitOK F A C c) :
    A.card ≤ (layer (child F A C false \ F) (c-C.card-1)).card := by
  rw [← s.petals_card]
  apply card_le_card
  intro Q hQ
  have hs := s.small
  exact mem_filter.mpr ⟨s.petals_fresh hQ, by rw [s.petal_width hQ]; omega⟩

/-- L is the current set of marks. T counts all insertions, including deleted ones.
N counts negative choices by the width of the inserted petals. -/
theorem Trace.account (h : Trace p F t r) :
    ∃ (L : Form) (T N : ℕ → ℕ), L ⊆ F ∧ Bounded p.w L ∧ Ledger p.w L T ∧
      t ≤ ∑ i ∈ range k, T i ∧ r ≤ ∑ i ∈ range k, N i ∧
      ∀ i, D * p.B i * N i ≤ R * T i := by
  induction h with
  | start F =>
    refine ⟨∅,fun _ => 0,fun _ => 0, empty_subset _, ?_, ?_, ?_, ?_, ?_⟩
    · intro j S _ _
      simp [deg]
    · exact fun _ => Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · simp
  | @step F A C c t r _ s hw he fits pay b ih =>
    obtain ⟨L,T,N,hs,hb,hl,ht,hr,hn⟩ := ih
    let G := child F A C b
    let j := c - C.card - 1
    let inc := fun i : ℕ => if b then 0 else if i = j then 1 else 0
    have hj : j ∈ range k := by
      obtain ⟨Q,hQ⟩ := s.sel
      have hck : c ≤ k := (s.shape Q hQ).1 ▸ hw _ (s.sub hQ)
      have hsmall := s.small
      unfold j
      exact mem_range.mpr (by omega)
    have rem : Removal F G := fun _ hQ => s.removed b hQ
    refine ⟨marks L F G, fun i => T i + (layer (G \ F) i).card, fun i => N i + inc i,
      union_subset inter_subset_right sdiff_subset, marks_bounded hs hb (fits b),
      ledger_step hs hb rem (s.child_nonempty b he) hl, ?_, ?_, ?_⟩
    · rw [sum_add_distrib]
      exact Nat.add_le_add ht (s.fresh_sum hw b)
    · rw [sum_add_distrib]
      cases b
      · simpa [inc,hj] using Nat.add_le_add_right hr 1
      · simpa [inc] using hr
    · intro i
      rw [Nat.mul_add, Nat.mul_add]
      refine Nat.add_le_add (hn i) ?_
      unfold G inc
      cases b
      · by_cases eq : i = j
        · subst i
          simp only [Bool.false_eq_true, if_false, if_true, mul_one]
          exact pay.trans (Nat.mul_le_mul_left R s.petals_count)
        · simp [eq]
      · simp

/-- For path counting, only the endpoint F
needs a small cover. -/
theorem Trace.bounds (h : Trace p F t r) (hc : Covered F (k*K)) (hd : 2 ≤ D) :
    t ≤ (∑ i ∈ range k, p.B i)*K ∧ r ≤ (k*R)*K/D := by
  obtain ⟨L,T,N,hs,hb,hl,ht,hr,hn⟩ := h.account
  have bound : ∀ j, T j ≤ p.B j * K := ledger_bound p.one hb hs hc hl p.budget
  constructor
  · rw [sum_mul]
    exact ht.trans (sum_le_sum fun j _ => bound j)
  · have hN (i : ℕ) : N i * D ≤ R * K := by
      apply Nat.le_of_mul_le_mul_left _ (p.pos i)
      calc
        p.B i * (N i * D) = D * p.B i * N i := by ac_rfl
        _ ≤ R * T i := hn i
        _ ≤ R * (p.B i * K) := Nat.mul_le_mul_left R (bound i)
        _ = p.B i * (R * K) := by ac_rfl
    apply (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr
    calc
      r * D ≤ (∑ i ∈ range k, N i) * D := Nat.mul_le_mul_right D hr
      _ = ∑ i ∈ range k, N i * D := sum_mul _ _ _
      _ ≤ ∑ _i ∈ range k, R * K := sum_le_sum fun i _ => hN i
      _ = (k*R)*K := by simp [mul_assoc]

end MSP
end

/-! ## 16. Theorem 4.1. The manuscript’s per-variable bounds -/

section
/-!
The manuscript's sharper, unsigned incidence calculation, independently of
the signed accounting used in the tree estimate. The integer T i counts all insertions of width i+1, while
N c counts false branches whose selected clauses have actual width c.
-/
namespace MSP
open Finset

inductive StrongHistory (k D : ℕ) : Form → Form → (ℕ → ℕ) → (ℕ → ℕ) → Prop where
  | start (F : Form) : StrongHistory k D F ∅ (fun _ => 0) (fun _ => 0)
  | step {F L A C c T N} (past : StrongHistory k D F L T N)
      (s : SplitOK F A C c) (pack : PetalPacking C A)
      (low : ∀ j x, 2 ≤ j → j < c → vdeg F j x ≤ strongCut j (strongH k D j))
      (many : strongH k D c ≤ A.card) (he : ∀ Q ∈ F, Q.Nonempty) (b : Bool) :
      StrongHistory k D (child F A C b) (marks L F (child F A C b))
        (fun i => T i + (layer (child F A C b \ F) i).card)
        (fun j => N j + (if b then 0 else if j = c then 1 else 0))

variable {k D K c : ℕ} {F L A : Form} {C : Clause} {T N : ℕ → ℕ}

def VarCap (k D : ℕ) (L : Form) : Prop :=
  ∀ j x, 1 ≤ j → vdeg L j x ≤ strongW k D j 1

theorem VarCap.signed (v : VarCap k D L) : Bounded (strongW k D) L := by
  intro j S hs hj
  obtain ⟨l,hl⟩ := hs
  exact (deg_le_vdeg_of_mem j hl).trans (v j l.1 (by omega))

theorem variable_units (G : Form) (x : ℕ) : vdeg G 1 x ≤ 2 := by
  let U := (univ : Finset Bool).image (fun b => ({(x,b)} : Clause))
  have bound : U.card ≤ 2 := card_image_le.trans (by decide)
  apply le_trans _ bound
  apply card_le_card
  intro P hp
  obtain ⟨_,size,has⟩ := mem_filter.mp hp
  obtain ⟨⟨z,b⟩,hl,rfl⟩ := mem_image.mp has
  exact mem_image.mpr ⟨b,mem_univ _,eq_of_subset_of_card_le
    (singleton_subset_iff.mpr hl) (by rw [size,card_singleton])⟩

theorem VarCap.step (v : VarCap k D L) (sub : L ⊆ F)
    (s : SplitOK F A C c) (pack : PetalPacking C A)
    (low : ∀ j x, 2 ≤ j → j < c → vdeg F j x ≤ strongCut j (strongH k D j))
    (b : Bool) : VarCap k D (marks L F (child F A C b)) := by
  intro j x hj
  by_cases hone : j = 1
  · rw [hone,strongW_one]
    exact variable_units _ _
  let G := child F A C b
  have hu : vdeg (marks L F G) j x ≤ vdeg L j x + vdeg (G \ F) j x := by
    unfold marks vdeg
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      (card_le_card (filter_subset_filter _ inter_subset_left)) _)
  apply hu.trans
  by_cases hp : 0 < vdeg (G \ F) j x
  · obtain ⟨P,hP⟩ := card_pos.mp hp
    obtain ⟨hP,hj',_⟩ := mem_filter.mp hP
    have hlt : j < c := hj' ▸ (s.fresh_width b hP).2
    have hle : vdeg L j x ≤ vdeg F j x := card_le_card (filter_subset_filter _ sub)
    rw [strongW_eq k D j 1 (by omega)]
    refine Nat.add_le_add (hle.trans (low j x (by omega) hlt)) ?_
    unfold G
    cases b
    · apply le_trans _ (petal_vdeg_le_one pack j x)
      apply card_le_card
      intro Q hQ
      obtain ⟨hQ,hjQ,hx⟩ := mem_filter.mp hQ
      have h : Q ∈ petals A C ∪ negUnits C := s.fresh_sub false hQ
      exact mem_filter.mpr ⟨(mem_union.mp h).resolve_right fun hn =>
        hone (hjQ.symm.trans (negUnit_width hn)),hjQ,hx⟩
    · have h : child F A C true \ F ⊆ {C} := s.fresh_sub true
      exact (card_le_card ((filter_subset _ _).trans h)).trans_eq (card_singleton _)
  · have := v j x hj
    omega

def manuscriptC (k D i : ℕ) := strongW k D (i+1) 1 * (k + strongTotal k D i)

theorem manuscript_sum (k D j : ℕ) :
    ∑ i ∈ range j, manuscriptC k D i = strongTotal k D j := by
  induction j with
  | zero => simp [strongTotal]
  | succ j ih =>
    rw [sum_range_succ, ih, strongTotal_succ]
    rfl

theorem VarCap.live (v : VarCap k D L) (sub : L ⊆ F) (cov : Covered F (k*K))
    (i : ℕ) : (layer L i).card ≤ k*K*strongW k D (i+1) 1 := by
  obtain ⟨U,hu,hit⟩ := cov
  let H := fun x => L.filter (fun P => P.card = i+1 ∧ x ∈ vars P)
  have h : layer L i ⊆ U.biUnion H := by
    intro P hp
    obtain ⟨hP,size⟩ := mem_filter.mp hp
    obtain ⟨x,hx,hh⟩ := hit P (sub hP)
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hP,size,hh⟩⟩
  apply (card_le_card h).trans
  exact (card_biUnion_le_card_mul _ H _ (fun x _ => v (i+1) x (by omega))).trans
    (Nat.mul_le_mul_right _ hu)

theorem StrongHistory.invariant (h : StrongHistory k D F L T N) :
    L ⊆ F ∧ VarCap k D L ∧ Ledger (strongW k D) L T ∧
    ∀ j, N j * strongH k D j ≤ ∑ i ∈ range (j-1), T i := by
  induction h with
  | start =>
    refine ⟨empty_subset _, ?_,fun _ => Nat.zero_le _,?_⟩
    · intro j x _
      simp [vdeg]
    · simp
  | @step F L A C c T N _ s pack low many he b ih =>
    obtain ⟨sub,v,ledger,pay⟩ := ih
    refine ⟨union_subset inter_subset_right sdiff_subset,v.step sub s pack low b,
      ledger_step sub v.signed (fun _ hQ => s.removed b hQ)
        (s.child_nonempty b he) ledger,?_⟩
    intro j
    rw [sum_add_distrib,add_mul]
    apply Nat.add_le_add (pay j)
    cases b
    · by_cases eq : j = c
      · subst j
        simp only [Bool.false_eq_true,if_false,if_true,one_mul]
        have small := s.small
        have ne := card_pos.mpr s.core
        exact (many.trans s.petals_count).trans (single_le_sum
          (f := fun i => (layer (child F A C false \ F) i).card)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
      · simp [eq]
    · simp

/-- The exact manuscript recurrence, including C₁ = 2k. -/
theorem StrongHistory.insertions (h : StrongHistory k D F L T N)
    (cov : Covered F (k*K)) (j : ℕ) : T j ≤ manuscriptC k D j * K := by
  obtain ⟨sub,v,ledger,_⟩ := h.invariant
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have b : (∑ i ∈ range j, T i) ≤ strongTotal k D j * K := by
      rw [← manuscript_sum, sum_mul]
      exact sum_le_sum fun i hi => ih i (mem_range.mp hi)
    refine (ledger j).trans ?_
    change (layer L j).card + ∑ i ∈ range j, strongW k D (j+1) 1 * T i ≤ _
    rw [← Finset.mul_sum]
    exact (Nat.add_le_add (v.live sub cov j) (Nat.mul_le_mul_left _ b)).trans_eq
      (by unfold manuscriptC; ring)

/-- At most K / D false branches of each width. -/
theorem StrongHistory.false_choices (h : StrongHistory k D F L T N)
    (cov : Covered F (k*K)) (j : ℕ) : N j * D ≤ K := by
  have b : (∑ i ∈ range (j-1), T i) ≤ strongTotal k D (j-1) * K := by
    rw [← manuscript_sum, sum_mul]
    exact sum_le_sum fun i _ => h.insertions cov i
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 1 + strongTotal k D (j-1) by omega)
  rw [mul_assoc,← strongH]
  exact ((h.invariant.2.2.2 j).trans b).trans (by rw [mul_comm K]; gcongr; omega)

end MSP
end

/-! ## 17. The history of the executable selector -/

section
/-!
### The exact insertion bounds for the executable selector

Every choice made by the deterministic selector extends the history above.
In particular the per-variable calculation applies to the actual recursion.
-/
namespace MSP
open Finset StrongSearch

theorem StrongHistory.selected_step {k D c : ℕ} {F L A : Form} {C : Clause}
    {T N : ℕ → ℕ} (past : StrongHistory k D F L T N) (hd : 2 ≤ D)
    (hr : Reduced F) (hc : ∀ Q ∈ F, Clean Q) (he : ∀ Q ∈ F, Q.Nonempty)
    (pick : pickStrong k D F = some (A,C,c)) (b : Bool) :
    StrongHistory k D (child F A C b) (marks L F (child F A C b))
      (fun i => T i + (layer (child F A C b \ F) i).card)
      (fun j => N j + (if b then 0 else if j = c then 1 else 0)) := by
  let W := eligibleWidths k D F
  unfold pickStrong at pick
  dsimp only at pick
  by_cases hp : W.Nonempty
  · rw [dif_pos hp] at pick
    let w := W.min' hp
    obtain ⟨hw,hw2,hx⟩ := mem_filter.mp (show w ∈ eligibleWidths k D F from W.min'_mem hp)
    let X := eligibleVars k D F w
    let x := X.min' hx
    have high : strongCut w (strongH k D w) < vdeg F w x :=
      (mem_filter.mp (X.min'_mem hx)).2
    obtain ⟨_,hne,hsmall,sub,hcard,shape,pack⟩ := extract_spec hw2 high
    have hsize : 2 ≤ (extract F w (strongH k D w) x).1.card :=
      (strongH_ge k D hd w).trans hcard.ge
    have low (j v : ℕ) (hj : 2 ≤ j) (h : j < w) :
        vdeg F j v ≤ strongCut j (strongH k D j) := by
      by_contra! high'
      obtain ⟨Q,hQ⟩ := card_pos.mp (show 0 < vdeg F j v by omega)
      obtain ⟨hF,_,hv⟩ := mem_filter.mp hQ
      have jw : j ∈ W := mem_filter.mpr ⟨mem_range.mpr (h.trans (mem_range.mp hw)),hj,v,
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q,hF,hv⟩,high'⟩⟩
      exact (not_le_of_gt h) (W.min'_le j jw)
    obtain ⟨rfl,rest⟩ := Prod.mk.inj (Option.some.inj pick)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
    exact past.step ⟨hr,hc,sub,card_pos.mp (by omega),hne,hsmall,shape⟩ pack low hcard.ge he b
  · rw [dif_neg hp] at pick
    contradiction

end MSP
end

/-! ## 18. The number of leaves -/

section
/-!
### Uniform leaf bound, using only natural-number arithmetic

At a split the current depth and number of negative decisions are at most L and R.
The final edge into a discarded formula is unrestricted. The weights below are
counting devices for a deterministic recursion. No random input is used.
-/

namespace MSP

inductive Paths (L R : ℕ) : ℕ → ℕ → ℕ → Prop where
  | leaf {t r} : Paths L R t r 1
  | split {t r a b} (ht : t ≤ L) (hr : r ≤ R)
      (left : Paths L R (t+1) r a) (right : Paths L R (t+1) (r+1) b) :
      Paths L R t r (a+b)

/-- Biased path counting with denominator cleared, valid even when the
last edge crosses one or both thresholds. -/
theorem Paths.weight {L R t r l : ℕ} (p : Paths L R t r l) (m : ℕ) (hm : 1 ≤ m) :
    l * m^(L+1-t) ≤ (m+1)^(L+1-t) * m^(R+1-r) := by
  induction p with
  | @leaf t r =>
    rw [one_mul]
    calc
      _ ≤ (m+1)^(L+1-t) := Nat.pow_le_pow_left (Nat.le_succ m) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos hm)
  | @split t r a b ht hr _ _ ihL ihR =>
    have et : L+1-t = (L+1-(t+1))+1 := by omega
    have er : R+1-r = (R+1-(r+1))+1 := by omega
    rw [et, pow_succ, pow_succ]
    have ib : b * m^(L+1-(t+1)) * m ≤ (m+1)^(L+1-(t+1)) * m^(R+1-r) := by
      rw [er, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ihR
    calc
      _ = a * m^(L+1-(t+1)) * m + b * m^(L+1-(t+1)) * m := by ring
      _ ≤ ((m+1)^(L+1-(t+1)) * m^(R+1-r)) * m +
         (m+1)^(L+1-(t+1)) * m^(R+1-r) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ihL) ib
      _ = _ := by ring

theorem Paths.root_weight {L R l : ℕ} (p : Paths L R 0 0 l) {m : ℕ} (hm : 1 ≤ m) :
    l * m^L ≤ (m+1) * (m+1)^L * m^R := by
  have h := p.weight m hm
  simp only [Nat.sub_zero, pow_succ] at h
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = l * (m^L * m) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Elementary bound for the weight of short paths: (1+1/m)^t ≤ 2 if 2t ≤ m. -/
private theorem short_power {m t : ℕ} (hm : 1 ≤ m) (ht : 2*t ≤ m) :
    (m+1)^t ≤ 2 * m^t := by
  have aux : ∀ i : ℕ, i ≤ t → (m+1)^i * (m-i) ≤ m^i * m := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have h : (m+1) * (m-(i+1)) ≤ (m-i)*m := by
        have he : m-i = m-(i+1)+1 := by omega
        rw [he, Nat.add_mul, Nat.add_mul]
        simp only [Nat.one_mul, Nat.mul_comm m (m-(i+1))]
        omega
      rw [pow_succ, pow_succ]
      calc
        _ = (m+1)^i * ((m+1)*(m-(i+1))) := by ring
        _ ≤ (m+1)^i * ((m-i)*m) := Nat.mul_le_mul_left _ h
        _ = (m+1)^i * (m-i)*m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ih'
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ ≤ (m+1)^t * (2*(m-t)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((m+1)^t * (m-t)) := by ring
    _ ≤ 2 * (m^t * m) := Nat.mul_le_mul_left _ (aux t le_rfl)
    _ = _ := by ring

private theorem square_le_pow_two (e : ℕ) (h : 4 ≤ e) : e * e ≤ 2^e := by
  induction e, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left n hn]

/-- Trade a polynomial cost for an exponential saving with an explicit threshold. -/
private theorem choose_weights (C d s : ℕ) :
    ∃ D m : ℕ, 2 ≤ D ∧ 1 ≤ m ∧ 2 * (D^d * (s*D)) ≤ m ∧ 2 * m^(C*s) ≤ 2^D := by
  let e := 4 + ((d+1)+(2*s+2)) * (C*s)
  let D := 2^e
  let m := D^(d+1) * (2*s+2)
  have he : 4 ≤ e := Nat.le_add_right ..
  have hd : 2 ≤ D := by
    change 2^1 ≤ 2^e
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 1 ≤ D^(d+1) := Nat.pow_pos (by omega : 0 < D)
  refine ⟨D, m, hd, Nat.mul_pos hp (by omega : 0 < 2*s+2), ?_, ?_⟩
  · unfold m
    rw [pow_succ]
    nlinarith [Nat.zero_le (D^d * D)]
  have hm : m ≤ 2^(e*(d+1)+(2*s+2)) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
  have hex : 1+(e*(d+1)+(2*s+2))*(C*s) ≤ D := by
    apply le_trans _ (square_le_pow_two e he)
    have hsum : e*(d+1)+(2*s+2) ≤ e*((d+1)+(2*s+2)) := by
      rw [mul_add e (d+1)]
      exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (by omega : 0 < e))
    have hprod := Nat.mul_le_mul_right (C*s) hsum
    have hi : 1 + ((d+1)+(2*s+2))*(C*s) ≤ e := by unfold e; omega
    have h2 := Nat.mul_le_mul_left e hi
    rw [mul_add, mul_one, ← mul_assoc e] at h2
    omega
  calc
    _ ≤ 2 * (2^(e*(d+1)+(2*s+2)))^(C*s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = 2^(1+(e*(d+1)+(2*s+2))*(C*s)) := by rw [pow_add 2 1, pow_one, pow_mul 2 _ (C*s)]
    _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hex


/-- For each requested exponent denominator s, D and A are chosen once, for
all packing cutoffs K and all recursion trees satisfying the two path bounds. -/
theorem path_rate (C d s : ℕ) :
    ∃ D A : ℕ, 2 ≤ D ∧ 1 ≤ A ∧
      ∀ Z K l : ℕ, Z ≤ D^d → Paths (Z*K) (C*K / D) 0 0 l → l^s ≤ A * 2^K := by
  obtain ⟨D, m, hd, hm, hshort, hlong⟩ := choose_weights C d s
  refine ⟨D, (m+1)^s, hd, Nat.pow_pos (by omega : 0 < m+1), ?_⟩
  intro Z K l hZ paths
  have hlow : (m+1)^(Z*K*(s*D)) ≤ 2^K * m^(Z*K*(s*D)) := by
    have ht : 2 * (Z*(s*D)) ≤ m :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hZ)).trans hshort
    rw [show Z*K*(s*D) = Z*(s*D)*K by ring, pow_mul, pow_mul m, ← mul_pow]
    exact Nat.pow_le_pow_left (short_power hm ht) K
  have hhigh : m^(C*K/D*(s*D)) ≤ (m^(C*s))^K := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right hm
    calc
      _ = (C*K/D*D)*s := by ring
      _ ≤ (C*K)*s := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  have h := Nat.pow_le_pow_left (paths.root_weight hm) (s*D)
  rw [mul_pow, ← pow_mul m, mul_pow, mul_pow, ← pow_mul (m+1) (Z*K),
      ← pow_mul m (C*K/D)] at h
  apply (Nat.pow_le_pow_iff_left (show D ≠ 0 by omega)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm : 0 < m^(Z*K*(s*D)))
  rw [← pow_mul l]
  calc
    _ ≤ _ := h
    _ ≤ (m+1)^(s*D) * (2^K * m^(Z*K*(s*D))) * (m^(C*s))^K :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hlow) hhigh
    _ = ((m+1)^(s*D) * (2 * m^(C*s))^K) * m^(Z*K*(s*D)) := by
      rw [mul_pow]; ring
    _ ≤ ((m+1)^(s*D) * (2^D)^K) * m^(Z*K*(s*D)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlong _))
    _ = ((m+1)^s * 2^K)^D * m^(Z*K*(s*D)) := by
      rw [mul_pow _ _ D, ← pow_mul (m+1) s, ← pow_mul 2, ← pow_mul 2, Nat.mul_comm D K]

end MSP
end

/-! ## 19. Choosing the packing cutoff -/

section
/-!
### From a leaf bound to simultaneous cost and accuracy

All quantities are natural numbers or exact rationals. One block of 2^k disjoint
clauses suppresses the discarded probability by at least a factor of two.
Set x = floor(log₂ B) + A, where A is the multiplicative constant in the leaf
estimate. Then K = 2·2^k·x buys 2x bits of decay, x for the number of leaves
and x for the requested error. Using a sufficiently high power of the leaf
count gives the same x-bit bound on its t-th power.
-/

namespace MSP

/-- A rational bound for the worst possible probability of one discarded piece. -/
theorem block_decay (k : ℕ) : 2 * (1 - 1 / (2:ℚ)^k)^(2^k : ℕ) ≤ 1 := by
  let u : ℚ := 1 / 2^k
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := (div_le_one (by positivity : (0:ℚ) < 2^k)).mpr
    (one_le_pow₀ (by decide : (1:ℚ) ≤ 2))
  have aux : ∀ i : ℕ, (1 + i * u) * (1-u)^i ≤ 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hs : (1 + ((i+1:ℕ):ℚ) * u) * (1-u) ≤ 1 + (i:ℚ)*u := by
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith [show 0 ≤ ((i:ℚ)+1) * (u*u) by positivity]
      rw [pow_succ]
      exact (show (1 + ((i+1:ℕ):ℚ)*u) * ((1-u)^i * (1-u)) =
          (1 + ((i+1:ℕ):ℚ)*u) * (1-u) * (1-u)^i by ring).le.trans
        ((mul_le_mul_of_nonneg_right hs (pow_nonneg (sub_nonneg.mpr hu1) _)).trans ih)
  have h := aux (2^k)
  have he : ((2^k:ℕ):ℚ)*u = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel₀ _ (by positivity)
  rw [he, one_add_one_eq_two] at h
  exact h

private theorem precision_error {k x l B : ℕ} (hB : 0 < B) (hb : B ≤ 2^x) (hl : l ≤ 2^x) :
    (l:ℚ) * (1 - 1 / (2:ℚ)^k)^((2^k)*(x+x) : ℕ) ≤ 1 / (B:ℚ) := by
  let q := 1 - 1 / (2:ℚ)^k
  have hq : 0 ≤ q := sub_nonneg.mpr
    ((div_le_one (by positivity : (0:ℚ) < 2^k)).mpr (one_le_pow₀ (by decide : (1:ℚ) ≤ 2)))
  have hc : (l:ℚ) * B ≤ (2:ℚ)^(x+x) := by
    have h : l * B ≤ 2^(x+x) := by rw [pow_add]; exact Nat.mul_le_mul hl hb
    exact_mod_cast h
  apply (le_div_iff₀ (by positivity : (0:ℚ) < (B:ℚ))).mpr
  calc
    _ = ((l:ℚ) * B) * q^((2^k)*(x+x) : ℕ) := by unfold q; ring
    _ ≤ (2:ℚ)^(x+x) * q^((2^k)*(x+x) : ℕ) :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)
    _ = (2 * q^(2^k : ℕ))^(x+x) := by rw [mul_pow, pow_mul]
    _ ≤ 1 := pow_le_one₀ (by positivity) (block_decay k)

/-- Cutoff for the one-sided additive budget. A is a fixed integer
from the path count, independent of the input formula and of B. -/
def rawCutoff (k A B : ℕ) : ℕ :=
  let x := B.log2 + A
  2^k * (x+x)

/-- Cutoff after scaling the accuracy to the variance benchmark. -/
def cutoff (k A B : ℕ) := rawCutoff k A (2^k*B)

theorem precision (k t : ℕ) (ht : 1 ≤ t) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧
      ∀ B : ℕ, 2 ≤ B → ∃ K : ℕ, K = rawCutoff k A B ∧ 1 ≤ K ∧ K ≤ C * (B.log2 + 1) ∧
        ∀ l : ℕ, l^s ≤ A * 2^K →
          (l:ℚ) * (1 - 1 / (2:ℚ)^k)^K ≤ 1 / (B:ℚ) ∧ l^t ≤ C * B := by
  let d : ℕ := 2^k
  have hd : 0 < d := Nat.pow_pos (by decide)
  refine ⟨t*(2*d+1), Nat.mul_pos ht (by omega), ?_⟩
  intro A ha
  let C := 2^A + 2*d*A
  have hc : 2^A ≤ C := Nat.le_add_right ..
  refine ⟨C, le_trans (Nat.one_le_pow _ _ (by decide)) hc, ?_⟩
  intro B hB
  let x := B.log2 + A
  have hx : 1 ≤ x := by unfold x; omega
  refine ⟨d*(x+x), rfl, Nat.mul_pos hd (by omega), ?_, ?_⟩
  · have h : x ≤ A * (B.log2+1) := by
      unfold x
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ ha) _
    calc
      _ = 2*d*x := by ring
      _ ≤ 2*d*(A*(B.log2+1)) := Nat.mul_le_mul_left _ h
      _ ≤ C*(B.log2+1) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  intro l hl
  have ht' : l^t ≤ 2^x := by
    apply (Nat.pow_le_pow_iff_left (by omega : 2*d+1 ≠ 0)).mp
    calc
      _ = l^(t*(2*d+1)) := (Nat.pow_mul ..).symm
      _ ≤ A * 2^(d*(x+x)) := hl
      _ ≤ 2^x * 2^(d*(x+x)) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
      _ = (2^x)^(2*d+1) := by rw [← Nat.pow_add, ← Nat.pow_mul, show x+d*(x+x) = x*(2*d+1) by ring]
  constructor
  · have hl' : l ≤ l^t := by
      by_cases hz : l = 0
      · simp [hz]
      · simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) ht
    exact precision_error (by omega)
      (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ha _)))
      (hl'.trans ht')
  · refine ht'.trans ?_
    rw [show x = A + B.log2 by unfold x; omega, Nat.pow_add]
    exact Nat.mul_le_mul hc (Nat.log2_self_le (by omega))

end MSP
end

/-! ## 20. Algorithm 3.2. Executable recursion and error certificate -/

section
/-!
An executable pruning recursion. The output also records its size and the largest
exact query. The exact leaf evaluator can be replaced by any extensionally correct
one. For testing, brute force on the active variables is provided.
-/
namespace MSP
open Finset

def exactCube (F : Form) : ℚ := massOn (scope F) F
def querySize (F : Form) : ℕ := F.card + (scope F).card
def ValidPack (pack : Form → Form) : Prop :=
  ∀ F, pack F ⊆ F ∧
    ((pack F : Set Clause).Pairwise (fun Q R => Disjoint (vars Q) (vars R))) ∧
    ∀ k K, (∀ Q ∈ F, Q.card ≤ k) → (∀ Q ∈ F, Q.Nonempty) →
      (pack F).card < K → Covered F (k*K)

structure Output where
  value : ℚ
  leaves : ℕ
  calls : ℕ
  peak : ℕ
  deriving Repr

def leaf (a : ℚ) (m : ℕ) : Output := ⟨a,1,1,m⟩
def combine (x y : Output) : Output :=
  ⟨x.value + y.value, x.leaves + y.leaves, x.calls + y.calls + 1, max x.peak y.peak⟩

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

def solve (count : Form → ℚ) (pick : Form → Pick) (pack : Form → Form)
    (K : ℕ) (F : Form) : Output :=
  solveAux count pick pack K (occurrences F+1) (normalize F)

variable {k D R n K t r : ℕ} {F : Form} {p : Policy k D R}
def slots {k D R : ℕ} (p : Policy k D R) := ∑ i ∈ range k, p.B i
def queryFactor {k D R : ℕ} (p : Policy k D R) := (1+k) * slots p
def q (k : ℕ) := 1 - 1 / (2:ℚ)^k

theorem q_range (k : ℕ) : 0 ≤ q k ∧ q k ≤ 1 := by
  have h : (1:ℚ) ≤ 2^k := one_le_pow₀ (by decide)
  unfold q
  exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le (by decide : (0:ℚ)<1) h |>.trans
    (by norm_num)), sub_le_self _ (by positivity)⟩

theorem scope_mono {G : Form} (h : G ⊆ F) : scope G ⊆ scope F := by
  intro x hx
  obtain ⟨Q,hq,hh⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨Q,h hq,hh⟩

theorem child_scope {A C c} (s : SplitOK F A C c) (b : Bool) :
    scope (child F A C b) ⊆ scope F := by
  intro x hx
  obtain ⟨Q,hq,hh⟩ := mem_biUnion.mp hx
  obtain ⟨P,hp,hsub⟩ := s.child_vars b Q hq
  exact mem_biUnion.mpr ⟨P,hp,hsub hh⟩

theorem query_bound (cov : Covered F (k*K)) (hw : ∀ Q ∈ F, Q.card ≤ k)
    (he : ∀ Q ∈ F, Q.Nonempty) (hb : Bounded p.w F) :
    querySize F ≤ queryFactor p * K := by
  have hc : F.card ≤ slots p * K := by
    have sub : F ⊆ (range k).biUnion (layer F) := by
      intro Q h
      have hp := card_pos.mpr (he Q h)
      have hx := hw Q h
      exact mem_biUnion.mpr ⟨Q.card-1,mem_range.mpr (by omega),mem_filter.mpr ⟨h,by omega⟩⟩
    unfold slots
    rw [sum_mul]
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro i _
    have h := cover_layer (Subset.refl F) cov (literal_bound hb p.one i)
    have h' := Nat.mul_le_mul_right K ((Nat.le_add_right ..).trans (p.budget i))
    exact h.trans (by convert h' using 1; ring)
  have hv : (scope F).card ≤ F.card * k :=
    card_biUnion_le_card_mul F vars k fun Q hq =>
      (show (vars Q).card ≤ Q.card from card_image_le).trans (hw Q hq)
  unfold querySize queryFactor
  exact (Nat.add_le_add hc (hv.trans (Nat.mul_le_mul_right k hc))).trans_eq (by ring)

theorem mass_normalize (n : ℕ) (F : Form) : mass n (normalize F) = mass n F := by
  have h : models (range n) (normalize F) = models (range n) F := by
    ext u
    simp only [mem_models,sat_normalize]
  rw [mass,mass,massOn,massOn,h]

structure Cert {k D R : ℕ} (p : Policy k D R) (n K t r : ℕ)
    (F : Form) (out : Output) : Prop where
  paths : Paths (slots p*K) (k*R*K/D) t r out.leaves
  tree : out.calls+1 = 2*out.leaves
  peak : out.peak ≤ queryFactor p * K
  nonneg : 0 ≤ out.value
  low : out.value ≤ mass n F
  error : mass n F - out.value ≤ out.leaves * q k ^ K

theorem exact_cert {u : ℚ} {m : ℕ} (h : mass n F = u) (hb : m ≤ queryFactor p*K) :
    Cert p n K t r F (leaf u m) := by
  subst u
  refine ⟨.leaf,rfl,hb,mass_nonneg _ _,le_rfl,?_⟩
  simpa [leaf] using pow_nonneg (q_range k).1 K

theorem combine_cert {A C c} {x y : Output} (s : SplitOK F A C c)
    (ht : t ≤ slots p*K) (hr : r ≤ k*R*K/D)
    (hx : Cert p n K (t+1) r (child F A C true) x)
    (hy : Cert p n K (t+1) (r+1) (child F A C false) y) :
    Cert p n K t r F (combine x y) := by
  have he := mass_split n s.partition s.exclusive
  refine ⟨.split ht hr hx.paths hy.paths,?_,max_le hx.peak hy.peak,
    add_nonneg hx.nonneg hy.nonneg,?_,?_⟩
  · simp only [combine]
    have := hx.tree
    have := hy.tree
    omega
  · rw [he]
    exact add_le_add hx.low hy.low
  · simp only [combine,he,Nat.cast_add,add_mul]
    linarith only [hx.error,hy.error]

theorem engine {count : Form → ℚ} {pick : Form → Pick} {pack : Form → Form}
    (hd : 2 ≤ D) (cnt : ∀ G, count G = exactCube G)
    (sel : ValidSelector p pick) (pk : ValidPack pack)
    (fuel : ℕ) (fuelOK : occurrences F < fuel)
    (red : Reduced F) (hc : ∀ Q ∈ F, Clean Q)
    (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n)
    (tr : Trace p F t r) :
    Cert p n K t r F (solveAux count pick pack K fuel F) := by
  induction fuel generalizing F t r with
  | zero => omega
  | succ f ih =>
    rw [solveAux]
    by_cases hem : ∅ ∈ F
    · rw [if_pos hem]
      exact exact_cert (mass_zero _ hem) (Nat.zero_le _)
    rw [if_neg hem]
    by_cases hnil : F = ∅
    · rw [if_pos hnil]
      subst F
      exact exact_cert (mass_empty n) (Nat.zero_le _)
    rw [if_neg hnil]
    obtain ⟨sub,dis,cover⟩ := pk F
    have he : ∀ Q ∈ F, Q.Nonempty := by
      intro Q h
      exact nonempty_iff_ne_empty.mpr fun eq => hem (eq ▸ h)
    by_cases big : K ≤ (pack F).card
    · rw [if_pos big]
      have he' := mass_prune sub (fun Q h => hc Q (sub h))
        (fun Q h => hw Q (sub h)) dis ((scope_mono sub).trans hn)
      refine ⟨.leaf,rfl,Nat.zero_le _,le_rfl,mass_nonneg _ _,?_⟩
      simp only [leaf,Nat.cast_one,one_mul,sub_zero]
      exact he'.trans (pow_le_pow_of_le_one (q_range k).1 (q_range k).2 big)
    rw [if_neg big]
    have cov := cover k K hw he (lt_of_not_ge big)
    have hp := sel F red hc hw
    cases h : pick F with
    | none =>
      rw [h] at hp
      exact exact_cert ((mass_active hn).trans (cnt _).symm) (query_bound cov hw he hp)
    | some v =>
      obtain ⟨A,C,c⟩ := v
      rw [h] at hp
      obtain ⟨s,ha,hfit,hpay⟩ := hp
      obtain ⟨ht,hr⟩ := tr.bounds cov hd
      have aux (b : Bool) := ih (F := child F A C b)
        (Nat.lt_of_lt_of_le (s.child_decreases b ha) (Nat.le_of_lt_succ fuelOK))
        (s.child_reduced b) (s.child_clean b) (s.child_width b hw)
        ((child_scope s b).trans hn) (tr.step s hw he hfit hpay b)
      exact combine_cert s ht hr (aux true) (aux false)

/-- No premise that the input is reduced or has no tautologies. -/
theorem solve_cert {count : Form → ℚ} {pick : Form → Pick} {pack : Form → Form}
    (hd : 2 ≤ D) (cnt : ∀ G, count G = exactCube G)
    (sel : ValidSelector p pick) (pk : ValidPack pack)
    (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n) :
    Cert p n K 0 0 F (solve count pick pack K F) := by
  have sub := normalize_sub F
  have hh := engine (K := K) hd cnt sel pk (occurrences F+1)
    (Nat.lt_succ_of_le (occurrences_mono sub))
    (normalize_reduced F) (normalize_clean F) (fun Q h => hw Q (sub h))
    ((scope_mono sub).trans hn) (.start _)
  exact ⟨hh.paths,hh.tree,hh.peak,hh.nonneg,
    hh.low.trans_eq (mass_normalize n F),by rw [← mass_normalize n F]; exact hh.error⟩

/-- On a constant-one formula normalization gives the empty family, which is exact. -/
theorem solve_empty (count : Form → ℚ) (pick : Form → Pick)
    (pack : Form → Form) (K : ℕ) (h : normalize F = ∅) :
    (solve count pick pack K F).value = 1 := by
  simp [solve,h,solveAux,leaf]

theorem solve_variance {B : ℕ} {count : Form → ℚ} {pick : Form → Pick} {pack : Form → Form}
    (hb : 1 ≤ B) (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n)
    (cert : Cert p n K 0 0 F (solve count pick pack K F))
    (ha : mass n F - (solve count pick pack K F).value ≤ 1 / (↑(2^k * B : ℕ) : ℚ)) :
    (mass n F - (solve count pick pack K F).value)^2 ≤ mass n F * (1 - mass n F) / (B:ℚ) := by
  by_cases h : normalize F = ∅
  · rw [solve_empty _ _ _ K h,← mass_normalize n F,h,mass_empty]
    norm_num
  · rw [← mass_normalize n F]
    apply variance_bound hb cert.nonneg _ _ (normalize_clean _)
      (fun Q hQ => hw Q (normalize_sub F hQ)) ((scope_mono (normalize_sub F)).trans hn)
      (nonempty_iff_ne_empty.mpr h)
    · rw [mass_normalize]
      exact cert.low
    · rw [mass_normalize]
      exact ha

end MSP
end

/-! ## 21. Dyadic output and exact queries -/

section
/-!
### Query traces and dyadic answers

The query log retains multiplicity and follows the very same guard order as
solveAux. It records exact-count calls only. It is not needed by the estimator.
All answers are dyadic with a common denominator controlled by the largest
query, even when different leaves involve different numbers of active variables.
-/
namespace MSP

def DyadicAt (a : ℚ) (j : ℕ) : Prop := ∃ m : ℕ, a = (m : ℚ) / 2^j

theorem DyadicAt.raise {a : ℚ} {i j : ℕ} (h : DyadicAt a i) (hij : i ≤ j) :
    DyadicAt a j := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  refine ⟨m * 2^d, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add,
    mul_div_mul_right _ _ (by positivity)]

theorem DyadicAt.add {a b : ℚ} {i j : ℕ} (ha : DyadicAt a i) (hb : DyadicAt b j) :
    DyadicAt (a+b) (max i j) := by
  obtain ⟨m, hm⟩ := ha.raise (Nat.le_max_left i j)
  obtain ⟨n, hn⟩ := hb.raise (Nat.le_max_right i j)
  exact ⟨m+n, by rw [hm, hn, Nat.cast_add, add_div]⟩

theorem DyadicAt.bounded {a : ℚ} {i : ℕ} (h : DyadicAt a i) (ha : a ≤ 1) :
    ∃ m : ℕ, m ≤ 2^i ∧ a = (m : ℚ) / 2^i := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_, hm⟩
  rw [hm, div_le_one (by positivity : (0:ℚ) < 2^i)] at ha
  exact_mod_cast ha

theorem exactCube_dyadic (F : Form) : DyadicAt (exactCube F) (querySize F) := by
  have h : DyadicAt (exactCube F) (scope F).card := ⟨(models (scope F) F).card, rfl⟩
  exact h.raise (Nat.le_add_left ..)

/-- An ordered log, counting repetitions of the same query separately. -/
def queriesAux (pick : Form → Pick) (pack : Form → Form) (K : ℕ) : ℕ → Form → List Form
  | 0, _ => []
  | fuel+1, F =>
    if ∅ ∈ F then []
    else if F = ∅ then []
    else if K ≤ (pack F).card then []
    else match pick F with
    | none => [F]
    | some (A,C,_) =>
        queriesAux pick pack K fuel (child F A C true) ++
          queriesAux pick pack K fuel (child F A C false)

def queries (pick : Form → Pick) (pack : Form → Form) (K : ℕ) (F : Form) : List Form :=
  queriesAux pick pack K (occurrences F+1) (normalize F)

structure QueryBound (out : Output) (qs : List Form) : Prop where
  dyadic : DyadicAt out.value out.peak
  length : qs.length ≤ out.leaves
  upper : ∀ Q ∈ qs, querySize Q ≤ out.peak
  attained : out.peak = 0 ∨ ∃ Q ∈ qs, querySize Q = out.peak

theorem QueryBound.combine_bound {x y : Output} {qx qy : List Form}
    (hx : QueryBound x qx) (hy : QueryBound y qy) :
    QueryBound (combine x y) (qx ++ qy) := by
  refine ⟨hx.dyadic.add hy.dyadic, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hx.length hy.length
  · intro Q hQ
    rcases List.mem_append.mp hQ with l|r
    · exact (hx.upper Q l).trans (Nat.le_max_left _ _)
    · exact (hy.upper Q r).trans (Nat.le_max_right _ _)
  · change max x.peak y.peak = 0 ∨ ∃ Q ∈ qx ++ qy, querySize Q = max x.peak y.peak
    rcases le_total x.peak y.peak with h|h
    · rw [max_eq_right h]
      rcases hy.attained with h0|⟨Q, hQ, e⟩
      · exact .inl h0
      · exact .inr ⟨Q, List.mem_append.mpr (.inr hQ), e⟩
    · rw [max_eq_left h]
      rcases hx.attained with h0|⟨Q, hQ, e⟩
      · exact .inl h0
      · exact .inr ⟨Q, List.mem_append.mpr (.inl hQ), e⟩

private theorem query_zero : QueryBound (leaf 0 0) [] :=
  ⟨⟨0, by simp [leaf]⟩, Nat.zero_le _, by simp, .inl rfl⟩

private theorem query_one : QueryBound (leaf 1 0) [] :=
  ⟨⟨1, by simp [leaf]⟩, Nat.zero_le _, by simp, .inl rfl⟩

theorem solveAux_queries {count : Form → ℚ} (cnt : ∀ G, count G = exactCube G)
    (pick : Form → Pick) (pack : Form → Form) (K fuel : ℕ) (F : Form) :
    QueryBound (solveAux count pick pack K fuel F) (queriesAux pick pack K fuel F) := by
  induction fuel generalizing F with
  | zero => exact query_zero
  | succ fuel ih =>
    rw [solveAux, queriesAux]
    split
    · exact query_zero
    split
    · exact query_one
    split
    · exact query_zero
    cases hp : pick F with
    | none =>
      rw [cnt]
      exact ⟨exactCube_dyadic _, le_rfl, by simp [leaf], .inr ⟨F, by simp, rfl⟩⟩
    | some v =>
      obtain ⟨A,C,c⟩ := v
      exact (ih _).combine_bound (ih _)

theorem solve_queries {count : Form → ℚ} (cnt : ∀ G, count G = exactCube G)
    (pick : Form → Pick) (pack : Form → Form) (K : ℕ) (F : Form) :
    QueryBound (solve count pick pack K F) (queries pick pack K F) :=
  solveAux_queries cnt pick pack K _ _

theorem solve_dyadic {count : Form → ℚ} (cnt : ∀ G, count G = exactCube G)
    (pick : Form → Pick) (pack : Form → Form) (K : ℕ) (F : Form) :
    ∃ m : ℕ, (solve count pick pack K F).value =
      (m : ℚ) / 2^(solve count pick pack K F).peak :=
  (solve_queries cnt pick pack K F).dyadic

theorem solve_dyadic_bounded {count : Form → ℚ} (cnt : ∀ G, count G = exactCube G)
    (pick : Form → Pick) (pack : Form → Form) (K : ℕ) (F : Form)
    (hu : (solve count pick pack K F).value ≤ 1) :
    ∃ m : ℕ, m ≤ 2^(solve count pick pack K F).peak ∧
      (solve count pick pack K F).value = (m : ℚ) / 2^(solve count pick pack K F).peak :=
  (solve_queries cnt pick pack K F).dyadic.bounded hu

/-- A cost envelope valid up to the peak controls the sum of all logged charges,
including repeated requests. No monotonicity assumption on the envelope is needed. -/
theorem QueryBound.work {out : Output} {qs : List Form} (h : QueryBound out qs)
    (work : Form → ℕ) {m d : ℕ} (hm : out.peak ≤ m)
    (hw : ∀ Q, querySize Q ≤ m → work Q ≤ d) :
    (qs.map work).sum ≤ out.leaves*d := by
  have localBound : ∀ Q ∈ qs, work Q ≤ d :=
    fun Q hQ => hw Q ((h.upper Q hQ).trans hm)
  apply le_trans _ (Nat.mul_le_mul_right d h.length)
  clear h
  induction qs with
  | nil => simp
  | cons Q qs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ d]
    exact Nat.add_le_add (localBound Q (List.mem_cons_self ..))
      (ih fun R hr => localBound R (List.mem_cons_of_mem Q hr))

/-- Exact operational link between the log and the value. Changing a count on
a formula not requested by this execution cannot change the result. -/
theorem solveAux_account {count : Form → ℚ} (pick : Form → Pick) (pack : Form → Form)
    (K fuel : ℕ) (F : Form) :
    (solveAux count pick pack K fuel F).value =
      (solveAux (fun _ => 0) pick pack K fuel F).value +
      ((queriesAux pick pack K fuel F).map count).sum := by
  induction fuel generalizing F with
  | zero => simp [solveAux,queriesAux,leaf]
  | succ fuel ih =>
    rw [solveAux, solveAux, queriesAux]
    split
    · simp
    split
    · simp
    split
    · simp
    cases hp : pick F with
    | none => simp [leaf]
    | some v =>
      obtain ⟨A,C,c⟩ := v
      simp only [combine, List.map_append, List.sum_append]
      rw [ih (child F A C true), ih (child F A C false)]
      ring

theorem solve_account (count : Form → ℚ) (pick : Form → Pick) (pack : Form → Form)
    (K : ℕ) (F : Form) :
    (solve count pick pack K F).value =
      (solve (fun _ => 0) pick pack K F).value +
      ((queries pick pack K F).map count).sum :=
  solveAux_account pick pack K _ _

end MSP
end

/-! ## 22. Subset records for scans -/

section
/-!
### The records used for degree computation and normalization

A record (Q,C) means that C is a subset of the source clause Q. Grouping by
(width, C) yields the exact degree. Grouping by C alone detects a proper
subclause of Q if that group contains (C,C) and C differs from Q.

These results bound the number of records and identify their mathematical
contents. They do not formalize the cost of radix sorting on a word RAM.
-/

namespace MSP
open Finset

abbrev Record := Clause × Clause

def records (F : Form) : Finset Record :=
  F.biUnion fun Q => ({Q} : Form) ×ˢ Q.powerset

def degreeKey (r : Record) : ℕ × Clause := (r.1.card, r.2)

def degreeGroup (F : Form) (c : ℕ) (C : Clause) : Finset Record :=
  (records F).filter fun r => degreeKey r = (c,C)

variable {F A : Form} {k c : ℕ} {C Q : Clause}

@[simp] theorem mem_records : (Q,C) ∈ records F ↔ Q ∈ F ∧ C ⊆ Q := by
  simp [records]

theorem records_bound (h : ∀ Q ∈ F, Q.card ≤ k) :
    (records F).card ≤ 2^k * F.card := by
  rw [mul_comm]
  apply card_biUnion_le_card_mul
  intro Q hQ
  rw [card_product, card_singleton, one_mul, card_powerset]
  exact Nat.pow_le_pow_right (by decide) (h Q hQ)

/-- All nonempty clauses in a descendant have at most the original
literal-occurrence budget. -/
theorem records_occurrences_bound (h : ∀ Q ∈ F, Q.card ≤ k)
    (hne : ∀ Q ∈ F, Q.Nonempty) :
    (records F).card ≤ 2^k * occurrences F :=
  (records_bound h).trans (Nat.mul_le_mul_left _ (occurrences_card hne))

theorem SplitOK.child_records_bound (s : SplitOK F A C c) (b : Bool)
    (large : 2 ≤ A.card) (h : ∀ Q ∈ F, Q.card ≤ k) (hne : ∀ Q ∈ F, Q.Nonempty) :
    (records (child F A C b)).card ≤ 2^k * occurrences F :=
  (records_occurrences_bound (s.child_width b h) (s.child_nonempty b hne)).trans
    (Nat.mul_le_mul_left _ (s.child_decreases b large).le)

theorem degreeGroup_eq (F : Form) (c : ℕ) (C : Clause) :
    degreeGroup F c C = (F.filter fun Q => Q.card = c ∧ C ⊆ Q) ×ˢ ({C} : Form) := by
  ext ⟨Q,P⟩
  simp only [degreeGroup, mem_filter, mem_records, degreeKey, Prod.mk.injEq,
    mem_product, mem_singleton]
  constructor
  · rintro ⟨⟨hq,hs⟩,hc,rfl⟩
    exact ⟨⟨hq,hc,hs⟩,rfl⟩
  · rintro ⟨⟨hq,hc,hs⟩,rfl⟩
    exact ⟨⟨hq,hs⟩,hc,rfl⟩

/-- Each group counts clauses containing the specified signed subset. -/
theorem degreeGroup_card (F : Form) (c : ℕ) (C : Clause) :
    (degreeGroup F c C).card = deg F c C := by
  rw [degreeGroup_eq, card_product, card_singleton, mul_one]
  rfl

/-- The sources in a group are precisely the clauses selected by the split. -/
theorem degreeGroup_sources (F : Form) (c : ℕ) (C : Clause) :
    (degreeGroup F c C).image Prod.fst = F.filter fun Q => Q.card = c ∧ C ⊆ Q := by
  rw [degreeGroup_eq]
  ext Q
  simp

theorem total_degree_bound (h : ∀ Q ∈ F, Q.card ≤ k) :
    (∑ p ∈ (records F).image degreeKey, deg F p.1 p.2) ≤ 2^k * F.card := by
  have he := card_eq_sum_card_image degreeKey (records F)
  apply le_trans _ (records_bound h)
  rw [he]
  apply le_of_eq
  exact sum_congr rfl fun p _ => (degreeGroup_card F p.1 p.2).symm

def subsumedSources (F : Form) : Form :=
  ((records F).filter fun r => r.1 ≠ r.2 ∧ (r.2, r.2) ∈ records F).image Prod.fst

theorem mem_subsumedSources :
    Q ∈ subsumedSources F ↔ Q ∈ F ∧ ∃ P ∈ F, P ⊂ Q := by
  constructor
  · intro h
    obtain ⟨⟨R,P⟩, hr, he⟩ := mem_image.mp h
    change R = Q at he
    subst R
    obtain ⟨hrec,hn,hdiag⟩ := mem_filter.mp hr
    obtain ⟨hq,hs⟩ := mem_records.mp hrec
    exact ⟨hq,P,(mem_records.mp hdiag).1,Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm hn⟩⟩
  · rintro ⟨hq,P,hp,hs⟩
    exact mem_image.mpr ⟨(Q,P),mem_filter.mpr
      ⟨mem_records.mpr ⟨hq,hs.1⟩,Ne.symm (Finset.ssubset_iff_subset_ne.mp hs).2,
        mem_records.mpr ⟨hp,Subset.refl _⟩⟩,rfl⟩

theorem pruneSupersets_eq_records (F : Form) :
    pruneSupersets F = F \ subsumedSources F := by
  ext Q
  simp only [pruneSupersets, mem_filter, mem_sdiff, mem_subsumedSources]
  exact ⟨fun h => ⟨h.1,fun a => h.2 a.2⟩,fun h => ⟨h.1,fun a => h.2 ⟨h.1,a⟩⟩⟩

/-- The original disjoint-petal rule uses both signs of the same variable.
A clean clause can contribute to only one of the two groups. -/
theorem vdeg_eq_record_counts (hc : ∀ Q ∈ F, Clean Q) (c x : ℕ) :
    vdeg F c x = (degreeGroup F c {(x,false)}).card +
      (degreeGroup F c {(x,true)}).card := by
  let B := fun b : Bool => F.filter fun Q => Q.card = c ∧ ({(x,b)} : Clause) ⊆ Q
  have hu : (F.filter fun Q => Q.card = c ∧ x ∈ vars Q) = B false ∪ B true := by
    ext Q
    simp only [B, mem_filter, mem_union, singleton_subset_iff]
    constructor
    · rintro ⟨hq,hw,hx⟩
      obtain ⟨⟨y,b⟩,hl,rfl⟩ := mem_image.mp hx
      cases b
      · exact Or.inl ⟨hq,hw,hl⟩
      · exact Or.inr ⟨hq,hw,hl⟩
    · rintro (⟨hq,hw,hl⟩|⟨hq,hw,hl⟩)
      · exact ⟨hq,hw,mem_image.mpr ⟨(x,false),hl,rfl⟩⟩
      · exact ⟨hq,hw,mem_image.mpr ⟨(x,true),hl,rfl⟩⟩
  have hd : Disjoint (B false) (B true) := by
    apply disjoint_left.mpr
    intro Q h1 h2
    obtain ⟨hq,_,hs⟩ := mem_filter.mp h1
    have ht := (mem_filter.mp h2).2.2
    have he : (x,false) = (x,true) :=
      hc Q hq (singleton_subset_iff.mp hs) (singleton_subset_iff.mp ht) rfl
    simp at he
  rw [degreeGroup_card,degreeGroup_card,vdeg,hu,card_union_of_disjoint hd]
  rfl

end MSP
end

/-! ## 23. Subexponential charges at logarithmic query size -/

section
/-!
### The cost of subexponential exact counting at logarithmic size

This file proves a conditional arithmetic result. A worst-case bound for the
cost of an exact count on instances of size at most m is an input hypothesis,
as is an upper bound for the work per scan. Neither is an axiom.
-/

namespace MSP

/-- At every fixed positive reciprocal exponent, a constant prefactor is allowed. -/
def SubexpCharge (f : ℕ → ℕ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → ∃ d : ℕ, 1 ≤ d ∧ ∀ m : ℕ, (f m)^u ≤ d * 2^m

/-- If m = O(log B), the charge at m is subpower in B. -/
theorem SubexpCharge.logarithmic {f : ℕ → ℕ} (hf : SubexpCharge f)
    {t C : ℕ} (ht : 1 ≤ t) (hc : 1 ≤ C) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ B : ℕ, 2 ≤ B → ∀ m : ℕ, m ≤ C * (Nat.log2 B + 1) →
      (1 + f m)^t ≤ d * B := by
  obtain ⟨d, hd, h⟩ := hf (t*C) (Nat.mul_pos ht hc)
  refine ⟨2^t * d * 2, Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) hd) (by decide), ?_⟩
  intro B hb m hm
  have hpow : 2^m ≤ (B*2)^C := by
    calc
      _ ≤ 2^(C*(Nat.log2 B + 1)) := Nat.pow_le_pow_right (by decide) hm
      _ = (2^(Nat.log2 B) * 2)^C := by rw [Nat.mul_comm C, pow_mul, pow_succ]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))) _
  have hf' : (f m)^t ≤ d * (B*2) := by
    apply (Nat.pow_le_pow_iff_left (show C ≠ 0 by omega)).mp
    rw [← pow_mul, mul_pow]
    exact (h m).trans (Nat.mul_le_mul (Nat.le_self_pow (by omega) _) hpow)
  have hu : (max 1 (f m))^t ≤ d * (B*2) := by
    rcases le_total 1 (f m) with hle|hge
    · rwa [max_eq_right hle]
    · rw [max_eq_left hge, one_pow]
      exact Nat.mul_pos hd (by omega : 0 < B*2)
  calc
    _ ≤ (2 * max 1 (f m))^t := Nat.pow_le_pow_left (by omega) _
    _ = 2^t * (max 1 (f m))^t := by rw [mul_pow]
    _ ≤ 2^t * (d * (B*2)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

/-- A separate half of the exponent budget is used for the tree and for counting. -/
theorem cost_bound {t C : ℕ} (ht : 1 ≤ t) (hc : 1 ≤ C)
    {f : ℕ → ℕ} (hf : SubexpCharge f) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ B : ℕ, 2 ≤ B → ∀ l m : ℕ,
      l^(2*t) ≤ C*B → m ≤ C * (Nat.log2 B + 1) → (l * (1 + f m))^t ≤ d*B := by
  obtain ⟨d, hd, h⟩ := hf.logarithmic (t := 2*t) (by omega) hc
  refine ⟨C*d, Nat.mul_pos hc hd, ?_⟩
  intro B hb l m hl hm
  apply (Nat.pow_le_pow_iff_left (show (2:ℕ) ≠ 0 by decide)).mp
  calc
    _ = l^(2*t) * (1 + f m)^(2*t) := by rw [← pow_mul, Nat.mul_comm t, mul_pow]
    _ ≤ (C * B) * (d * B) := Nat.mul_le_mul hl (h B hb m hm)
    _ = (C*d) * B^2 := by ring
    _ ≤ (C*d)^2 * B^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = _ := by rw [← mul_pow]

/-- Scan cost at most w*S per call, at most 2*l calls, and l leaf charges.
The conclusion is a cleared-power formulation of O(S * B^(1/t)). -/
theorem cost_with_scans {t C : ℕ} (ht : 1 ≤ t) (hc : 1 ≤ C)
    {f : ℕ → ℕ} (hf : SubexpCharge f) (w : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ B : ℕ, 2 ≤ B → ∀ S l m : ℕ, 1 ≤ S →
      l^(2*t) ≤ C*B → m ≤ C * (Nat.log2 B + 1) →
      (2*l*(w*S) + l*f m)^t ≤ d*S^t*B := by
  obtain ⟨d, hd, h⟩ := cost_bound ht hc hf
  refine ⟨(2*w+1)^t * d, Nat.mul_pos (Nat.pow_pos (by omega)) hd, ?_⟩
  intro B hb S l m hs hl hm
  have he : 2*l*(w*S) + l*f m ≤ ((2*w+1)*S)*(l*(1+f m)) := by
    calc
      _ ≤ 2*l*(w*S) + S*(l*f m) :=
        Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ hs)
      _ ≤ _ := by nlinarith [Nat.zero_le (2*w*S*l*f m), Nat.zero_le (S*l)]
  calc
    _ ≤ (((2*w+1)*S)*(l*(1+f m)))^t := Nat.pow_le_pow_left he _
    _ = ((2*w+1)^t*S^t)*(l*(1+f m))^t := by rw [mul_pow, mul_pow (2*w+1)]
    _ ≤ ((2*w+1)^t*S^t)*(d*B) := Nat.mul_le_mul_left _ (h B hb l m hl hm)
    _ = _ := by ring

end MSP
end

/-! ## 24. Accuracy and size guarantees -/

section
/-!
The error, number of leaves, and query size are unconditional for the reference
estimator. The cost of performing the scans and exact count is kept separate.
-/
namespace MSP
open Finset

def packClauses (F : Form) := greedy F ∅
theorem pack_valid : ValidPack packClauses := by
  intro F
  refine ⟨greedy_sub F ∅,?_,?_⟩
  · simpa [PetalPacking, Set.Pairwise, packClauses] using greedy_pack F ∅
  · intro k K hw he h
    simpa [Covered] using greedy_cover F ∅ k K (by simpa using hw) (by simpa using he) h

/-- The parameters chosen before seeing the instance are k, t, D, A, and the
constant C. The cutoff K depends on the precision B only. -/
def estimate (pick : ℕ → Form → Pick) (D K : ℕ) (F : Form) : Output :=
  solve exactCube (pick D) packClauses K F

structure Guarantee (t C B n : ℕ) (F : Form) (y : Output) : Prop where
  nonneg : 0 ≤ y.value
  lower : y.value ≤ mass n F
  additive : mass n F - y.value ≤ 1 / (B:ℚ)
  msp : (mass n F - y.value)^2 ≤ mass n F * (1 - mass n F) / (B:ℚ)
  leaves : y.leaves^(2*t) ≤ C*B
  peak : y.peak ≤ C * (B.log2+1)
  calls : y.calls+1 = 2*y.leaves

def Matches (k t : ℕ) (pick : ℕ → Form → Pick) : Prop :=
  ∃ D A C : ℕ, 2 ≤ D ∧ 1 ≤ A ∧ 1 ≤ C ∧
  ∀ B : ℕ, 1 ≤ B → ∃ K : ℕ, K = cutoff k A B ∧ 1 ≤ K ∧ K ≤ C*(B.log2+1) ∧
  ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
    Guarantee t C B n F (estimate pick D K F)

private theorem log_bound {B k : ℕ} (hb : 1 ≤ B) :
    (2^k * B : ℕ).log2 + 1 ≤ (k+1)*(B.log2+1) := by
  have he : (2^k * B : ℕ) < 2^(k+(B.log2+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide))
  have h' := (Nat.log2_self_le (by positivity : (2^k * B : ℕ) ≠ 0)).trans_lt he
  have hlt : (2^k * B : ℕ).log2 < k+(B.log2+1) :=
    lt_of_not_ge (fun h => h'.not_ge (Nat.pow_le_pow_right (by decide) h))
  nlinarith [Nat.zero_le (k*B.log2)]

theorem matches_of_family {k t R : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (family : ∀ D : ℕ, 2 ≤ D → Policy k D R)
    (pick : ℕ → Form → Pick)
    (sel : ∀ D hd, ValidSelector (family D hd) (pick D))
    (poly : ∃ d : ℕ, ∀ D hd, slots (family D hd) ≤ D^d) :
    Matches k t pick := by
  obtain ⟨d,hpoly⟩ := poly
  obtain ⟨s,_,hp⟩ := precision k (2*t) (by omega)
  obtain ⟨D,A,hd,ha,rate⟩ := path_rate (k*R) d s
  obtain ⟨C,hc,prec⟩ := hp A ha
  let p := family D hd
  let Z := C*(k+1)
  let C' := 1 + C*2^k + Z + queryFactor p * Z
  have h1 : C*2^k ≤ C' := by unfold C'; omega
  have h2 : Z ≤ C' := by unfold C'; omega
  have h3 : queryFactor p * Z ≤ C' := by unfold C'; omega
  refine ⟨D,A,C',hd,ha,by unfold C'; omega,?_⟩
  intro B hb
  have db : 2 ≤ 2^k*B := by
    have h : 2^1 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    exact le_trans (by simpa using h : 2 ≤ (2:ℕ)^k) (Nat.le_mul_of_pos_right _ hb)
  obtain ⟨K,heq,hk',hSize,herr⟩ := prec _ db
  have hK : K ≤ Z * (B.log2+1) :=
    hSize.trans (by rw [show Z = C*(k+1) from rfl, mul_assoc]; exact Nat.mul_le_mul_left _ (log_bound hb))
  refine ⟨K,heq,hk',hK.trans (Nat.mul_le_mul_right _ h2),?_⟩
  intro n F hw hn
  let y := estimate pick D K F
  have cert : Cert p n K 0 0 F y := solve_cert hd (fun _ => rfl) (sel D hd) pack_valid hw hn
  obtain ⟨err,lc⟩ := herr y.leaves (rate _ _ _ (hpoly D hd) cert.paths)
  have add := cert.error.trans err
  refine ⟨cert.nonneg,cert.low,?_,solve_variance hb hw hn cert add,?_,?_,cert.tree⟩
  · apply add.trans
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := k))
  · rw [← mul_assoc] at lc
    exact lc.trans (Nat.mul_le_mul_right _ h1)
  · refine cert.peak.trans ((Nat.mul_le_mul_left _ hK).trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h3

/-- A call costs at most w*S scan units, and an exact leaf at most f(peak)
additional units. This is an upper charge, not the running time of Lean's evaluator. -/
def charge (w S : ℕ) (f : ℕ → ℕ) (y : Output) : ℕ :=
  y.calls * (w*S) + y.leaves * f y.peak

def ChargedMSP (k t : ℕ) (pick : ℕ → Form → Pick) : Prop :=
  ∀ f : ℕ → ℕ, SubexpCharge f → ∀ w : ℕ, ∃ D A C d : ℕ, 2 ≤ D ∧ 1 ≤ A ∧ 1 ≤ C ∧ 1 ≤ d ∧
  ∀ B : ℕ, 1 ≤ B → ∃ K : ℕ, K = cutoff k A B ∧ 1 ≤ K ∧ K ≤ C*(B.log2+1) ∧
  ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
    let y := estimate pick D K F
    Guarantee t C B n F y ∧ (charge w (F.card+1) f y)^t ≤ d*(F.card+1)^t*B

theorem Matches.charged {k t : ℕ} {pick : ℕ → Form → Pick}
    (h : Matches k t pick) (ht : 1 ≤ t) : ChargedMSP k t pick := by
  obtain ⟨D,A,C,hd,ha,hc,main⟩ := h
  intro f hf w
  obtain ⟨d,hpos,cost⟩ := cost_with_scans ht hc hf w
  refine ⟨D,A,C,d*2,hd,ha,hc,by omega,?_⟩
  intro B hb
  obtain ⟨K,heq,hK,hSize,acc⟩ := main B hb
  refine ⟨K,heq,hK,hSize,?_⟩
  intro n F hw hn
  have g := acc n F hw hn
  let y := estimate pick D K F
  let S := F.card + 1
  refine ⟨g,?_⟩
  have hbb : B ≤ B*2 := by omega
  have logMono : B.log2 ≤ (B*2).log2 := by
    have he := (Nat.log2_self_le (show B ≠ 0 by omega)).trans_lt (hbb.trans_lt Nat.lt_log2_self)
    exact Nat.le_of_lt_succ (lt_of_not_ge fun hh => he.not_ge (Nat.pow_le_pow_right (by decide) hh))
  have hcalls : y.calls ≤ 2*y.leaves := by
    have hh : y.calls+1 = 2*y.leaves := g.calls
    omega
  have bound := cost (B*2) (by omega) S y.leaves y.peak (Nat.succ_pos _)
    (g.leaves.trans (Nat.mul_le_mul_left _ hbb))
    (g.peak.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right logMono _)))
  refine (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right (w*S) hcalls)
    (y.leaves * f y.peak)) t).trans (bound.trans_eq ?_)
  unfold S
  ring

/-- The proof and tree statistics are unchanged under substitution of an exact
counter on the active variables. -/
theorem replace_exact {count : Form → ℚ} (cnt : ∀ F, count F = exactCube F)
    (pick : ℕ → Form → Pick) (D K : ℕ) (F : Form) :
    solve count (pick D) packClauses K F = estimate pick D K F := by
  rw [funext cnt]
  rfl

end MSP
end

/-! ## 25. Work of the recursive estimator -/

section
/-!
A structural cost for the actual recursion. Each call pays one plus the
number of subset records of its formula, and exact calls additionally pay
the user-specified query price. The original formula has its own normalization
pass. This does not time Lean's finite sets, or assume that brute force is fast.
-/
namespace MSP
open Finset

def units (F : Form) := 1 + (records F).card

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

def tally (work : Form → ℕ) (pick : ℕ → Form → Pick) (D K : ℕ) (F : Form) :=
  units F + tallyAux work (pick D) K (occurrences F+1) (normalize F)

variable {k D R : ℕ} {p : Policy k D R} {F : Form}

theorem units_bound (hw : ∀ Q ∈ F, Q.card ≤ k) :
    units F ≤ (1 + 2^k) * (occurrences F + 1) := by
  have hc : F.card ≤ occurrences F + 1 := by
    have h : (F.erase ∅).card ≤ occurrences F :=
      (occurrences_card (F := F.erase ∅) (fun _ hq =>
        nonempty_iff_ne_empty.mpr (mem_erase.mp hq).1)).trans (occurrences_mono (erase_subset _ _))
    by_cases h0 : ∅ ∈ F
    · rw [card_erase_of_mem h0] at h
      omega
    · rw [erase_eq_of_notMem h0] at h
      omega
  unfold units
  rw [add_mul,one_mul]
  exact Nat.add_le_add (by omega) ((records_bound hw).trans (Nat.mul_le_mul_left _ hc))

theorem tallyAux_bound {pick : Form → Pick} {work : Form → ℕ}
    (sel : ValidSelector p pick) (K fuel base m price : ℕ)
    (hw : ∀ Q ∈ F, Q.card ≤ k) (hr : Reduced F) (hc : ∀ Q ∈ F, Clean Q)
    (size : occurrences F ≤ base) (bill : ∀ Q, querySize Q ≤ m → work Q ≤ price)
    (peak : (solveAux exactCube pick packClauses K fuel F).peak ≤ m) :
    let y := solveAux exactCube pick packClauses K fuel F
    tallyAux work pick K fuel F ≤ y.calls * ((1+2^k)*(base+1)) + y.leaves * price := by
  induction fuel generalizing F with
  | zero =>
    simpa [tallyAux,solveAux,leaf] using
      ((units_bound hw).trans ((Nat.mul_le_mul_left (1+2^k) (Nat.succ_le_succ size)).trans
        (Nat.le_add_right _ price)))
  | succ u ih =>
    have hu := (units_bound hw).trans (Nat.mul_le_mul_left (1+2^k) (Nat.succ_le_succ size))
    have hl := hu.trans (Nat.le_add_right _ price)
    rw [solveAux] at peak
    simp only [tallyAux,solveAux]
    split
    · simpa [leaf] using hl
    split
    · simpa [leaf] using hl
    split
    · simpa [leaf] using hl
    rename_i he hn hg
    rw [if_neg he, if_neg hn, if_neg hg] at peak
    have hs := sel F hr hc hw
    cases hp : pick F with
    | none =>
      rw [hp] at peak
      simpa [leaf] using Nat.add_le_add hu (bill F peak)
    | some v =>
      obtain ⟨A,C,c⟩ := v
      rw [hp] at hs peak
      obtain ⟨s,ha,_⟩ := hs
      have a (b : Bool) := ih (F := child F A C b) (s.child_width b hw)
        (s.child_reduced b) (s.child_clean b) ((s.child_decreases b ha).le.trans size)
      have ha' := a true ((Nat.le_max_left _ _).trans peak)
      have hb' := a false ((Nat.le_max_right _ _).trans peak)
      apply (Nat.add_le_add (Nat.add_le_add hu ha') hb').trans_eq
      simp only [combine, Nat.succ_eq_add_one]
      ring

theorem solveAux_positive (pick : Form → Pick) (K fuel : ℕ) (G : Form) :
    1 ≤ (solveAux exactCube pick packClauses K fuel G).calls := by
  cases fuel
  · exact le_rfl
  rw [solveAux]
  split
  · exact le_rfl
  split
  · exact le_rfl
  split
  · exact le_rfl
  cases pick G with
  | none => exact le_rfl
  | some v =>
    obtain ⟨A,C,c⟩ := v
    exact Nat.succ_pos _

def scanFactor (k : ℕ) := 2*((1+2^k)*(k+1))

theorem tally_bound {pick : ℕ → Form → Pick} {work : Form → ℕ}
    (sel : ValidSelector p (pick D)) (K : ℕ)
    (hw : ∀ Q ∈ F, Q.card ≤ k) (f : ℕ → ℕ)
    (bill : ∀ Q m, querySize Q ≤ m → work Q ≤ f m) :
    tally work pick D K F ≤ charge (scanFactor k) (F.card+1) f (estimate pick D K F) := by
  let y := estimate pick D K F
  have hc : 1 ≤ y.calls := solveAux_positive (pick D) K (occurrences F+1) (normalize F)
  have bound := tallyAux_bound (work := work) sel K (occurrences F+1)
    (occurrences F) y.peak (f y.peak) (fun Q h => hw Q (normalize_sub F h))
    (normalize_reduced F) (normalize_clean F) (occurrences_mono (normalize_sub F))
    (fun Q h => bill Q _ h) le_rfl
  let U := (1 + 2^k)*(occurrences F+1)
  have hu : U ≤ (1+2^k)*(k+1)*(F.card+1) := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith [occurrences_width hw]
  refine (Nat.add_le_add (units_bound hw) bound).trans ?_
  change U + (y.calls * U + y.leaves * f y.peak) ≤
    y.calls * (scanFactor k * (F.card+1)) + y.leaves * f y.peak
  rw [← add_assoc]
  apply Nat.add_le_add_right
  refine (Nat.add_le_add (Nat.le_mul_of_pos_left U hc) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_left y.calls hu)
    (Nat.mul_le_mul_left y.calls hu)).trans_eq ?_
  unfold scanFactor
  ring

def WorkMSP (k t : ℕ) (pick : ℕ → Form → Pick) : Prop :=
  ∀ (work : Form → ℕ) (f : ℕ → ℕ), SubexpCharge f →
    (∀ Q m, querySize Q ≤ m → work Q ≤ f m) →
  ∃ D A C d : ℕ, 2 ≤ D ∧ 1 ≤ A ∧ 1 ≤ C ∧ 1 ≤ d ∧
  ∀ B : ℕ, 1 ≤ B → ∃ K : ℕ, K = cutoff k A B ∧ 1 ≤ K ∧ K ≤ C*(B.log2+1) ∧
  ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
    Guarantee t C B n F (estimate pick D K F) ∧
    (tally work pick D K F)^t ≤ d*(F.card+1)^t*B

theorem charged_to_work {k t : ℕ} {pick : ℕ → Form → Pick}
    (chg : ChargedMSP k t pick)
    (ok : ∀ D, 2 ≤ D → ∃ (R : ℕ) (p : Policy k D R), ValidSelector p (pick D)) :
    WorkMSP k t pick := by
  intro work f hf bill
  obtain ⟨D,A,C,d,hd,ha,hc,hd',main⟩ := chg f hf (scanFactor k)
  obtain ⟨R,p,sel⟩ := ok D hd
  refine ⟨D,A,C,d,hd,ha,hc,hd',?_⟩
  intro B hb
  obtain ⟨K,he,hK,hs,main'⟩ := main B hb
  refine ⟨K,he,hK,hs,?_⟩
  intro n F hw hn
  obtain ⟨g,b⟩ := main' n F hw hn
  exact ⟨g, (Nat.pow_le_pow_left (tally_bound sel K hw f bill) t).trans b⟩

end MSP
end

/-! ## 26. Instantiation for disjoint petals -/

section
namespace MSP
/-- The variable-disjoint construction from the manuscript. -/
theorem strong_msp (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Matches k t (pickStrong k) := by
  apply matches_of_family hk ht (fun D hd => strongPolicy k D hk hd)
    (pickStrong k) (fun D hd => pickStrong_spec k D hk hd)
  obtain ⟨d,h⟩ := strong_polynomial k
  exact ⟨d,fun M hm => h M hm⟩

theorem strong_cost (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ChargedMSP k t (pickStrong k) := (strong_msp k t hk ht).charged ht
end MSP
end

/-! ## 27. Theorem 4.1 and Corollary 4.2 -/

section
/-!
### Main results of Section 4

The numerical guarantee holds for a specified estimator on every input CNF.
The work bound below is conditional on the price of exact counting.
-/
namespace MSP
open Finset

/-- The satisfying fraction and sampling guarantees from Theorem 4.1
and Corollary 4.2, with the dyadic answer and query bounds made explicit. -/
theorem matching_sampling (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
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
  obtain ⟨D,A,C,hd,ha,hc,main⟩ := strong_msp k t hk ht
  refine ⟨D,A,C,hd,ha,hc,?_⟩
  intro B hb n F hw hn
  obtain ⟨K,rfl,_,_,h⟩ := main B hb
  have g := h n F hw hn
  exact ⟨g.nonneg,g.lower,g.additive,g.msp,
    solve_dyadic_bounded (count := exactCube) (fun _ => rfl)
      (pickStrong k D) packClauses (cutoff k A B) F (g.lower.trans (mass_le_one n F)),
    g.peak,g.leaves,g.calls⟩

/-- Theorem 4.1 in the structural cost model of WorkMSP. -/
theorem strong_work (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    WorkMSP k t (pickStrong k) :=
  charged_to_work (strong_cost k t hk ht) (fun D hd =>
    ⟨2, strongPolicy k D hk hd, pickStrong_spec k D hk hd⟩)

end MSP
end
