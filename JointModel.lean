module

public import MSPModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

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
