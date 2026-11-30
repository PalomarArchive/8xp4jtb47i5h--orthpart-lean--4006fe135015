module

public import OrthPartition

@[expose] public section

/-! # Proved solution

The statement of `Challenge.lean`, proved from the explicit point set and the region certificates
in `OrthPartition/K4.lean`. -/

namespace OrthPartition

/-- There is a set of 80 points in the plane with no orthogonal 4-partition. -/
theorem exists_no_orthPartition_80_4 :
    ∃ P : Finset (ℝ × ℝ), P.card = 80 ∧ ¬ HasOrthPartition P 4 :=
  K4.exists_no_orthPartition

end OrthPartition
