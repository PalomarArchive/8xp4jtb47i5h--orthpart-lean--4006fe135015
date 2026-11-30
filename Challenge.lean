module

public import Mathlib

@[expose] public section

/-!
# A set of 80 points in the plane with no orthogonal 4-partition

L. Martínez-Sandoval, *Counterexamples and symmetry for uneven orthogonal mass partitions in the
plane*, arXiv:2609.16757. Let `P` be a set of `2m` points in the plane. An *orthogonal
`k`-partition* of `P` is a pair of perpendicular lines cutting `P` into four cyclically consecutive
classes of sizes `k, k, m - k, m - k`, where a point on a cutting line may be assigned to either of
the two sectors next to it. Maldonado and Roldán-Pensado proved that `k = 1` always works; the
paper gives a set of 96 points with no orthogonal 8-partition and asks (Problem
`q:smaller-discrete`): what is the smallest `k` for which a counterexample exists, and in
particular, is there one for some `2 ≤ k ≤ 7`?

Here is a set of 80 points with no orthogonal 4-partition, so the smallest such `k` is at most 4.

We model the plane as `ℝ × ℝ`. The lines are `{x | dot u x = c₁}` and `{x | dot v x = c₂}` with
`u, v ≠ 0` and `dot u v = 0`. The four (closed) sectors are indexed by `Bool × Bool`: the first
coordinate says on which side of the first line a point is, the second the same for the second
line. Two sectors are next to each other (adjacent) when they differ in exactly one coordinate;
"two adjacent sectors of size `k`, the other two of size `m - k`" is the cyclic pattern
`k, k, m - k, m - k`.
-/

namespace OrthPartition

/-- The dot product on `ℝ × ℝ`. -/
def dot (u x : ℝ × ℝ) : ℝ := u.1 * x.1 + u.2 * x.2

/-- Two of the four sectors are adjacent if they differ in exactly one coordinate. -/
def Adjacent (s t : Bool × Bool) : Prop := s ≠ t ∧ (s.1 = t.1 ∨ s.2 = t.2)

/-- `P` has an orthogonal `k`-partition: perpendicular lines `dot u x = c₁` and `dot v x = c₂`, and
an assignment `σ` of the points to the four sectors that respects the strict sides of both lines
(points on a line are free), with two adjacent sectors receiving `k` points each and the other two
receiving `|P| / 2 - k` points each. -/
def HasOrthPartition (P : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∃ (u v : ℝ × ℝ) (c₁ c₂ : ℝ) (σ : ℝ × ℝ → Bool × Bool),
    u ≠ 0 ∧ v ≠ 0 ∧ dot u v = 0 ∧
    (∀ x ∈ P, (c₁ < dot u x → (σ x).1 = true) ∧ (dot u x < c₁ → (σ x).1 = false) ∧
      (c₂ < dot v x → (σ x).2 = true) ∧ (dot v x < c₂ → (σ x).2 = false)) ∧
    ∃ s t : Bool × Bool, Adjacent s t ∧
      (P.filter (fun x => σ x = s)).card = k ∧ (P.filter (fun x => σ x = t)).card = k ∧
      ∀ r : Bool × Bool, r ≠ s → r ≠ t → (P.filter (fun x => σ x = r)).card = P.card / 2 - k


/-- There is a set of 80 points in the plane with no orthogonal 4-partition. -/
theorem exists_no_orthPartition_80_4 :
    ∃ P : Finset (ℝ × ℝ), P.card = 80 ∧ ¬ HasOrthPartition P 4 := by
  sorry

end OrthPartition
