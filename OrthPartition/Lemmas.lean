module

public import OrthPartition.Reduce

@[expose] public section

/-!
# Abstract lemmas: sandwiching top sets, a lower bound for `|A ∩ B|`, cones of directions
-/

namespace OrthPartition

section Sandwich

variable {ι : Type*} [DecidableEq ι]

/-- A top set of size `s` is sandwiched between `T0` and `T0 ∪ W` when every point of `T0` is
strictly above every point outside `T0`, every point of `W` is strictly above every point outside
`T0 ∪ W`, and `|T0| ≤ s ≤ |T0 ∪ W|`. -/
lemma top_sandwich (f : ι → ℝ) (A T0 W : Finset ι) (s : ℕ)
    (hA : ∃ c : ℝ, (∀ i, c < f i → i ∈ A) ∧ (∀ i ∈ A, c ≤ f i)) (hcard : A.card = s)
    (hT : ∀ x ∈ T0, ∀ y, y ∉ T0 → f y < f x)
    (hW : ∀ w ∈ W, ∀ y, y ∉ T0 → y ∉ W → f y < f w)
    (h1 : T0.card ≤ s) (h2 : s ≤ (T0 ∪ W).card) : T0 ⊆ A ∧ A ⊆ T0 ∪ W := by
  obtain ⟨c, hc1, hc2⟩ := hA
  constructor
  · intro x hx
    by_contra hxA
    have hcx : f x ≤ c := by
      by_contra h; push Not at h; exact hxA (hc1 x h)
    have hsub : A ⊆ T0.erase x := by
      intro z hz
      have hz' := hc2 z hz
      rw [Finset.mem_erase]
      refine ⟨fun h => hxA (h ▸ hz), ?_⟩
      by_contra hzT
      have := hT x hx z hzT
      linarith
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx] at this
    have : 0 < T0.card := Finset.card_pos.2 ⟨x, hx⟩
    omega
  · intro y hy
    by_contra hyTW
    rw [Finset.mem_union, not_or] at hyTW
    have hcy := hc2 y hy
    have hsub : insert y (T0 ∪ W) ⊆ A := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_union] at hz
      rcases hz with rfl | hz | hz
      · exact hy
      · exact hc1 z (by have := hT z hz y hyTW.1; linarith)
      · exact hc1 z (by have := hW z hz y hyTW.1 hyTW.2; linarith)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_union, not_or]; exact hyTW)] at this
    omega

/-- Lower bound for `|A ∩ B|` from `T0A ⊆ A ⊆ T0A ∪ WA` and `T0B ⊆ B`. -/
lemma inter_lb (A B T0A WA T0B : Finset ι) (hA2 : A ⊆ T0A ∪ WA)
    (hB1 : T0B ⊆ B) :
    (T0A ∩ T0B).card + A.card ≤ (A ∩ B).card + T0A.card + (WA \ T0B).card := by
  have e1 : A.card = (A ∩ T0B).card + (A \ T0B).card := (Finset.card_inter_add_card_sdiff A T0B).symm
  have e2 : (A ∩ T0B).card ≤ (A ∩ B).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hB1)
  have e3 : A \ T0B ⊆ (T0A \ T0B) ∪ (WA \ T0B) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    rcases Finset.mem_union.1 (hA2 hx.1) with h | h
    · exact Or.inl ⟨h, hx.2⟩
    · exact Or.inr ⟨h, hx.2⟩
  have e4 := (Finset.card_le_card e3).trans (Finset.card_union_le _ _)
  have e5 : (T0A ∩ T0B).card + (T0A \ T0B).card = T0A.card := Finset.card_inter_add_card_sdiff _ _
  omega

end Sandwich

section Cone

/-- Integer dot product. -/
def dotZ (g v : ℤ × ℤ) : ℤ := g.1 * v.1 + g.2 * v.2

/-- `v` has nonnegative dot product with every generator. -/
def nonnegZ (gs : List (ℤ × ℤ)) (v : ℤ × ℤ) : Bool := gs.all (fun g => decide (0 ≤ dotZ g v))

/-- `v` has nonnegative dot product with every generator and positive with at least one. -/
def posZ (gs : List (ℤ × ℤ)) (v : ℤ × ℤ) : Bool :=
  nonnegZ gs v && gs.any (fun g => decide (0 < dotZ g v))

/-- The point of `ℝ × ℝ` with integer coordinates `v`. -/
def castP (v : ℤ × ℤ) : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))

/-- `a` is a positive combination of the generators, in the form used below. -/
def InCone (gs : List (ℤ × ℤ)) (a : ℝ × ℝ) : Prop :=
  ∀ v : ℤ × ℤ, (posZ gs v = true → 0 < dot a (castP v)) ∧ (nonnegZ gs v = true → 0 ≤ dot a (castP v))

lemma dot_castP_add (l μ : ℝ) (d e v : ℤ × ℤ) :
    dot (l • castP d + μ • castP e) (castP v) = l * (dotZ d v : ℝ) + μ * (dotZ e v : ℝ) := by
  simp only [dot, castP, dotZ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]; push_cast; ring

lemma inCone_ray (d : ℤ × ℤ) {l : ℝ} (hl : 0 < l) : InCone [d] (l • castP d) := by
  intro v
  have h : dot (l • castP d) (castP v) = l * (dotZ d v : ℝ) := by
    simp only [dot, castP, dotZ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring
  simp only [posZ, nonnegZ, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    Bool.and_true, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, h]
  constructor
  · rintro ⟨_, h2⟩; exact mul_pos hl (by exact_mod_cast h2)
  · intro h1; exact mul_nonneg hl.le (by exact_mod_cast h1)

lemma inCone_cone (d e : ℤ × ℤ) {l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ) :
    InCone [d, e] (l • castP d + μ • castP e) := by
  intro v
  rw [dot_castP_add]
  simp only [posZ, nonnegZ, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    Bool.and_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have cd : ((0 : ℤ) ≤ dotZ d v) → (0 : ℝ) ≤ dotZ d v := fun h => by exact_mod_cast h
  have ce : ((0 : ℤ) ≤ dotZ e v) → (0 : ℝ) ≤ dotZ e v := fun h => by exact_mod_cast h
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · have : (0 : ℝ) < dotZ d v := by exact_mod_cast h3
      nlinarith [mul_pos hl this, mul_nonneg hμ.le (ce h2)]
    · have : (0 : ℝ) < dotZ e v := by exact_mod_cast h3
      nlinarith [mul_pos hμ this, mul_nonneg hl.le (cd h1)]
  · rintro ⟨h1, h2⟩
    nlinarith [mul_nonneg hl.le (cd h1), mul_nonneg hμ.le (ce h2)]

/-- Integer cross product. -/
def crossZ (d e : ℤ × ℤ) : ℤ := d.1 * e.2 - d.2 * e.1

/-- If `cross d a ≥ 0`, `cross a e > 0` and `cross d e > 0`, then `a` is on the ray of `d` or in
the open cone between `d` and `e`. -/
lemma mem_cone_of_cross (d e : ℤ × ℤ) (a : ℝ × ℝ) (hde : 0 < crossZ d e)
    (h1 : 0 ≤ (d.1 : ℝ) * a.2 - d.2 * a.1) (h2 : 0 < a.1 * (e.2 : ℝ) - a.2 * e.1) :
    (∃ l : ℝ, 0 < l ∧ a = l • castP d) ∨
      (∃ l μ : ℝ, 0 < l ∧ 0 < μ ∧ a = l • castP d + μ • castP e) := by
  have hD : (0 : ℝ) < (d.1 : ℝ) * e.2 - d.2 * e.1 := by
    have : (0 : ℝ) < (crossZ d e : ℝ) := by exact_mod_cast hde
    simpa [crossZ] using this
  set D := (d.1 : ℝ) * e.2 - d.2 * e.1
  set l := (a.1 * (e.2 : ℝ) - a.2 * e.1) / D
  set μ := ((d.1 : ℝ) * a.2 - d.2 * a.1) / D
  have hl : 0 < l := div_pos h2 hD
  have ha : a = l • castP d + μ • castP e := by
    refine Prod.ext ?_ ?_ <;>
      simp only [castP, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, l, μ] <;>
      field_simp <;> ring
  rcases (div_nonneg h1 hD.le).lt_or_eq with hμ | hμ
  · exact Or.inr ⟨l, μ, hl, hμ, ha⟩
  · refine Or.inl ⟨l, hl, ?_⟩
    rw [ha, show μ = 0 from hμ.symm]; simp

end Cone

end OrthPartition
