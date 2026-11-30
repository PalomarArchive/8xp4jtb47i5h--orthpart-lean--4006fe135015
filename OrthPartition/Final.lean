module

public import OrthPartition.Check

@[expose] public section

/-!
# From a passing check to "no orthogonal `k`-partition"
-/

namespace OrthPartition

/-- The real point set of an integer point list. -/
noncomputable def ptSet (pts : List (ℤ × ℤ)) : Finset (ℝ × ℝ) :=
  (Finset.univ : Finset (Fin pts.length)).image (fun i => castP pts[i])

lemma castP_injective : Function.Injective castP := by
  intro p q h
  simp only [castP, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma ptSet_inj {pts : List (ℤ × ℤ)} (hnd : pts.Nodup) :
    Function.Injective (fun i : Fin pts.length => castP pts[i]) := by
  intro i j h
  have := castP_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 this)

lemma card_ptSet {pts : List (ℤ × ℤ)} (hnd : pts.Nodup) : (ptSet pts).card = pts.length := by
  rw [ptSet, Finset.card_image_of_injective _ (ptSet_inj hnd)]; simp

/-- Pull a subset of `ptSet pts` back to point indices. -/
noncomputable def pull (pts : List (ℤ × ℤ)) (S : Finset (ℝ × ℝ)) : Finset (Fin pts.length) :=
  Finset.univ.filter (fun i => castP pts[i] ∈ S)

lemma card_pull {pts : List (ℤ × ℤ)} (hnd : pts.Nodup) {S : Finset (ℝ × ℝ)} (hS : S ⊆ ptSet pts) :
    (pull pts S).card = S.card := by
  have : S = (pull pts S).image (fun i => castP pts[i]) := by
    ext x
    simp only [pull, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (hS hx)
      exact ⟨i, hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  conv_rhs => rw [this]
  rw [Finset.card_image_of_injective _ (ptSet_inj hnd)]

lemma pull_inter (pts : List (ℤ × ℤ)) (S T : Finset (ℝ × ℝ)) :
    pull pts S ∩ pull pts T = pull pts (S ∩ T) := by
  ext i; simp [pull]

lemma isTop_pull {pts : List (ℤ × ℤ)} {a : ℝ × ℝ} {S : Finset (ℝ × ℝ)} (h : IsTop (ptSet pts) a S) :
    ∃ t : ℝ, (∀ i, t < dot a (castP pts[i]) → i ∈ pull pts S) ∧
      (∀ i ∈ pull pts S, t ≤ dot a (castP pts[i])) := by
  obtain ⟨_, t, h1, h2⟩ := h
  refine ⟨t, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1 _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩) hi
  · simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact h2 _ hi

/-- Soundness of the whole check. -/
theorem no_partition_of_check (pts : List (ℤ × ℤ)) (k : ℕ) (R : List Reg) (hnd : pts.Nodup)
    (hR : R.all (regOK pts k) = true) (hcons : consecOK R = true) (hax : axesOK R = true) :
    ¬ HasOrthPartition (ptSet pts) k := by
  intro h
  obtain ⟨a, ha, A, B, hAt, hBt, hAc, hBc, hABc⟩ := reduce h
  rw [List.all_eq_true] at hR
  have hcross : ∀ r ∈ R, 0 < crossZ r.d r.e := by
    intro r hr
    have := hR r hr
    simp only [regOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  obtain ⟨r, hr, hcone⟩ := cover R hcons hax hcross a ha
  have hok := hR r hr
  simp only [regOK, Bool.and_eq_true] at hok
  have hA' := isTop_pull hAt
  have hB' := isTop_pull hBt
  have hAc' : (pull pts A).card = 2 * k := by rw [card_pull hnd hAt.1, hAc]
  have hBc' : (pull pts B).card = pts.length / 2 := by
    rw [card_pull hnd hBt.1, hBc, card_ptSet hnd]
  have hI : (pull pts A ∩ pull pts B).card = k := by
    rw [pull_inter, card_pull hnd (Finset.inter_subset_left.trans hAt.1), hABc]
  rcases hcone with hc | hc
  · exact certOK_sound pts k _ _ hok.1.2 a hc _ _ hA' hB' hAc' hBc' hI
  · exact certOK_sound pts k _ _ hok.2 a hc _ _ hA' hB' hAc' hBc' hI

end OrthPartition
