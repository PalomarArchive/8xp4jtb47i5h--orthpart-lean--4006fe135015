module

public import OrthPartition.Defs

@[expose] public section

/-!
# Reduction to two top sets

An orthogonal `k`-partition gives a direction `a ≠ 0`, a set `A` of `2k` points that is the
(closed) top part of `P` in direction `a`, and a set `B` of `|P| / 2` points that is the top part of
`P` in the perpendicular direction `J a`, with `|A ∩ B| = k`.
-/

namespace OrthPartition

/-- Rotation by a quarter turn. -/
def J (a : ℝ × ℝ) : ℝ × ℝ := (-a.2, a.1)

/-- `A ⊆ P` is a top set of `P` in direction `a`: for some threshold `c`, it contains every point
with `dot a x > c` and only points with `dot a x ≥ c`. -/
def IsTop (P : Finset (ℝ × ℝ)) (a : ℝ × ℝ) (A : Finset (ℝ × ℝ)) : Prop :=
  A ⊆ P ∧ ∃ c : ℝ, (∀ x ∈ P, c < dot a x → x ∈ A) ∧ (∀ x ∈ A, c ≤ dot a x)

lemma isTop_of_scale {P : Finset (ℝ × ℝ)} {b w : ℝ × ℝ} {B : Finset (ℝ × ℝ)} {l : ℝ} (hl : 0 < l)
    (h : ∀ x, dot b x = l * dot w x) (hB : IsTop P b B) : IsTop P w B := by
  obtain ⟨hsub, c, h1, h2⟩ := hB
  refine ⟨hsub, c / l, fun x hx hc => h1 x hx ?_, fun x hx => ?_⟩
  · rw [h, ← div_lt_iff₀' hl]; exact hc
  · have := h2 x hx; rw [h] at this; rw [div_le_iff₀' hl]; exact this

lemma isTop_compl {P : Finset (ℝ × ℝ)} {b b' : ℝ × ℝ} {B : Finset (ℝ × ℝ)}
    (h : ∀ x, dot b' x = - dot b x) (hB : IsTop P b B) : IsTop P b' (P \ B) := by
  obtain ⟨hsub, c, h1, h2⟩ := hB
  refine ⟨Finset.sdiff_subset, -c, fun x hx hc => ?_, fun x hx => ?_⟩
  · rw [h] at hc
    refine Finset.mem_sdiff.2 ⟨hx, fun hxB => ?_⟩
    have := h2 x hxB; linarith
  · rw [Finset.mem_sdiff] at hx
    rw [h]
    by_contra hlt
    exact hx.2 (h1 x hx.1 (by linarith))

/-- In the plane, a nonzero vector perpendicular to `a ≠ 0` is a nonzero multiple of `J a`. -/
lemma perp_eq_smul_J {a b : ℝ × ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : dot a b = 0) :
    ∃ l : ℝ, l ≠ 0 ∧ ∀ x, dot b x = l * dot (J a) x := by
  have hn : a.1 ^ 2 + a.2 ^ 2 ≠ 0 := by
    intro h0
    apply ha
    have h1 : a.1 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
    have h2 : a.2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2]
    exact Prod.ext h1 h2
  unfold dot at hab
  set l := (a.1 * b.2 - a.2 * b.1) / (a.1 ^ 2 + a.2 ^ 2) with hl
  have e1 : b.1 = l * (-a.2) := by
    rw [hl]; field_simp; linear_combination a.1 * hab
  have e2 : b.2 = l * a.1 := by
    rw [hl]; field_simp; linear_combination a.2 * hab
  refine ⟨l, fun h0 => hb ?_, fun x => ?_⟩
  · rw [h0] at e1 e2; exact Prod.ext (by simpa using e1) (by simpa using e2)
  · simp only [dot, J]; rw [e1, e2]; ring

/-- The case where the two sectors of size `k` lie on the same side of the first line. -/
lemma reduce_core {P : Finset (ℝ × ℝ)} {k : ℕ} {u v : ℝ × ℝ} {c₁ c₂ : ℝ}
    {σ : ℝ × ℝ → Bool × Bool} (hu : u ≠ 0) (hv : v ≠ 0) (huv : dot u v = 0)
    (hσ : ∀ x ∈ P, (c₁ < dot u x → (σ x).1 = true) ∧ (dot u x < c₁ → (σ x).1 = false) ∧
      (c₂ < dot v x → (σ x).2 = true) ∧ (dot v x < c₂ → (σ x).2 = false))
    (s t : Bool × Bool) (hst : s ≠ t) (h1 : s.1 = t.1)
    (hs : (P.filter (fun x => σ x = s)).card = k) (ht : (P.filter (fun x => σ x = t)).card = k)
    (hr : ∀ r : Bool × Bool, r ≠ s → r ≠ t → (P.filter (fun x => σ x = r)).card = P.card / 2 - k) :
    ∃ a : ℝ × ℝ, a ≠ 0 ∧ ∃ A B : Finset (ℝ × ℝ), IsTop P a A ∧ IsTop P (J a) B ∧
      A.card = 2 * k ∧ B.card = P.card / 2 ∧ (A ∩ B).card = k := by
  obtain ⟨β, γ⟩ := s
  obtain ⟨β', γ'⟩ := t
  simp only at h1
  subst h1
  have hγ : γ' = !γ := by
    cases γ <;> cases γ' <;> simp_all
  subst hγ
  set m := P.card / 2
  -- the four sectors
  let S : Bool × Bool → Finset (ℝ × ℝ) := fun r => P.filter (fun x => σ x = r)
  have hfst : ∀ b : Bool, P.filter (fun x => (σ x).1 = b) = S (b, γ) ∪ S (b, !γ) := by
    intro b; ext x
    simp only [S, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      cases h2 : (σ x).2 <;> cases γ <;>
        simp_all [Prod.ext_iff]
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, by rw [h]⟩
  have hsnd : ∀ b : Bool, P.filter (fun x => (σ x).2 = b) = S (β, b) ∪ S (!β, b) := by
    intro b; ext x
    simp only [S, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      cases h2 : (σ x).1 <;> cases β <;>
        simp_all [Prod.ext_iff]
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, by rw [h]⟩
  have hdisj : ∀ r r' : Bool × Bool, r ≠ r' → Disjoint (S r) (S r') := by
    intro r r' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [S, Finset.mem_filter] at hx hx'
    exact hne (hx.2.symm.trans hx'.2)
  have hne1 : ((β, γ) : Bool × Bool) ≠ (β, !γ) := by cases γ <;> simp
  have hne2 : ((β, γ) : Bool × Bool) ≠ (!β, γ) := by cases β <;> simp
  have hne3 : ((β, !γ) : Bool × Bool) ≠ (!β, !γ) := by cases β <;> simp
  have hne4 : ((!β, γ) : Bool × Bool) ≠ (!β, !γ) := by cases γ <;> simp
  have hne5 : ((β, γ) : Bool × Bool) ≠ (!β, !γ) := by cases β <;> simp
  have hne6 : ((β, !γ) : Bool × Bool) ≠ (!β, γ) := by cases β <;> simp
  have c3 : (S (!β, γ)).card = m - k := hr _ (Ne.symm hne2) (Ne.symm hne6)
  have c4 : (S (!β, !γ)).card = m - k := hr _ (Ne.symm hne5) (Ne.symm hne3)
  -- total count
  have htot : P.card = k + k + (m - k) + (m - k) := by
    have e1 := Finset.card_filter_add_card_filter_not (s := P) (fun x => (σ x).1 = β)
    have e2 : P.filter (fun x => ¬ (σ x).1 = β) = P.filter (fun x => (σ x).1 = !β) := by
      apply Finset.filter_congr; intro x _; cases (σ x).1 <;> cases β <;> simp
    rw [e2, hfst, hfst, Finset.card_union_of_disjoint (hdisj _ _ hne1),
      Finset.card_union_of_disjoint (hdisj _ _ hne4)] at e1
    rw [← e1]; simp only [S] at c3 c4 ⊢; rw [hs, ht, c3, c4]; ring
  have hkm : k ≤ m := by
    by_contra hk
    push Not at hk
    have : m - k = 0 := by omega
    rw [this] at htot
    omega
  have hP2 : P.card = 2 * m := by omega
  -- the two top sets
  set A := P.filter (fun x => (σ x).1 = β) with hA
  set B := P.filter (fun x => (σ x).2 = γ) with hB
  have hAc : A.card = 2 * k := by
    rw [hA, hfst, Finset.card_union_of_disjoint (hdisj _ _ hne1)]
    simp only [S]; rw [hs, ht]; ring
  have hBc : B.card = m := by
    rw [hB, hsnd, Finset.card_union_of_disjoint (hdisj _ _ hne2)]
    simp only [S] at c3 ⊢; rw [hs, c3]; omega
  have hABc : (A ∩ B).card = k := by
    rw [← hs]; congr 1; ext x
    simp only [hA, hB, Finset.mem_inter, Finset.mem_filter, Prod.ext_iff]
    tauto
  -- directions
  let a : ℝ × ℝ := if β then u else -u
  let b : ℝ × ℝ := if γ then v else -v
  have ha : a ≠ 0 := by simp only [a]; split <;> simp [hu]
  have hb : b ≠ 0 := by simp only [b]; split <;> simp [hv]
  have hab : dot a b = 0 := by
    simp only [a, b]; split <;> split <;> simp only [dot, Prod.fst_neg, Prod.snd_neg] at huv ⊢ <;>
      linarith
  have hAt : IsTop P a A := by
    refine ⟨Finset.filter_subset _ _, if β then c₁ else -c₁, fun x hx hc => ?_, fun x hx => ?_⟩
    · rw [hA, Finset.mem_filter]; refine ⟨hx, ?_⟩
      have := hσ x hx
      cases β
      · simp only [a, Bool.false_eq_true, ↓reduceIte, dot, Prod.fst_neg, Prod.snd_neg] at hc this ⊢
        exact this.2.1 (by linarith)
      · simp only [a, ↓reduceIte] at hc this ⊢; exact this.1 hc
    · rw [hA, Finset.mem_filter] at hx
      have := hσ x hx.1
      cases β
      · simp only [a, Bool.false_eq_true, ↓reduceIte, dot, Prod.fst_neg, Prod.snd_neg] at hx this ⊢
        by_contra hlt
        have := this.1 (by linarith)
        rw [hx.2] at this; exact absurd this (by simp)
      · simp only [a, ↓reduceIte] at hx this ⊢
        by_contra hlt
        have := this.2.1 (by linarith)
        rw [hx.2] at this; exact absurd this (by simp)
  have hBt : IsTop P b B := by
    refine ⟨Finset.filter_subset _ _, if γ then c₂ else -c₂, fun x hx hc => ?_, fun x hx => ?_⟩
    · rw [hB, Finset.mem_filter]; refine ⟨hx, ?_⟩
      have := hσ x hx
      cases γ
      · simp only [b, Bool.false_eq_true, ↓reduceIte, dot, Prod.fst_neg, Prod.snd_neg] at hc this ⊢
        exact this.2.2.2 (by linarith)
      · simp only [b, ↓reduceIte] at hc this ⊢; exact this.2.2.1 hc
    · rw [hB, Finset.mem_filter] at hx
      have := hσ x hx.1
      cases γ
      · simp only [b, Bool.false_eq_true, ↓reduceIte, dot, Prod.fst_neg, Prod.snd_neg] at hx this ⊢
        by_contra hlt
        have := this.2.2.1 (by linarith)
        rw [hx.2] at this; exact absurd this (by simp)
      · simp only [b, ↓reduceIte] at hx this ⊢
        by_contra hlt
        have := this.2.2.2 (by linarith)
        rw [hx.2] at this; exact absurd this (by simp)
  obtain ⟨l, hl0, hl⟩ := perp_eq_smul_J ha hb hab
  refine ⟨a, ha, A, ?_⟩
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · refine ⟨P \ B, hAt, ?_, hAc, ?_, ?_⟩
    · apply isTop_of_scale (l := -l) (b := -b) (by linarith) _ (isTop_compl (b := b) _ hBt)
      · intro x; have := hl x; simp only [dot, Prod.fst_neg, Prod.snd_neg] at this ⊢; linarith
      · intro x; simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
    · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc]; omega
    · have hsub : A ⊆ P := Finset.filter_subset _ _
      have : A ∩ (P \ B) = A \ (A ∩ B) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, fun h => h3 h.2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hsub h1, fun h => h2 ⟨h1, h⟩⟩
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left, hAc, hABc]; omega
  · exact ⟨B, hAt, isTop_of_scale hpos hl hBt, hAc, hBc, hABc⟩

/-- An orthogonal `k`-partition gives two top sets in perpendicular directions. -/
theorem reduce {P : Finset (ℝ × ℝ)} {k : ℕ} (h : HasOrthPartition P k) :
    ∃ a : ℝ × ℝ, a ≠ 0 ∧ ∃ A B : Finset (ℝ × ℝ), IsTop P a A ∧ IsTop P (J a) B ∧
      A.card = 2 * k ∧ B.card = P.card / 2 ∧ (A ∩ B).card = k := by
  obtain ⟨u, v, c₁, c₂, σ, hu, hv, huv, hσ, s, t, ⟨hst, hadj⟩, hs, ht, hr⟩ := h
  rcases hadj with h1 | h2
  · exact reduce_core hu hv huv hσ s t hst h1 hs ht hr
  · have hvu : dot v u = 0 := by simp only [dot] at huv ⊢; linarith
    refine reduce_core (σ := fun x => (σ x).swap) (c₁ := c₂) (c₂ := c₁) hv hu hvu
      (fun x hx => ?_) s.swap t.swap ?_ h2 ?_ ?_ ?_
    · have := hσ x hx; exact ⟨this.2.2.1, this.2.2.2, this.1, this.2.1⟩
    · intro h; exact hst (by simpa using congrArg Prod.swap h)
    · rw [← hs]; congr 1; ext x; simp [Prod.swap_eq_iff_eq_swap]
    · rw [← ht]; congr 1; ext x; simp [Prod.swap_eq_iff_eq_swap]
    · intro r hr1 hr2
      have := hr r.swap (fun h => hr1 (by rw [← h]; simp)) (fun h => hr2 (by rw [← h]; simp))
      rw [← this]; congr 1; ext x; simp [Prod.swap_eq_iff_eq_swap]

end OrthPartition
