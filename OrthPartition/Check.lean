module

public import OrthPartition.Lemmas

@[expose] public section

/-!
# A checkable certificate that a point set has no orthogonal `k`-partition

The point set is a list `pts` of `N` distinct integer points. The circle of directions is covered
by a cyclic list of regions: region `r` is the ray of `r.d` together with the open cone between
`r.d` and `r.e`, and `r.e` is the `d` of the next region. For the ray and for the cone, a
certificate (`Cert`) describes the top `2k` points in direction `a` (`T0` plus possibly some tied
points `W`, with pivots `xs`, `ys`) and the top `N / 2` points in direction `J a` (`T0B` plus tied
points `WB`), uniformly for every `a` in the region. Sets of point indices are bit masks.
The checker `regsOK` is evaluated by the kernel; `no_partition_of_check` is its soundness theorem.
-/

namespace OrthPartition

/-- A certificate for one region (a ray or an open cone). -/
structure Cert where
  T0 : ℕ
  W : ℕ
  xs : ℕ
  ys : ℕ
  T0B : ℕ
  WB : ℕ
deriving DecidableEq, Repr, Inhabited

/-- A region: the ray of `d` (certificate `ray`) and the open cone from `d` to `e` (`cone`). -/
structure Reg where
  d : ℤ × ℤ
  e : ℤ × ℤ
  ray : Cert
  cone : Cert
deriving DecidableEq, Repr, Inhabited

/-- `dot (J a) x = dot a (castP (jt v))` for `x = castP v`. -/
def jt (v : ℤ × ℤ) : ℤ × ℤ := (v.2, -v.1)

/-- The per-point condition for point `p` with index `i`, pivots `px`, `py`. -/
def ptOK (gs : List (ℤ × ℤ)) (c : Cert) (px py : ℤ × ℤ) (p : ℤ × ℤ) (i : ℕ) : Bool :=
  (if c.T0.testBit i then nonnegZ gs (p - px)
   else if c.W.testBit i then posZ gs (px - p) && posZ gs (p - py)
   else nonnegZ gs (py - p)) &&
  (if c.T0B.testBit i then posZ gs (jt p)
   else if c.WB.testBit i then nonnegZ gs (jt p) && nonnegZ gs (-jt p)
   else posZ gs (-jt p))

/-- Number of indices `< N` satisfying `q`. -/
def cnt (N : ℕ) (q : ℕ → Bool) : ℕ := (List.range N).countP q

/-- The checker for one certificate. -/
def certOK (pts : List (ℤ × ℤ)) (k : ℕ) (gs : List (ℤ × ℤ)) (c : Cert) : Bool :=
  let N := pts.length
  let m := N / 2
  let px := pts.getD c.xs 0
  let py := pts.getD c.ys 0
  let inA := fun i => c.T0.testBit i
  let inW := fun i => !c.T0.testBit i && c.W.testBit i
  let inB := fun i => c.T0B.testBit i
  let inWB := fun i => !c.T0B.testBit i && c.WB.testBit i
  decide (c.xs < N) && decide (c.ys < N) && c.T0.testBit c.xs && !c.T0.testBit c.ys &&
  !c.W.testBit c.ys && posZ gs (px - py) &&
  (pts.zipIdx.all fun q => ptOK gs c px py q.1 q.2) &&
  decide (cnt N inA ≤ 2 * k) && decide (2 * k ≤ cnt N (fun i => inA i || inW i)) &&
  decide (cnt N inB ≤ m) && decide (m ≤ cnt N (fun i => inB i || inWB i)) &&
  (decide (k + 1 + cnt N inA + cnt N (fun i => inW i && !inB i) ≤
      cnt N (fun i => inA i && inB i) + 2 * k) ||
   decide (k + 1 + cnt N inB + cnt N (fun i => inWB i && !inA i) ≤
      cnt N (fun i => inA i && inB i) + m))

/-- The checker for one region. -/
def regOK (pts : List (ℤ × ℤ)) (k : ℕ) (r : Reg) : Bool :=
  decide (0 < crossZ r.d r.e) && certOK pts k [r.d] r.ray && certOK pts k [r.d, r.e] r.cone

/-- Consecutive regions fit together. -/
def consecOK (R : List Reg) : Bool :=
  match R with
  | [] => false
  | r :: rs => (List.zip (r :: rs) (rs ++ [r])).all fun q => q.1.e == q.2.d

/-- The four axis directions occur among the `d`s. -/
def axesOK (R : List Reg) : Bool :=
  R.any (fun r => r.d == (1, 0)) && R.any (fun r => r.d == (-1, 0)) &&
  R.any (fun r => r.d == (0, 1)) && R.any (fun r => r.d == (0, -1))

/-! ### Soundness -/

lemma castP_sub (p q : ℤ × ℤ) : castP (p - q) = castP p - castP q := by
  simp [castP]

lemma castP_neg (p : ℤ × ℤ) : castP (-p) = - castP p := by
  simp [castP]

lemma dot_sub (a x y : ℝ × ℝ) : dot a (x - y) = dot a x - dot a y := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

lemma dot_neg (a x : ℝ × ℝ) : dot a (-x) = - dot a x := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

lemma dot_J (a : ℝ × ℝ) (v : ℤ × ℤ) : dot (J a) (castP v) = dot a (castP (jt v)) := by
  simp only [dot, J, castP, jt]; push_cast; ring

lemma card_filter_fin_eq_cnt (N : ℕ) (q : ℕ → Bool) :
    ((Finset.univ : Finset (Fin N)).filter (fun i => q i.val = true)).card = cnt N q := by
  unfold cnt
  rw [List.countP_eq_length_filter]
  have : ((Finset.univ : Finset (Fin N)).filter (fun i => q i.val = true)).card =
      ((Finset.range N).filter (fun i => q i = true)).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact ⟨i.isLt, hi.2⟩
    · intro i _ j _ h; exact Fin.ext h
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  rw [this, Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range]
  simp

/-- Everything a valid certificate gives for a direction `a` in its region. -/
theorem certOK_sound (pts : List (ℤ × ℤ)) (k : ℕ) (gs : List (ℤ × ℤ)) (c : Cert)
    (hc : certOK pts k gs c = true) (a : ℝ × ℝ) (ha : InCone gs a)
    (A B : Finset (Fin pts.length))
    (hA : ∃ t : ℝ, (∀ i, t < dot a (castP pts[i]) → i ∈ A) ∧ (∀ i ∈ A, t ≤ dot a (castP pts[i])))
    (hB : ∃ t : ℝ, (∀ i, t < dot (J a) (castP pts[i]) → i ∈ B) ∧
      (∀ i ∈ B, t ≤ dot (J a) (castP pts[i])))
    (hAc : A.card = 2 * k) (hBc : B.card = pts.length / 2) : (A ∩ B).card ≠ k := by
  simp only [certOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  obtain ⟨hc, hbound⟩ := hc
  obtain ⟨hc, c4⟩ := hc
  obtain ⟨hc, c3⟩ := hc
  obtain ⟨hc, c2⟩ := hc
  obtain ⟨hc, c1⟩ := hc
  obtain ⟨hc, hpts⟩ := hc
  obtain ⟨hc, hxy⟩ := hc
  obtain ⟨hc, hyW⟩ := hc
  obtain ⟨hc, hyT⟩ := hc
  obtain ⟨hc, hxT⟩ := hc
  obtain ⟨hxN, hyN⟩ := hc
  set px := pts.getD c.xs 0
  set py := pts.getD c.ys 0
  have hpx : px = pts[c.xs] := by simp [px, List.getD_eq_getElem?_getD, hxN]
  have hpy : py = pts[c.ys] := by simp [py, List.getD_eq_getElem?_getD, hyN]
  have hpt : ∀ i : Fin pts.length, ptOK gs c px py pts[i] i.val = true := by
    intro i
    rw [List.all_eq_true] at hpts
    exact hpts (pts[i], i.val) (List.mem_zipIdx_iff_getElem?.2 (by simp))
  let f : Fin pts.length → ℝ := fun i => dot a (castP pts[i])
  let g : Fin pts.length → ℝ := fun i => dot (J a) (castP pts[i])
  have fxs : dot a (castP px) = f ⟨c.xs, hxN⟩ := by simp [f, hpx]
  have fys : dot a (castP py) = f ⟨c.ys, hyN⟩ := by simp [f, hpy]
  have hfxy : f ⟨c.ys, hyN⟩ < f ⟨c.xs, hxN⟩ := by
    have := (ha (px - py)).1 hxy
    rw [castP_sub, dot_sub] at this; linarith
  -- the four point classes
  let T0 : Finset (Fin pts.length) := Finset.univ.filter (fun i => c.T0.testBit i.val = true)
  let W : Finset (Fin pts.length) := Finset.univ.filter
    (fun i => (!c.T0.testBit i.val && c.W.testBit i.val) = true)
  let T0B : Finset (Fin pts.length) := Finset.univ.filter (fun i => c.T0B.testBit i.val = true)
  let WB : Finset (Fin pts.length) := Finset.univ.filter
    (fun i => (!c.T0B.testBit i.val && c.WB.testBit i.val) = true)
  -- facts from the per-point checks
  have pA : ∀ i : Fin pts.length, (c.T0.testBit i.val = true → f ⟨c.xs, hxN⟩ ≤ f i) ∧
      ((!c.T0.testBit i.val && c.W.testBit i.val) = true →
        f i < f ⟨c.xs, hxN⟩ ∧ f ⟨c.ys, hyN⟩ < f i) ∧
      (c.T0.testBit i.val = false → c.W.testBit i.val = false → f i ≤ f ⟨c.ys, hyN⟩) := by
    intro i
    have h := hpt i
    simp only [ptOK, Bool.and_eq_true] at h
    obtain ⟨h1, _⟩ := h
    refine ⟨fun hT => ?_, fun hW => ?_, fun hT hW => ?_⟩
    · rw [if_pos hT] at h1
      have := (ha _).2 h1; rw [castP_sub, dot_sub, fxs] at this; simp only [f]; linarith
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
      rw [if_neg (by simp [hW.1]), if_pos hW.2, Bool.and_eq_true] at h1
      have e1 := (ha _).1 h1.1; have e2 := (ha _).1 h1.2
      rw [castP_sub, dot_sub, fxs] at e1; rw [castP_sub, dot_sub, fys] at e2
      simp only [f]; constructor <;> linarith
    · rw [if_neg (by simp [hT]), if_neg (by simp [hW])] at h1
      have := (ha _).2 h1; rw [castP_sub, dot_sub, fys] at this; simp only [f]; linarith
  have pB : ∀ i : Fin pts.length, (c.T0B.testBit i.val = true → 0 < g i) ∧
      ((!c.T0B.testBit i.val && c.WB.testBit i.val) = true → g i = 0) ∧
      (c.T0B.testBit i.val = false → c.WB.testBit i.val = false → g i < 0) := by
    intro i
    have h := hpt i
    simp only [ptOK, Bool.and_eq_true] at h
    obtain ⟨_, h2⟩ := h
    have hg : g i = dot a (castP (jt pts[i])) := dot_J a _
    refine ⟨fun hT => ?_, fun hW => ?_, fun hT hW => ?_⟩
    · rw [if_pos hT] at h2; rw [hg]; exact (ha _).1 h2
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hW
      rw [if_neg (by simp [hW.1]), if_pos hW.2, Bool.and_eq_true] at h2
      have e1 := (ha _).2 h2.1; have e2 := (ha _).2 h2.2
      rw [castP_neg, dot_neg] at e2; rw [hg]; linarith
    · rw [if_neg (by simp [hT]), if_neg (by simp [hW])] at h2
      have := (ha _).1 h2; rw [castP_neg, dot_neg] at this; rw [hg]; linarith
  -- sandwich A
  have hTA : ∀ x ∈ T0, ∀ y, y ∉ T0 → f y < f x := by
    intro x hx y hy
    simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hx hy
    have hx' := (pA x).1 hx
    by_cases hyW : c.W.testBit y.val = true
    · have := ((pA y).2.1 (by simp [hy, hyW])).1; linarith
    · have := (pA y).2.2 hy (by simpa using hyW); linarith
  have hWA : ∀ w ∈ W, ∀ y, y ∉ T0 → y ∉ W → f y < f w := by
    intro w hw y hy hyW
    simp only [T0, W, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
      Bool.and_eq_true, Bool.not_eq_true'] at hw hy hyW
    have h1 := ((pA w).2.1 (by simp [hw.1, hw.2])).2
    have h2 := (pA y).2.2 hy (by
      by_contra h; simp only [Bool.not_eq_false] at h; exact hyW ⟨hy, h⟩)
    linarith
  have cT0 : T0.card = cnt pts.length (fun i => c.T0.testBit i) := card_filter_fin_eq_cnt pts.length _
  have cTW : (T0 ∪ W).card = cnt pts.length (fun i => c.T0.testBit i || (!c.T0.testBit i && c.W.testBit i)) := by
    rw [← card_filter_fin_eq_cnt]; congr 1; ext i
    simp only [T0, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.or_eq_true]
  obtain ⟨sA1, sA2⟩ := top_sandwich f A T0 W (2 * k) hA hAc hTA hWA (by omega) (by omega)
  -- sandwich B
  have hTB : ∀ x ∈ T0B, ∀ y, y ∉ T0B → g y < g x := by
    intro x hx y hy
    simp only [T0B, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hx hy
    have hx' := (pB x).1 hx
    by_cases hyW : c.WB.testBit y.val = true
    · have := (pB y).2.1 (by simp [hy, hyW]); linarith
    · have := (pB y).2.2 hy (by simpa using hyW); linarith
  have hWB : ∀ w ∈ WB, ∀ y, y ∉ T0B → y ∉ WB → g y < g w := by
    intro w hw y hy hyW
    simp only [T0B, WB, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
      Bool.and_eq_true, Bool.not_eq_true'] at hw hy hyW
    have h1 := (pB w).2.1 (by simp [hw.1, hw.2])
    have h2 := (pB y).2.2 hy (by
      by_contra h; simp only [Bool.not_eq_false] at h; exact hyW ⟨hy, h⟩)
    linarith
  have cT0B : T0B.card = cnt pts.length (fun i => c.T0B.testBit i) := card_filter_fin_eq_cnt pts.length _
  have cTWB : (T0B ∪ WB).card =
      cnt pts.length (fun i => c.T0B.testBit i || (!c.T0B.testBit i && c.WB.testBit i)) := by
    rw [← card_filter_fin_eq_cnt]; congr 1; ext i
    simp only [T0B, WB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.or_eq_true]
  obtain ⟨sB1, sB2⟩ := top_sandwich g B T0B WB (pts.length / 2) hB hBc hTB hWB (by omega) (by omega)
  -- the bound
  have cI : (T0 ∩ T0B).card = cnt pts.length (fun i => c.T0.testBit i && c.T0B.testBit i) := by
    rw [← card_filter_fin_eq_cnt]; congr 1; ext i
    simp only [T0, T0B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true]
  have cWA : (W \ T0B).card =
      cnt pts.length (fun i => (!c.T0.testBit i && c.W.testBit i) && !c.T0B.testBit i) := by
    rw [← card_filter_fin_eq_cnt]; congr 1; ext i
    simp only [W, T0B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c.T0.testBit i <;> cases c.W.testBit i <;> cases c.T0B.testBit i <;> simp
  have cWB : (WB \ T0).card =
      cnt pts.length (fun i => (!c.T0B.testBit i && c.WB.testBit i) && !c.T0.testBit i) := by
    rw [← card_filter_fin_eq_cnt]; congr 1; ext i
    simp only [WB, T0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c.T0B.testBit i <;> cases c.WB.testBit i <;> cases c.T0.testBit i <;> simp
  have b1 := inter_lb A B T0 W T0B sA2 sB1
  have b2 := inter_lb B A T0B WB T0 sB2 sA1
  rw [Finset.inter_comm B A, Finset.inter_comm T0B T0] at b2
  intro hk
  rcases hbound with h | h <;> omega

/-- Cyclic lists: a property that holds somewhere and fails somewhere switches off somewhere. -/
lemma cyclic_switch (L : ℕ) (P : ℕ → Prop) {j j' : ℕ} (hj : j < L) (hj' : j' < L) (h1 : P j)
    (h2 : ¬ P j') : ∃ i < L, P i ∧ ¬ P ((i + 1) % L) := by
  by_contra H
  push Not at H
  have key : ∀ n, P ((j + n) % L) := by
    intro n
    induction n with
    | zero => simpa [Nat.mod_eq_of_lt hj] using h1
    | succ n ih =>
      have := H _ (Nat.mod_lt _ (by omega)) ih
      rwa [Nat.mod_add_mod, Nat.add_assoc] at this
  have := key (j' + L - j)
  rw [show j + (j' + L - j) = j' + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj'] at this
  exact h2 this

/-- Every direction `a ≠ 0` lies on the ray or in the open cone of some region. -/
theorem cover (R : List Reg) (hcons : consecOK R = true) (hax : axesOK R = true)
    (hcross : ∀ r ∈ R, 0 < crossZ r.d r.e) (a : ℝ × ℝ) (ha : a ≠ 0) :
    ∃ r ∈ R, InCone [r.d] a ∨ InCone [r.d, r.e] a := by
  cases R with
  | nil => simp [consecOK] at hcons
  | cons r0 rs =>
  set R := r0 :: rs with hR
  set L := R.length
  have hL : 0 < L := by simp [L, R]
  -- consecutive
  have hnext : ∀ i (hi : i < L), (R[i]'hi).e = (R[(i + 1) % L]'(Nat.mod_lt _ hL)).d := by
    intro i hi
    simp only [consecOK] at hcons
    rw [List.all_eq_true] at hcons
    have hz : i < (List.zip R (rs ++ [r0])).length := by simp [L, R] at hi ⊢; omega
    have := hcons _ (List.getElem_mem hz)
    simp only [List.getElem_zip, beq_iff_eq] at this
    rw [this]
    congr 1
    have hiL : i < rs.length + 1 := by simpa [L, R] using hi
    by_cases hi' : i < rs.length
    · have e : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt (by simp [L, R]; omega)
      simp only [e, R, List.getElem_cons_succ]
      rw [List.getElem_append_left hi']
    · have hi2 : i = rs.length := by omega
      have e : (i + 1) % L = 0 := by simp [L, R, hi2]
      simp only [e, R, List.getElem_cons_zero]
      rw [List.getElem_append_right (by omega)]
      simp [hi2]
  -- a direction on each side
  let F : ℕ → Prop := fun i => ∃ h : i < L, 0 ≤ ((R[i]'h).d.1 : ℝ) * a.2 - (R[i]'h).d.2 * a.1
  have hside : ∃ j < L, F j ∧ ∃ j' < L, ¬ F j' := by
    simp only [axesOK, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hax
    obtain ⟨⟨⟨⟨r1, hr1, e1⟩, ⟨r2, hr2, e2⟩⟩, ⟨r3, hr3, e3⟩⟩, ⟨r4, hr4, e4⟩⟩ := hax
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hr1
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hr2
    obtain ⟨i3, hi3, rfl⟩ := List.getElem_of_mem hr3
    obtain ⟨i4, hi4, rfl⟩ := List.getElem_of_mem hr4
    by_cases h2 : a.2 = 0
    · have h1 : a.1 ≠ 0 := fun h => ha (Prod.ext h h2)
      rcases lt_or_gt_of_ne h1 with h | h
      · refine ⟨i3, hi3, ⟨hi3, by rw [e3]; simp; linarith⟩, i4, hi4, ?_⟩
        rintro ⟨_, hh⟩; rw [e4] at hh; simp at hh; linarith
      · refine ⟨i4, hi4, ⟨hi4, by rw [e4]; simp; linarith⟩, i3, hi3, ?_⟩
        rintro ⟨_, hh⟩; rw [e3] at hh; simp at hh; linarith
    · rcases lt_or_gt_of_ne h2 with h | h
      · refine ⟨i2, hi2, ⟨hi2, by rw [e2]; simp; linarith⟩, i1, hi1, ?_⟩
        rintro ⟨_, hh⟩; rw [e1] at hh; simp at hh; linarith
      · refine ⟨i1, hi1, ⟨hi1, by rw [e1]; simp; linarith⟩, i2, hi2, ?_⟩
        rintro ⟨_, hh⟩; rw [e2] at hh; simp at hh; linarith
  obtain ⟨j, hj, hFj, j', hj', hFj'⟩ := hside
  obtain ⟨i, hi, ⟨_, hFi⟩, hFi'⟩ := cyclic_switch L F hj hj' hFj hFj'
  have hi1 : (i + 1) % L < L := Nat.mod_lt _ hL
  have hneg : ((R[(i + 1) % L]'hi1).d.1 : ℝ) * a.2 - (R[(i + 1) % L]'hi1).d.2 * a.1 < 0 := by
    by_contra h; push Not at h; exact hFi' ⟨hi1, h⟩
  rw [← hnext i hi] at hneg
  have hc := hcross _ (List.getElem_mem hi)
  refine ⟨R[i], List.getElem_mem hi, ?_⟩
  rcases mem_cone_of_cross _ _ a hc hFi (by linarith) with ⟨l, hl, rfl⟩ | ⟨l, μ, hl, hμ, rfl⟩
  · exact Or.inl (inCone_ray _ hl)
  · exact Or.inr (inCone_cone _ _ hl hμ)

end OrthPartition
