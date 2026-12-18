-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ReconstructionCorner

/-!
# Compatibility of the corner correspondences

The assembly in the proof of Theorem 2.7 [`thm:reconstruction`], uses the same face at
each corner where it is visible. Restricting the corner correspondence to
one letter gives the unique increasing bijection of its occurrence levels.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The rank coordinate of a fixed local letter is strictly increasing. -/
theorem decoratedRank_strictMono (a : DecoratedLetter) : StrictMono (decoratedRank a) := by
  intro x y h
  cases a <;> simp only [decoratedRank] <;> omega

/-- Regard an occurrence of a letter as an occupied corner rank
(the proof of Theorem 2.7 [`thm:reconstruction`]). -/
def cornerLetterRank (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (a : DecoratedLetter) (z : decoratedLetterLevels σ v a) :
    {r // r ∈ decoratedCornerRanks σ hσ v} :=
  ⟨decoratedRank a z, (mem_decoratedCornerRanks_iff σ hσ v _).2
    ⟨a, z, z.property, rfl⟩⟩

/-- A letter in a source block occurs in its corresponding target block. -/
theorem cornerLetterImage_exists (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (a : DecoratedLetter) (z : decoratedLetterLevels σ v a) :
    ∃ w : decoratedLetterLevels τ v a, decoratedRank a w =
      (cornerRankOrderIso σ τ hσ hτ v h (cornerLetterRank σ hσ v a z)).val := by
  obtain ⟨w, hw, he⟩ := (cornerRankOrderIso_letters σ τ hσ hτ v h
    (cornerLetterRank σ hσ v a z) a).2 ⟨z, z.property, rfl⟩
  exact ⟨⟨w, hw⟩, he⟩

/-- The occurrence matched by the corner order, restricted to one letter. -/
noncomputable def cornerLetterImage (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (a : DecoratedLetter) (z : decoratedLetterLevels σ v a) :
    decoratedLetterLevels τ v a :=
  Classical.choose (cornerLetterImage_exists σ τ hσ hτ v h a z)

/-- The matched letter occurrence lies in the matched corner block. -/
theorem cornerLetterImage_rank (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (a : DecoratedLetter) (z : decoratedLetterLevels σ v a) :
    decoratedRank a (cornerLetterImage σ τ hσ hτ v h a z) =
      (cornerRankOrderIso σ τ hσ hτ v h (cornerLetterRank σ hσ v a z)).val :=
  Classical.choose_spec (cornerLetterImage_exists σ τ hσ hτ v h a z)

/-- Reversing the corner match recovers the source letter occurrence. -/
theorem cornerLetterImage_reverse (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (a : DecoratedLetter) (z : decoratedLetterLevels σ v a) :
    cornerLetterImage τ σ hτ hσ v h.symm a
      (cornerLetterImage σ τ hσ hτ v h a z) = z := by
  apply Subtype.ext
  apply (decoratedRank_strictMono a).injective
  rw [cornerLetterImage_rank, cornerRankOrderIso_reverse σ τ hσ hτ v h]
  have he : cornerLetterRank τ hτ v a (cornerLetterImage σ τ hσ hτ v h a z) =
      cornerRankOrderIso σ τ hσ hτ v h (cornerLetterRank σ hσ v a z) := by
    apply Subtype.ext
    exact cornerLetterImage_rank σ τ hσ hτ v h a z
  rw [he, OrderIso.symm_apply_apply]
  rfl

/-- Restricting the corner order to one letter gives an increasing bijection of
the levels of that letter (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
noncomputable def cornerLetterLevelOrderIso (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (h : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (a : DecoratedLetter) :
    decoratedLetterLevels σ v a ≃o decoratedLetterLevels τ v a where
  toFun := cornerLetterImage σ τ hσ hτ v h a
  invFun := cornerLetterImage τ σ hτ hσ v h.symm a
  left_inv := cornerLetterImage_reverse σ τ hσ hτ v h a
  right_inv := cornerLetterImage_reverse τ σ hτ hσ v h.symm a
  map_rel_iff' := by
    intro x y
    change (cornerLetterImage σ τ hσ hτ v h a x).val ≤
      (cornerLetterImage σ τ hσ hτ v h a y).val ↔ x.val ≤ y.val
    rw [← (decoratedRank_strictMono a).le_iff_le,
      cornerLetterImage_rank, cornerLetterImage_rank]
    change cornerRankOrderIso σ τ hσ hτ v h (cornerLetterRank σ hσ v a x) ≤
      cornerRankOrderIso σ τ hσ hτ v h (cornerLetterRank σ hσ v a y) ↔ _
    rw [OrderIso.le_iff_le]
    exact (decoratedRank_strictMono a).le_iff_le

/-- Finite sets of integer levels have a unique increasing bijection. -/
theorem finite_level_orderIso_unique (S T : Set ℤ) (hS : S.Finite) (hT : T.Finite)
    (e f : S ≃o T) : e = f := by
  classical
  let a : hS.toFinset ≃o S :=
    { toEquiv :=
        { toFun := fun x => ⟨x, hS.mem_toFinset.mp x.property⟩
          invFun := fun x => ⟨x, hS.mem_toFinset.mpr x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  let b : hT.toFinset ≃o T :=
    { toEquiv :=
        { toFun := fun x => ⟨x, hT.mem_toFinset.mp x.property⟩
          invFun := fun x => ⟨x, hT.mem_toFinset.mpr x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have he := finset_int_orderIso_unique _ _ (a.trans (e.trans b.symm))
    (a.trans (f.trans b.symm))
  ext x
  have hx := congrArg (fun k => k (a.symm x)) he
  simp only [OrderIso.trans_apply, OrderIso.apply_symm_apply] at hx
  exact congrArg Subtype.val (b.symm.injective hx)

/-- Corners that see the same letter-level sets match each occurrence identically.
This includes repeated letters and makes the face correspondence independent of
the corner used to read it (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem cornerLetterImage_eq_of_levels_eq (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v w : Square)
    (hv : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (hw : decoratedCornerOrder σ hσ w = decoratedCornerOrder τ hτ w)
    (a b : DecoratedLetter)
    (hlevelsσ : decoratedLetterLevels σ v a = decoratedLetterLevels σ w b)
    (hlevelsτ : decoratedLetterLevels τ v a = decoratedLetterLevels τ w b)
    (z : decoratedLetterLevels σ v a) :
    (cornerLetterImage σ τ hσ hτ v hv a z).val =
      (cornerLetterImage σ τ hσ hτ w hw b
        ⟨z.val, hlevelsσ ▸ z.property⟩).val := by
  let e := cornerLetterLevelOrderIso σ τ hσ hτ v hv a
  let f := (Set.orderIsoOfEq _ _ hlevelsσ).trans
    ((cornerLetterLevelOrderIso σ τ hσ hτ w hw b).trans
      (Set.orderIsoOfEq _ _ hlevelsτ.symm))
  have he := finite_level_orderIso_unique _ _
    (decoratedLetterLevels_finite σ hσ v a)
    (decoratedLetterLevels_finite τ hτ v a) e f
  exact congrArg (fun k => (k z).val) he

/-- Horizontal location and normal direction of a local face (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
def cornerLetterLocation (v : Square) : DecoratedLetter → Square × Fin 3
  | .dot i => (decoratedCornerSquare v i, 2)
  | .arrow i _ =>
      ![((v.1 - 1, v.2), 0), ((v.1, v.2 - 1), 1),
        ((v.1 - 1, v.2 - 1), 1), ((v.1 - 1, v.2 - 1), 0)] i

/-- Positive coordinate bond representing a local face (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
def cornerFaceBond (v : Square) (a : DecoratedLetter) (z : ℤ) : Bond :=
  let l := cornerLetterLocation v a
  ((l.1.1, l.1.2, z), l.2)

/-- The direction bit of an arrow; dots need no direction bit. -/
def cornerLetterBackward : DecoratedLetter → Bool
  | .dot _ => false
  | .arrow _ d => d

/-- Levels of a fixed directed face location, including horizontal faces
(the proof of Theorem 2.7 [`thm:reconstruction`]). The bit specifies the spin at the larger endpoint for arrows. -/
def directedFaceLevels (σ : Cube → Bool) (l : Square × Fin 3) (d : Bool) : Set ℤ :=
  if l.2 = 2 then dotLevels σ l.1 else
    {z | σ (l.1.1, l.1.2, z) = !d ∧
      σ ((l.1.1, l.1.2, z) + TiltedIsing.unitVec l.2) = d}

/-- Local letter levels depend only on their directed physical location. -/
theorem decoratedLetterLevels_eq_directed (σ : Cube → Bool) (v : Square)
    (a : DecoratedLetter) :
    decoratedLetterLevels σ v a =
      directedFaceLevels σ (cornerLetterLocation v a) (cornerLetterBackward a) := by
  cases a with
  | dot i => rfl
  | arrow i d =>
    fin_cases i <;> cases d <;>
      simp [decoratedLetterLevels, directedFaceLevels, cornerLetterLocation,
        cornerLetterBackward, decoratedCornerEdge, cornerEdge, arrowLevels,
        column, fiber, setCubeCoord, TiltedIsing.unitVec, Prod.add_def,
        and_comm]

/-- Local occurrences are actual disagreement faces. -/
theorem cornerFaceBond_mem (σ : Cube → Bool) (v : Square)
    (a : DecoratedLetter) (z : ℤ) (hz : z ∈ decoratedLetterLevels σ v a) :
    cornerFaceBond v a z ∈ disagreementBonds σ := by
  rw [decoratedLetterLevels_eq_directed] at hz
  unfold directedFaceLevels at hz
  split_ifs at hz with hd
  · simpa [cornerFaceBond, disagreementBonds, hd, dotLevels,
      column, fiber, setCubeCoord, TiltedIsing.unitVec, Prod.add_def] using hz
  · change σ _ ≠ σ _
    dsimp [cornerFaceBond]
    rw [hz.1, hz.2]
    cases cornerLetterBackward a <;> simp

/-- The third coordinate of the representing bond is the occurrence level. -/
theorem cornerFaceBond_height (v : Square) (a : DecoratedLetter) (z : ℤ) :
    (cornerFaceBond v a z).1.2.2 = z := rfl

/-- Equal local representations of an actual face have identical level sets at
every interface, so the order matching of the face is independent of its corner. -/
theorem cornerFaceBond_levels_eq (σ : Cube → Bool) (v w : Square)
    (a b : DecoratedLetter) (z t : ℤ)
    (hz : z ∈ decoratedLetterLevels σ v a) (ht : t ∈ decoratedLetterLevels σ w b)
    (he : cornerFaceBond v a z = cornerFaceBond w b t) :
    ∀ η, decoratedLetterLevels η v a = decoratedLetterLevels η w b := by
  have hl : cornerLetterLocation v a = cornerLetterLocation w b := by
    have hh := he
    simp only [cornerFaceBond, Prod.mk.injEq] at hh
    exact Prod.ext (Prod.ext hh.1.1 hh.1.2.1) hh.2
  have hzt : z = t := congrArg (fun x : Bond => x.1.2.2) he
  rw [decoratedLetterLevels_eq_directed] at hz ht
  rw [← hl, ← hzt] at ht
  intro η
  rw [decoratedLetterLevels_eq_directed, decoratedLetterLevels_eq_directed, ← hl]
  unfold directedFaceLevels at hz ht ⊢
  split_ifs at hz ht ⊢ with hd
  · rfl
  · have hb : cornerLetterBackward a = cornerLetterBackward b := by
      have hh := hz.1.symm.trans ht.1
      cases ha : cornerLetterBackward a <;> cases hb : cornerLetterBackward b <;>
        simp_all
    rw [hb]

/-- Equal local representations are matched to the same actual target face. -/
theorem cornerFaceBond_image_eq (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v w : Square)
    (hv : decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (hw : decoratedCornerOrder σ hσ w = decoratedCornerOrder τ hτ w)
    (a b : DecoratedLetter)
    (z : decoratedLetterLevels σ v a) (t : decoratedLetterLevels σ w b)
    (he : cornerFaceBond v a z = cornerFaceBond w b t) :
    cornerFaceBond v a (cornerLetterImage σ τ hσ hτ v hv a z) =
      cornerFaceBond w b (cornerLetterImage σ τ hσ hτ w hw b t) := by
  have hlevels := cornerFaceBond_levels_eq σ v w a b z t z.property t.property he
  have hzt : z.val = t.val := congrArg (fun x : Bond => x.1.2.2) he
  have ht : (⟨z.val, hlevels σ ▸ z.property⟩ : decoratedLetterLevels σ w b) = t :=
    Subtype.ext hzt
  have himage := cornerLetterImage_eq_of_levels_eq σ τ hσ hτ v w hv hw a b
    (hlevels σ) (hlevels τ) z
  rw [ht] at himage
  simp only [cornerFaceBond, Prod.mk.injEq] at he ⊢
  exact ⟨⟨he.1.1, he.1.2.1, himage⟩, he.2⟩

/-- Read the direction of a geometric local face from its actual spins. -/
def actualCornerLetter (σ : Cube → Bool) (v : Square) (a : DecoratedLetter)
    (z : ℤ) : DecoratedLetter :=
  match a with
  | .dot i => .dot i
  | .arrow i _ => .arrow i (!(σ (cornerFaceBond v a z).1))

/-- Reading an arrow direction does not change its geometric face location. -/
theorem actualCornerLetter_location (σ : Cube → Bool) (v : Square)
    (a : DecoratedLetter) (z : ℤ) :
    cornerLetterLocation v (actualCornerLetter σ v a z) = cornerLetterLocation v a := by
  cases a <;> rfl

/-- Reading an arrow direction does not change the representing bond. -/
theorem actualCornerLetter_bond (σ : Cube → Bool) (v : Square)
    (a : DecoratedLetter) (z t : ℤ) :
    cornerFaceBond v (actualCornerLetter σ v a z) t = cornerFaceBond v a t := by
  simp only [cornerFaceBond, actualCornerLetter_location]

/-- A geometric local disagreement face has a valid local letter occurrence. -/
theorem actualCornerLetter_mem (σ : Cube → Bool) (v : Square)
    (a : DecoratedLetter) (z : ℤ) (hz : cornerFaceBond v a z ∈ disagreementBonds σ) :
    z ∈ decoratedLetterLevels σ v (actualCornerLetter σ v a z) := by
  rw [decoratedLetterLevels_eq_directed, actualCornerLetter_location]
  cases a with
  | dot i =>
    simpa [directedFaceLevels, cornerLetterLocation, dotLevels, column, fiber,
      setCubeCoord, cornerFaceBond, disagreementBonds, TiltedIsing.unitVec,
      Prod.add_def] using hz
  | arrow i d =>
    have hi : (cornerLetterLocation v (.arrow i d)).2 ≠ 2 := by
      fin_cases i <;> simp [cornerLetterLocation]
    simp only [directedFaceLevels, hi, ↓reduceIte, actualCornerLetter,
      cornerLetterBackward, Bool.not_not]
    change σ _ ≠ σ _ at hz
    change σ (cornerFaceBond v (.arrow i d) z).1 = _ ∧ _
    constructor
    · rfl
    · cases h₁ : σ (cornerFaceBond v (.arrow i d) z).1 <;>
        cases h₂ : σ ((cornerFaceBond v (.arrow i d) z).1 +
          TiltedIsing.unitVec (cornerLetterLocation v (.arrow i d)).2) <;>
        simp_all [cornerFaceBond]

/-- Every positive coordinate face is visible at a square-grid corner
(the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem exists_cornerFaceBond (b : Bond) :
    ∃ v a z, cornerFaceBond v a z = b := by
  rcases b with ⟨⟨x, y, z⟩, i⟩
  fin_cases i
  · exact ⟨(x + 1, y), .arrow 0 false, z, by simp [cornerFaceBond, cornerLetterLocation]⟩
  · exact ⟨(x, y + 1), .arrow 1 false, z, by simp [cornerFaceBond, cornerLetterLocation]⟩
  · exact ⟨(x, y), .dot 0, z, rfl⟩

/-- Every actual face has a valid local representation. -/
theorem exists_cornerFaceOccurrence (σ : Cube → Bool) (b : Bond)
    (hb : b ∈ disagreementBonds σ) :
    ∃ v a, ∃ z : decoratedLetterLevels σ v a, cornerFaceBond v a z = b := by
  obtain ⟨v, a, z, he⟩ := exists_cornerFaceBond b
  refine ⟨v, actualCornerLetter σ v a z,
    ⟨z, actualCornerLetter_mem σ v a z (he ▸ hb)⟩, ?_⟩
  rw [actualCornerLetter_bond, he]

end TiltedIsing.Impl.Tetris
