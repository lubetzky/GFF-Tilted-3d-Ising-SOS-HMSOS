-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ReconstructionGeometry

/-!
# Surface assembly and recovery of spins

The assembly argument in the proof of Theorem 2.7 [`thm:reconstruction`], propagates relative
face displacements along the connected surface and then uses the occupied lower end.
The face correspondence is recovered from the corner orders and is independent of
the chosen corner representation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- An actual face of the disagreement surface, represented by its positive coordinate
bond (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
abbrev DisagreementFace (σ : Cube → Bool) := {b : Bond // b ∈ disagreementBonds σ}

/-- Twice the vertical coordinate of the center of a face. A vertical bond gives a
horizontal face at height `z+1`; the other bonds give vertical faces centered at
height `z+1/2` (§2.2 [`sec:enumeration`]). -/
def faceCenterHeight (b : Bond) : ℤ :=
  2 * b.1.2.2 + if b.2 = 2 then 2 else 1

/-- The geometric data required to assemble two surfaces: a bijection of their faces
preserving horizontal location and orientation, and the relative center height along
each shared edge (the proof of Theorem 2.7 [`thm:reconstruction`]). This structure is a proof
ingredient, not an additional admissibility hypothesis or a decorated diagram. -/
structure SurfaceMatching (σ τ : Cube → Bool) where
  faceEquiv : DisagreementFace σ ≃ DisagreementFace τ
  horizontal : ∀ f, ((faceEquiv f).1.1.1, (faceEquiv f).1.1.2.1) =
    (f.1.1.1, f.1.1.2.1)
  direction : ∀ f, (faceEquiv f).1.2 = f.1.2
  displacement : ∀ f g, TiltedIsing.PlaquetteAdj f.1 g.1 →
    faceCenterHeight (faceEquiv g).1 - faceCenterHeight (faceEquiv f).1 =
      faceCenterHeight g.1 - faceCenterHeight f.1

/-- A face represented as a valid occurrence at one of its corners (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
structure FaceRepresentation (σ : Cube → Bool) (f : DisagreementFace σ) where
  corner : Square
  letter : DecoratedLetter
  level : decoratedLetterLevels σ corner letter
  bond_eq : cornerFaceBond corner letter level = f.val

/-- Choose a corner where an actual face is visible. The resulting matching is
independent of this choice. -/
noncomputable def faceRepresentation (σ : Cube → Bool) (f : DisagreementFace σ) :
    FaceRepresentation σ f := by
  have hx : Nonempty (FaceRepresentation σ f) := by
    obtain ⟨v, a, z, he⟩ := exists_cornerFaceOccurrence σ f.val f.property
    exact ⟨⟨v, a, z, he⟩⟩
  exact Classical.choice hx

/-- Match a face using the corner order at any chosen incident corner. -/
noncomputable def surfaceFaceImage (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : ∀ v, decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (f : DisagreementFace σ) : DisagreementFace τ :=
  let r := faceRepresentation σ f
  let z := cornerLetterImage σ τ hσ hτ r.corner (h r.corner) r.letter r.level
  ⟨cornerFaceBond r.corner r.letter z,
    cornerFaceBond_mem τ r.corner r.letter z z.property⟩

/-- The face map agrees with the occurrence correspondence at every incident corner. -/
theorem surfaceFaceImage_local (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : ∀ v, decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (f : DisagreementFace σ) (v : Square) (a : DecoratedLetter)
    (z : decoratedLetterLevels σ v a) (he : cornerFaceBond v a z = f.val) :
    (surfaceFaceImage σ τ hσ hτ h f).val =
      cornerFaceBond v a (cornerLetterImage σ τ hσ hτ v (h v) a z) := by
  let r := faceRepresentation σ f
  exact cornerFaceBond_image_eq σ τ hσ hτ r.corner v (h r.corner) (h v)
    r.letter a r.level z (r.bond_eq.trans he.symm)

/-- Comparing the orders in reverse gives the inverse face map. -/
theorem surfaceFaceImage_reverse (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : ∀ v, decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (f : DisagreementFace σ) :
    surfaceFaceImage τ σ hτ hσ (fun v => (h v).symm)
      (surfaceFaceImage σ τ hσ hτ h f) = f := by
  let r := faceRepresentation σ f
  let z := cornerLetterImage σ τ hσ hτ r.corner (h r.corner) r.letter r.level
  apply Subtype.ext
  have he : cornerFaceBond r.corner r.letter z =
      (surfaceFaceImage σ τ hσ hτ h f).val := rfl
  rw [surfaceFaceImage_local τ σ hτ hσ (fun v => (h v).symm) _
    r.corner r.letter z he, cornerLetterImage_reverse]
  exact r.bond_eq

/-- Equal corner orders give a bijection of all surface faces, before propagating heights. -/
noncomputable def surfaceFaceEquiv (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : ∀ v, decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v) :
    DisagreementFace σ ≃ DisagreementFace τ where
  toFun := surfaceFaceImage σ τ hσ hτ h
  invFun := surfaceFaceImage τ σ hτ hσ (fun v => (h v).symm)
  left_inv := surfaceFaceImage_reverse σ τ hσ hτ h
  right_inv := surfaceFaceImage_reverse τ σ hτ hσ (fun v => (h v).symm)

/-- The face bijection preserves its horizontal location. -/
theorem surfaceFaceEquiv_horizontal (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : ∀ v, decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (f : DisagreementFace σ) :
    (((surfaceFaceEquiv σ τ hσ hτ h f).val.1.1),
      ((surfaceFaceEquiv σ τ hσ hτ h f).val.1.2.1)) =
        (f.val.1.1, f.val.1.2.1) := by
  let r := faceRepresentation σ f
  rw [← r.bond_eq]
  rfl

/-- The face bijection preserves its normal direction. -/
theorem surfaceFaceEquiv_direction (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : ∀ v, decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (f : DisagreementFace σ) :
    (surfaceFaceEquiv σ τ hσ hτ h f).val.2 = f.val.2 := by
  let r := faceRepresentation σ f
  rw [← r.bond_eq]
  rfl

/-- The physical doubled center height agrees with the corner rank. -/
theorem faceCenterHeight_cornerFaceBond (v : Square) (a : DecoratedLetter) (z : ℤ) :
    faceCenterHeight (cornerFaceBond v a z) = decoratedRank a z := by
  cases a with
  | dot i => simp [faceCenterHeight, cornerFaceBond, cornerLetterLocation, decoratedRank]; omega
  | arrow i d => fin_cases i <;>
      simp [faceCenterHeight, cornerFaceBond, cornerLetterLocation, decoratedRank]

/-- Local incidence recovery gives displacement preservation for actual adjacent faces. -/
theorem surfaceFaceEquiv_displacement (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : ∀ v, decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v)
    (f g : DisagreementFace σ) (hadj : TiltedIsing.PlaquetteAdj f.val g.val) :
    faceCenterHeight (surfaceFaceEquiv σ τ hσ hτ h g).val -
      faceCenterHeight (surfaceFaceEquiv σ τ hσ hτ h f).val =
        faceCenterHeight g.val - faceCenterHeight f.val := by
  obtain ⟨v, a, b, z, t, he, he', ha⟩ :=
    plaquetteAdj_cornerOccurrences σ f.val g.val f.property g.property hadj
  have hd := cornerRankOrderIso_adjacent_displacement σ τ hσ hτ v (h v)
    (cornerLetterRank σ hσ v a z) (cornerLetterRank σ hσ v b t) a b
    ((mem_decoratedBlockAt_iff σ hσ v a _).2 ⟨z, z.property, rfl⟩)
    ((mem_decoratedBlockAt_iff σ hσ v b _).2 ⟨t, t.property, rfl⟩) ha
  change faceCenterHeight (surfaceFaceImage σ τ hσ hτ h g).val -
    faceCenterHeight (surfaceFaceImage σ τ hσ hτ h f).val = _
  rw [surfaceFaceImage_local σ τ hσ hτ h g v b t he',
    surfaceFaceImage_local σ τ hσ hτ h f v a z he,
    ← he, ← he', faceCenterHeight_cornerFaceBond, faceCenterHeight_cornerFaceBond,
    faceCenterHeight_cornerFaceBond, faceCenterHeight_cornerFaceBond,
    cornerLetterImage_rank, cornerLetterImage_rank]
  exact hd

/-- Equality of decorated diagrams gives equality of their orders at every corner. -/
theorem decorated_cornerOrder_eq (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : toDecoratedDotArrow σ hσ = toDecoratedDotArrow τ hτ) (v : Square) :
    decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v :=
  congrArg (fun D : DecoratedDotArrow => D.cornerOrder v) h

/-- The face matching recovered from the decoration (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
noncomputable def decoratedSurfaceMatching (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : toDecoratedDotArrow σ hσ = toDecoratedDotArrow τ hτ) : SurfaceMatching σ τ where
  faceEquiv := surfaceFaceEquiv σ τ hσ hτ (decorated_cornerOrder_eq σ τ hσ hτ h)
  horizontal := surfaceFaceEquiv_horizontal σ τ hσ hτ (decorated_cornerOrder_eq σ τ hσ hτ h)
  direction := surfaceFaceEquiv_direction σ τ hσ hτ (decorated_cornerOrder_eq σ τ hσ hτ h)
  displacement := surfaceFaceEquiv_displacement σ τ hσ hτ (decorated_cornerOrder_eq σ τ hσ hτ h)

/-- A binary column is determined by its transition levels and its occupied lower end
(the proof of Theorem 2.7 [`thm:reconstruction`]). Only the lower-end half of `HasEnds` is needed. -/
theorem column_eq_of_transitions (ω η : ℤ → Bool)
    (hω : ∃ L : ℤ, ∀ z < L, ω z = true)
    (hη : ∃ L : ℤ, ∀ z < L, η z = true)
    (htrans : ∀ z, (ω z ≠ ω (z + 1)) ↔ (η z ≠ η (z + 1))) : ω = η := by
  obtain ⟨Lω, hLω⟩ := hω
  obtain ⟨Lη, hLη⟩ := hη
  let L := min Lω Lη - 1
  have hLω' : ω L = true := hLω L (by dsimp [L]; omega)
  have hLη' : η L = true := hLη L (by dsimp [L]; omega)
  funext z
  by_cases hz : z < L
  · rw [hLω z (by dsimp [L] at hz; omega), hLη z (by dsimp [L] at hz; omega)]
  · have hbase : ω L = η L := hLω'.trans hLη'.symm
    exact Int.leInduction (m := L) (motive := fun n _ => ω n = η n) hbase
      (fun n _ ih => by
        have ht := htrans n
        cases h₁ : ω n <;> cases h₂ : η n <;>
          cases h₃ : ω (n + 1) <;> cases h₄ : η (n + 1) <;>
          simp_all) z (by omega)

/-- Translated horizontal face levels, together with the occupied lower ends, recover
the translated spins (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem spin_eq_shift_of_dotLevels (σ τ : Cube → Bool)
    (hσ : HasVerticalEnds σ) (hτ : HasVerticalEnds τ) (t : ℤ)
    (hdot : ∀ x z, z ∈ dotLevels τ x ↔ z + t ∈ dotLevels σ x) :
    ∀ c, τ c = σ (c.1, c.2.1, c.2.2 + t) := by
  intro c
  have h := column_eq_of_transitions (column τ (c.1, c.2.1))
    (fun z => column σ (c.1, c.2.1) (z + t)) (hτ _).1
    (by
      obtain ⟨L, hL⟩ := (hσ (c.1, c.2.1)).1
      exact ⟨L - t, fun z hz => hL (z + t) (by omega)⟩)
    (by
      intro z
      simpa only [dotLevels, Set.mem_ofPred_eq, show z + 1 + t = z + t + 1 by omega]
        using hdot (c.1, c.2.1) z)
  exact congrFun h c.2.2

/-- Every column with the prescribed ends has a horizontal surface face. -/
theorem exists_dotLevel_of_hasEnds (σ : Cube → Bool) (x : Square)
    (h : HasEnds (column σ x)) : ∃ z, z ∈ dotLevels σ x := by
  by_contra hn
  push Not at hn
  have heq := column_eq_of_transitions (column σ x) (fun _ => true) h.1
    ⟨0, by simp⟩ (by
      intro z
      have hz := hn z
      simp only [dotLevels, Set.mem_ofPred_eq, not_not] at hz
      simp [hz])
  obtain ⟨R, hR⟩ := h.2
  have hfalse := hR R le_rfl
  have htrue := congrFun heq R
  rw [htrue] at hfalse
  cases hfalse

private theorem vertical_bond_mem (σ : Cube → Bool) (x : Square) (z : ℤ) :
    ((x.1, x.2, z), (2 : Fin 3)) ∈ disagreementBonds σ ↔ z ∈ dotLevels σ x := by
  simp [disagreementBonds, dotLevels, column, fiber, setCubeCoord,
    TiltedIsing.unitVec, Prod.add_def]

/-- Along a connected surface a displacement-preserving matching has one common
vertical shift. This is the propagation step in the proof of Theorem 2.7 [`thm:reconstruction`]. -/
theorem face_shift_of_surfaceMatching (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (M : SurfaceMatching σ τ)
    (f₀ : DisagreementFace σ) :
    ∀ f : DisagreementFace σ,
      (M.faceEquiv f).1.1.2.2 - f.1.1.2.2 =
        (M.faceEquiv f₀).1.1.2.2 - f₀.1.1.2.2 := by
  intro f
  have path := hσ.2.2.2 f₀.property f.property
  have along : ∀ (b : Bond),
      Relation.ReflTransGen
        (fun a a' => a ∈ disagreementBonds σ ∧ a' ∈ disagreementBonds σ ∧
          TiltedIsing.PlaquetteAdj a a') f₀.1 b →
      ∀ hb : b ∈ disagreementBonds σ,
        (M.faceEquiv ⟨b, hb⟩).1.1.2.2 - b.1.2.2 =
          (M.faceEquiv f₀).1.1.2.2 - f₀.1.1.2.2 := by
    intro b p
    induction p with
    | refl => intro _; rfl
    | @tail b c p hbc ih =>
      intro hc
      have hp := ih hbc.1
      have hd := M.displacement ⟨b, hbc.1⟩ ⟨c, hc⟩ hbc.2.2
      have hbdir := M.direction ⟨b, hbc.1⟩
      have hcdir := M.direction ⟨c, hc⟩
      simp only [faceCenterHeight, hbdir, hcdir] at hd
      omega
  exact along f.1 path f.property

/-- A displacement-preserving surface matching supplies translated dot levels. The
inverse matching ensures that this is equality of surfaces rather than inclusion. -/
theorem dotLevels_shift_of_surfaceMatching (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (M : SurfaceMatching σ τ)
    (f₀ : DisagreementFace σ) :
    let t := f₀.1.1.2.2 - (M.faceEquiv f₀).1.1.2.2
    ∀ x z, z ∈ dotLevels τ x ↔ z + t ∈ dotLevels σ x := by
  dsimp only
  intro x z
  constructor
  · intro hz
    let g : DisagreementFace τ := ⟨((x.1, x.2, z), 2),
      (vertical_bond_mem τ x z).2 hz⟩
    let f := M.faceEquiv.symm g
    have hmap : M.faceEquiv f = g := M.faceEquiv.apply_symm_apply g
    have hxy := M.horizontal f
    have hdir := M.direction f
    have hheight := face_shift_of_surfaceMatching σ τ hσ M f₀ f
    rw [hmap] at hxy hdir hheight
    have hb : f.1 = ((x.1, x.2,
        z + (f₀.1.1.2.2 - (M.faceEquiv f₀).1.1.2.2)), 2) := by
      apply Prod.ext
      · apply Prod.ext
        · exact (congrArg Prod.fst hxy).symm
        · apply Prod.ext
          · exact (congrArg Prod.snd hxy).symm
          · change f.1.1.2.2 = z + _
            change z - f.1.1.2.2 = _ at hheight
            omega
      · exact hdir.symm
    apply (vertical_bond_mem σ x _).1
    rw [← hb]
    exact f.property
  · intro hz
    let f : DisagreementFace σ := ⟨((x.1, x.2,
      z + (f₀.1.1.2.2 - (M.faceEquiv f₀).1.1.2.2)), 2),
      (vertical_bond_mem σ x _).2 hz⟩
    have hxy := M.horizontal f
    have hdir := M.direction f
    have hheight := face_shift_of_surfaceMatching σ τ hσ M f₀ f
    have hb : (M.faceEquiv f).1 = ((x.1, x.2, z), 2) := by
      apply Prod.ext
      · apply Prod.ext
        · change (M.faceEquiv f).1.1.1 = x.1
          exact congrArg Prod.fst hxy
        · apply Prod.ext
          · exact congrArg Prod.snd hxy
          · change (M.faceEquiv f).1.1.2.2 = z
            change (M.faceEquiv f).1.1.2.2 -
              (z + (f₀.1.1.2.2 - (M.faceEquiv f₀).1.1.2.2)) = _ at hheight
            omega
      · exact hdir
    apply (vertical_bond_mem τ x z).1
    rw [← hb]
    exact (M.faceEquiv f).property

/-- Conditional assembly: a surface matching with the local geometric properties
recovers the spins up to translation (the proof of Theorem 2.7 [`thm:reconstruction`]).
Constructing this matching from equal decorations is a separate proof ingredient. -/
theorem reconstruction_of_surfaceMatching (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (M : SurfaceMatching σ τ) :
    ∃ t : ℤ, ∀ c, τ c = σ (c.1, c.2.1, c.2.2 + t) := by
  obtain ⟨z, hz⟩ := exists_dotLevel_of_hasEnds σ (0, 0) (hσ.1 _)
  let f₀ : DisagreementFace σ := ⟨((0, 0, z), 2),
    (vertical_bond_mem σ (0, 0) z).2 hz⟩
  exact ⟨f₀.1.1.2.2 - (M.faceEquiv f₀).1.1.2.2,
    spin_eq_shift_of_dotLevels σ τ hσ.1 hτ.1 _
      (dotLevels_shift_of_surfaceMatching σ τ hσ M f₀)⟩

/-- Conditional anchored assembly: if one pair of corresponding face centers agrees,
the common shift vanishes (Theorem 2.7 [`thm:reconstruction`]; the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem reconstruction_of_surfaceMatching_of_face (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (M : SurfaceMatching σ τ) (f₀ : DisagreementFace σ)
    (hface : faceCenterHeight (M.faceEquiv f₀).1 = faceCenterHeight f₀.1) : τ = σ := by
  have hdir := M.direction f₀
  have hzero : f₀.1.1.2.2 - (M.faceEquiv f₀).1.1.2.2 = 0 := by
    simp only [faceCenterHeight, hdir] at hface
    omega
  have hdots := dotLevels_shift_of_surfaceMatching σ τ hσ M f₀
  dsimp only at hdots
  rw [hzero] at hdots
  have hspin := spin_eq_shift_of_dotLevels σ τ hσ.1 hτ.1 0 hdots
  funext c
  simpa using hspin c

/-- Fixing one face, the equal decorations determine all face heights up to its
common translation, and the occupied lower end determines the spins
(the proof of Theorem 2.7 [`thm:reconstruction`]). Heights here are doubled center heights. -/
theorem reconstruction_global_assembly (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : toDecoratedDotArrow σ hσ = toDecoratedDotArrow τ hτ)
    (f₀ : DisagreementFace σ) :
    ∃ M : SurfaceMatching σ τ,
      let t := f₀.val.1.2.2 - (M.faceEquiv f₀).val.1.2.2
      (∀ f, faceCenterHeight (M.faceEquiv f).val = faceCenterHeight f.val - 2 * t) ∧
      ∀ c, τ c = σ (c.1, c.2.1, c.2.2 + t) := by
  let M := decoratedSurfaceMatching σ τ hσ hτ h
  refine ⟨M, ?_, spin_eq_shift_of_dotLevels σ τ hσ.1 hτ.1 _
    (dotLevels_shift_of_surfaceMatching σ τ hσ M f₀)⟩
  intro f
  have hs := face_shift_of_surfaceMatching σ τ hσ M f₀ f
  have hd := M.direction f
  simp only [faceCenterHeight, hd]
  omega

/-- Admissible interfaces with the same decorated diagram agree modulo one
vertical translation (Theorem 2.7 [`thm:reconstruction`]). -/
theorem reconstruction (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : toDecoratedDotArrow σ hσ = toDecoratedDotArrow τ hτ) :
    ∃ t : ℤ, ∀ c, τ c = σ (c.1, c.2.1, c.2.2 + t) := by
  obtain ⟨z, hz⟩ := exists_dotLevel_of_hasEnds σ (0, 0) (hσ.1 _)
  let f₀ : DisagreementFace σ := ⟨((0, 0, z), 2),
    (vertical_bond_mem σ (0, 0) z).2 hz⟩
  obtain ⟨M, _, hspin⟩ := reconstruction_global_assembly σ τ hσ hτ h f₀
  exact ⟨_, hspin⟩

/-- Specifying the height of one corresponding face removes the translation
ambiguity (Theorem 2.7 [`thm:reconstruction`]; the proof of Theorem 2.7 [`thm:reconstruction`]). The face is
specified by a corner, a local letter, and an occurrence of that letter; its
corresponding occurrence is selected by the increasing corner correspondence. -/
theorem reconstruction_of_face (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ)
    (h : toDecoratedDotArrow σ hσ = toDecoratedDotArrow τ hτ)
    (v : Square) (a : DecoratedLetter) (z : decoratedLetterLevels σ v a)
    (hface : (cornerLetterImage σ τ hσ hτ v
      (decorated_cornerOrder_eq σ τ hσ hτ h v) a z).val = z.val) : τ = σ := by
  let f₀ : DisagreementFace σ := ⟨cornerFaceBond v a z,
    cornerFaceBond_mem σ v a z z.property⟩
  apply reconstruction_of_surfaceMatching_of_face σ τ hσ hτ
    (decoratedSurfaceMatching σ τ hσ hτ h) f₀
  change faceCenterHeight (surfaceFaceImage σ τ hσ hτ
    (decorated_cornerOrder_eq σ τ hσ hτ h) f₀).val = _
  rw [surfaceFaceImage_local σ τ hσ hτ
    (decorated_cornerOrder_eq σ τ hσ hτ h) f₀ v a z rfl]
  rw [hface]

end TiltedIsing.Impl.Tetris
