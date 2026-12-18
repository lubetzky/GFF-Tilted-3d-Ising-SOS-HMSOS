-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit

/-! # Actual faces of the copied lower-stage collars -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder TiltedIsing.Impl.Ising.ContourTransferRegion

private theorem axisCollar_face_iff_of_columnAgreement
    (i : Fin 3) (ρ ρ' : Cube → Bool) (t : Cube) (V : Set Square)
    (hcols : ∀ z ∈ V, ∀ k, ρ' (axisColumnCube i z k + t) = ρ (axisColumnCube i z k))
    (f : OrientedReferenceFace) :
    f ∈ axisReferenceFootprint i ρ V ↔
      ((f.1.1 + t, f.1.2), f.2) ∈
        axisReferenceFootprint i ρ' {z | z - axisProjection i t ∈ V} := by
  obtain ⟨⟨c, j⟩, tag⟩ := f
  have hspin (x : Cube) (hx : axisPlanePoint i x ∈ V) : ρ' (x + t) = ρ x := by
    have he : axisColumnCube i (axisPlanePoint i x) (cubeCoord x i) = x := by
      fin_cases i <;> rcases x with ⟨x, y, z⟩ <;> rfl
    simpa only [he] using hcols _ hx (cubeCoord x i)
  let u := TiltedIsing.unitVec j
  have hs₀ : axisPlanePoint i (c + t) - axisProjection i t = axisPlanePoint i c := by
    change axisProjection i (c + t) - axisProjection i t = axisProjection i c
    rw [map_add, add_sub_cancel_right]
  have hc₁ : c + t + u = c + u + t := add_right_comm c t u
  have hs₁ : axisPlanePoint i (c + t + u) - axisProjection i t = axisPlanePoint i (c + u) := by
    change axisProjection i (c + t + u) - axisProjection i t = axisProjection i (c + u)
    rw [hc₁, map_add, add_sub_cancel_right]
  change (ρ c ≠ ρ (c + u) ∧ ρ c = tag) ∧ axisPlanePoint i c ∈ V ∧
      axisPlanePoint i (c + u) ∈ V ↔
    (ρ' (c + t) ≠ ρ' (c + t + u) ∧ ρ' (c + t) = tag) ∧
      axisPlanePoint i (c + t) - axisProjection i t ∈ V ∧
      axisPlanePoint i (c + t + u) - axisProjection i t ∈ V
  rw [hs₀, hs₁]
  refine and_congr_left fun h => ?_
  rw [hc₁, hspin _ h.1, hspin _ h.2]

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The diagonal shift gives exact oriented-face membership for the outer
collar and the retained part of the inner collar at every anchored change
of the actual block. Both ends of the wall lie in the translated collar
mask, and the occupied side is preserved (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_lowerCollar_copy_faces
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃ : AuxiliarySectorVerticalActive S₀) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let t := A - D
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let shift (f : OrientedReferenceFace) : OrientedReferenceFace := ((f.1.1 + t, f.1.2), f.2)
    let collar (i : Fin 3) (c : Cube) := nbhd2 {axisPlanePoint i c}
    let collar' (i : Fin 3) (c : Cube) := {z | z - axisProjection i t ∈ collar i c}
    (∀ c, IsWCube W c → T c ≠ φ c → ∀ f,
      f ∈ axisReferenceFootprint 0 φ (collar 0 c) ↔
        shift f ∈ axisReferenceFootprint 0 (matchingSurface N) (collar' 0 c)) ∧
    ∃ T' : Cube → Bool,
      AuxiliaryStageCopySupport N W A D φ T T' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A)) ∧
      ∀ c, IsWCube W c → S c ≠ T c → ∀ f,
        f ∈ axisReferenceFootprint 1 T (collar 1 c) ∩ orientedReferenceFaces φ ↔
          shift f ∈ axisReferenceFootprint 1 T' (collar' 1 c) ∩
            orientedReferenceFaces (matchingSurface N) := by
  intro a b A D t W T S φ shift collar collar'
  obtain ⟨T', _, _, _, _, _, _, hcopy, hTdiff, _, _, _, _, hcols₀, hcols₁⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy_referenceColumns U s B P hP root hM hW N hN h₃ height
  constructor
  · intro c hc hdiff f
    exact axisCollar_face_iff_of_columnAgreement 0 φ (matchingSurface N) t (collar 0 c)
      (hcols₀ c hc hdiff) f
  · refine ⟨T', hTdiff, fun c hc => (hcopy c hc).1, ?_⟩
    intro c hc hdiff f
    have hT := axisCollar_face_iff_of_columnAgreement 1 T T' t (collar 1 c)
      (hcols₁ c hc hdiff) f
    change (f ∈ axisReferenceFootprint 1 T (collar 1 c) ∧ f ∈ orientedReferenceFaces φ) ↔
      (shift f ∈ axisReferenceFootprint 1 T' (collar' 1 c) ∧
        shift f ∈ orientedReferenceFaces (matchingSurface N))
    rw [← hT]
    refine and_congr_right fun hf => ?_
    obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f.1
    have hvW := auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW hc hdiff f hf v hv
    have compare (x : Cube) (hx : MeetsW W x) : φ x = matchingSurface N (x + t) := by
      obtain ⟨j, hj⟩ := hx
      have hA : diagProj A = 0 := by simp [A, diagProj]
      have hmeet : MeetsW W (x + A) := ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
      have h := auxiliaryRootedReference_spin_eq_of_meets (S₀).planeMatching N P hM hN
        root height (x + A) hmeet
      change φ (x + A - A) = matchingSurface N (x + A - D) at h
      rw [add_sub_cancel_right] at h
      simpa only [t, sub_eq_add_neg, add_assoc] using h
    obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
    obtain ⟨k, hk⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
    have h₀ := compare f.1.1 ⟨j, hj ▸ hvW⟩
    have h₁ := compare (f.1.1 + TiltedIsing.unitVec f.1.2) ⟨k, hk ▸ hvW⟩
    change (φ f.1.1 ≠ φ (f.1.1 + TiltedIsing.unitVec f.1.2) ∧ φ f.1.1 = f.2) ↔
      (matchingSurface N (f.1.1 + t) ≠ matchingSurface N (f.1.1 + t + TiltedIsing.unitVec f.1.2) ∧
        matchingSurface N (f.1.1 + t) = f.2)
    rw [h₀, h₁, add_right_comm f.1.1 t]

/-- The old reference dot at a third-stage collar column lies in the
same pattern lift as the sorted dot (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdCollar_referenceDot_in_lift
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (h₃ : AuxiliarySectorVerticalActive S₀) (c : Cube)
    (hc : IsWCube (P.liftComponent root) c)
    (hdiff : B.val.history.interface c ≠ B.val.history.lower.finalSurface c)
    (z : Square) (hz : z ∈ nbhd2 {squareOfCube c}) :
    let φ := auxiliaryReference S₀
    let hφ (w : Square) := charge (axisDefectSupport.axisFiber 2 φ w)
    IsWBond (P.liftComponent root) (axisColumnDot 2 z (hφ z)).1 := by
  intro φ hφ
  let W := P.liftComponent root
  let S := B.val.history.lower.finalSurface
  let h (w : Square) := charge (axisDefectSupport.axisFiber 2 S w)
  have hg : AxisHeightGraph 2 S h := axisHeightGraph_of_antitone 2 S B.val.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr B.val.history.lower.finalPeriodic.2)
  have hgφ : AxisHeightGraph 2 φ hφ :=
    axisHeightGraph_of_antitone 2 φ (auxiliaryReference_isMonotone S₀).2.2
      (auxiliaryReference_hasFiberEnds S₀ 2 h₃.ne')
  let f := axisColumnDot 2 z (h z)
  let g := axisColumnDot 2 z (hφ z)
  have hf : f ∈ axisReferenceFootprint 2 S (nbhd2 {squareOfCube c}) :=
    axisColumnDot_mem 2 S h hg _ z hz
  have hfW := auxiliaryNormalizedBlock_thirdStageCollar_in_lift U s B P root hW hc hdiff f hf
  by_cases he : h z = hφ z
  · simpa only [IsWBond, f, g, he] using hfW
  have hsupport (y : Cube) (hy : S y ≠ φ y) (j : Fin 6) : hexTri y j ∈ P.liftSupport :=
    hW (auxiliaryNormalizedBlock_stageChange_in_window U s B S (Or.inr (Or.inl rfl))
      y hy (hexTri_mem_projection y j))
  have dotStep (k : ℤ) : (axisColumnDot 2 z k).1.1 +
      TiltedIsing.unitVec (axisColumnDot 2 z k).1.2 = axisColumnCube 2 z k := by
    change axisColumnCube 2 z (k - 1) + TiltedIsing.unitVec 2 = _
    rw [← axisColumnCube_succ]
    congr 1
    omega
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f.1
  have han : ∃ y, MeetsW W y ∧ S y ≠ φ y ∧ squareOfCube y = z := by
    rcases lt_or_gt_of_ne he with hlt | hgt
    · refine ⟨axisColumnCube 2 z (h z), ?_, ?_, rfl⟩
      · obtain ⟨j, hj⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
        rw [dotStep] at hj
        exact ⟨j, hj ▸ hfW v hv⟩
      · rw [hg, hgφ]
        simp [hlt]
    · refine ⟨axisColumnCube 2 z (h z - 1), ?_, ?_, rfl⟩
      · obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
        exact ⟨j, hj ▸ hfW v hv⟩
      · have h₁ : h z - 1 < h z := by omega
        have h₂ : ¬ h z - 1 < hφ z := by omega
        rw [hg, hgφ]
        simp [h₁, h₂]
  obtain ⟨y, ⟨j, hj⟩, hy, hyz⟩ := han
  have hyW : IsWCube W y :=
    hexTri_all_mem_of_one (fun _ _ hv hw hr => liftComponent_closed P root hv hw hr)
      y (hsupport y hy) hj
  obtain ⟨x, hx, _, _, hpos⟩ := verticalDot_anchored P root hg hgφ hsupport hyW hy
  rw [hyz] at hpos
  change x = g.1.1 ∨ x = axisColumnCube 2 z (hφ z) at hpos
  rw [← dotStep (hφ z)] at hpos
  rcases hpos with rfl | hx'
  · exact isWBond_of_isWCube hx g.1.2
  · exact isWBond_of_isWCube_succ g.1.2 (hx' ▸ hx)

/-- The old third-stage footprint reads the monotone matching graph.
Its actual collar columns agree after the diagonal shift, even if the
lower histories change the sorted graph at a collar dot. -/
theorem auxiliaryNormalizedBlock_thirdCollar_referenceColumns
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃ : AuxiliarySectorVerticalActive S₀) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let t := (a, a, a) - (b, b, b)
    let W := P.liftComponent root
    let φ := auxiliaryReference S₀
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∀ c, IsWCube W c → I c ≠ S c → ∀ z ∈ nbhd2 {squareOfCube c}, ∀ k,
      matchingSurface N (axisColumnCube 2 z k + t) = φ (axisColumnCube 2 z k) := by
  intro a b t W φ S I c hc hdiff z hz
  let hφ (w : Square) := charge (axisDefectSupport.axisFiber 2 φ w)
  have hgφ : AxisHeightGraph 2 φ hφ :=
    axisHeightGraph_of_antitone 2 φ (auxiliaryReference_isMonotone S₀).2.2
      (auxiliaryReference_hasFiberEnds S₀ 2 h₃.ne')
  have φdot := auxiliaryNormalizedBlock_thirdCollar_referenceDot_in_lift U s B P root
    hW h₃ c hc hdiff z hz
  apply anchoredColumn_eq 2 z hgφ (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N)) 2)
  · intro x hx
    obtain ⟨j, hj⟩ := hx
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    have hA : diagProj A = 0 := by simp [A, diagProj]
    have hmeet : MeetsW W (x + A) := ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hcopy := auxiliaryRootedReference_spin_eq_of_meets (S₀).planeMatching N P hM hN
      root height (x + A) hmeet
    change φ (x + A - A) = matchingSurface N (x + A - D) at hcopy
    rw [add_sub_cancel_right] at hcopy
    simpa only [t, sub_eq_add_neg, add_assoc] using hcopy.symm
  · exact φdot

/-- The oriented old third-stage collar is read from exactly the same
translated faces on the two monotone matching references. -/
theorem auxiliaryNormalizedBlock_thirdCollar_copy_faces
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃ : AuxiliarySectorVerticalActive S₀) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let t := (a, a, a) - (b, b, b)
    let V (c : Cube) := nbhd2 {squareOfCube c}
    ∀ c, IsWCube (P.liftComponent root) c → B.val.history.interface c ≠ B.val.history.lower.finalSurface c →
      ∀ f : OrientedReferenceFace,
        f ∈ axisReferenceFootprint 2 (auxiliaryReference S₀) (V c) ↔
          ((f.1.1 + t, f.1.2), f.2) ∈ axisReferenceFootprint 2 (matchingSurface N)
            {z | z - axisProjection 2 t ∈ V c} := by
  intro a b t V c hc hdiff f
  exact axisCollar_face_iff_of_columnAgreement 2 (auxiliaryReference S₀) (matchingSurface N) t (V c)
    (auxiliaryNormalizedBlock_thirdCollar_referenceColumns U s B P root hM hW N hN h₃
      height c hc hdiff) f

end TiltedIsing.Impl.RG
