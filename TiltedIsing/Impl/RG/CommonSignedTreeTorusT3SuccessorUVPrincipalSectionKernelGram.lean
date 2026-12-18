-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalFamilyJetPatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPhysicalKernelGram

/-! # The full section-dressed principal covariance on original patch slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Matrix Transfer Weak51
open scoped InnerProductSpace

local notation "Pt" => ℤ × ℤ
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The finite section jet, added to the actual moving family kernel,
has a Gram factorization on the original patch occurrences at every
point of its control circle. The section correction and its jet order
retain the original patch coordinates; the vector bounds do not depend
on the patch carrier size. -/
theorem uvPrincipalFamilySectionJet_fullKernelGram_of_externalExponent
    {T : RGTorusShape} (Pdisp : PhysicalDispersionSetup)
    (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ Pdisp.s0.val Ci Cg)
    (ha : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt Pdisp.s0.val)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (member : ι) (haExternal : a ≤ C.externalExponent)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (s : Fin d → Pt)
    {Patch : Type*} [Fintype Patch] [DecidableEq Patch]
    {pCount : ℕ} {n t : Patch → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin pCount ≃ Σ v, Fin (n v))
    (weight : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : ∀ j, ‖y j‖ = 1) (o : X[T] → HexCoord)
    (loc : HexVertex → Fin d)
    (hwhite : ∀ q, s (loc (whiteVertex (o q))) = torusFirstStepModeCoordinates (o q))
    (hblack : ∀ q, s (loc (blackVertex (o q))) = torusFirstStepModeCoordinates (o q))
    {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (ζ : ℂ) (hζ : ‖ζ‖ ≤ R)
    (N : ℕ) (hsmall : R * (6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖) < 1) :
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun i v => (Real.sqrt C.scale : ℂ) * K.externalKernel member (s i-v.val)) i j
    let W : Matrix (Fin m) (Fin d) ℂ := fun j k =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun k v => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (v.val-s k)) k j
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let M := vacuumPlanarSpatial_windowCompensator Pdisp V ix
    let q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖
    let jet : Matrix (Fin m) (Fin m) ℂ :=
      ∑ r ∈ Finset.range (N+1), ζ^r • (-(M.transpose*C₀))^r
    let correction : Matrix (Fin pCount) (Fin pCount) ℂ :=
      (physicalT3MatchedSiteCovariance y o loc (B * (C₀ * jet) * W)).submatrix
        (fun i => (rgBerezinCoordinateIndex T).symm
          (((patch (e i).1).white (e i).2).val.1))
        (fun j => (rgBerezinCoordinateIndex T).symm
          (((patch (e j).1).black (e j).2).val.1))
    let leftPatch := vacuumFirstChangeLeftPatch patch e weight y
    let base : Matrix (Fin pCount) (Fin pCount) ℂ := fun i j =>
      physicalT3MatchedSiteCovariance y o loc
        (fun i j => K.covariance.kernel member (s i-s j))
        ((rgBerezinCoordinateIndex T).symm
          (((patch (e i).1).white (e i).2).val.1))
        ((rgBerezinCoordinateIndex T).symm
          (((patch (e j).1).black (e j).2).val.1))
    letI normedGroup : NormedAddCommGroup H.gramSpace := H.normedGroup
    letI innerSpace : InnerProductSpace ℂ H.gramSpace := H.innerSpace
    ∃ F G : Fin pCount → WithLp 2 (CorrectGramSpace × H.gramSpace),
      ∃ U' W' : Fin pCount → H.gramSpace,
      (∀ i j, (base + correction) i j = ⟪F i, G j⟫_ℂ) ∧
      (∀ i, ‖F i‖ ≤ C.ordinaryMass/α +
        Fintype.card JetLeg * (Real.sqrt C.scale * C.externalMass) *
          Real.sqrt (Cg * Pdisp.s0.val)) ∧
      (∀ j, ‖G j‖ ≤ Real.sqrt (1+α^2) +
        Fintype.card JetLeg * ((Real.sqrt C.scale)⁻¹ * C.externalMass) *
          (Real.sqrt (Cg * Pdisp.s0.val) *
            (1-R*(6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖))⁻¹)) ∧
      (∀ i j, (leftPatch * correction) i j = ⟪U' i, W' j⟫_ℂ) ∧
      (∀ i, ‖U' i‖ ≤ 3 * (Fintype.card JetLeg *
        (Real.sqrt C.scale * C.externalMass) * Real.sqrt (Cg * Pdisp.s0.val))) ∧
      (∀ j, ‖W' j‖ ≤ Fintype.card JetLeg *
        ((Real.sqrt C.scale)⁻¹ * C.externalMass) *
          (Real.sqrt (Cg * Pdisp.s0.val) *
            (1-R*(6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖))⁻¹)) := by
  classical
  letI normedGroup : NormedAddCommGroup H.gramSpace := H.normedGroup
  letI innerSpace : InnerProductSpace ℂ H.gramSpace := H.innerSpace
  intro B W C₀ M _ jet correction leftPatch base
  obtain ⟨U, U', W', hU, hAU, hUbound, hAUbound, hWbound⟩ :=
    uvPrincipalFamilySectionJet_patchGram_of_externalExponent Pdisp O H ha hκ K member
      haExternal ix s patch e weight y hy o loc hwhite hblack hR ζ hζ N hsmall
  have hfull := uvPrincipalPhysicalKernelGram_of_sectionGram K.covariance member y o loc s
    (by
      intro q b
      cases b with
      | false => simpa only [whiteVertex] using hwhite q
      | true => simpa only [blackVertex] using hblack q)
    (fun i => (rgBerezinCoordinateIndex T).symm
      (((patch (e i).1).white (e i).2).val.1))
    (fun j => (rgBerezinCoordinateIndex T).symm
      (((patch (e j).1).black (e j).2).val.1))
    correction U W' hα hU hUbound hWbound
  refine ⟨hfull.choose, hfull.choose_spec.choose, U', W', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [base, correction, B, W, C₀, M, jet] using
      hfull.choose_spec.choose_spec.1
  · simpa only [B, C₀, M, jet] using hfull.choose_spec.choose_spec.2.1
  · simpa only [B, C₀, M, jet] using hfull.choose_spec.choose_spec.2.2
  · simpa only [leftPatch, correction, B, W, C₀, M, jet] using hAU
  · simpa only [B, C₀, M, jet] using hAUbound
  · simpa only [B, C₀, M, jet] using hWbound

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
