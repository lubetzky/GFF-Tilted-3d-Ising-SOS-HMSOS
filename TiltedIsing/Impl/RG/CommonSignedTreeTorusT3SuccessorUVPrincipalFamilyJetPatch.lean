-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalFamilyJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPatchDiscGram
import Mathlib.Tactic

/-! # Full principal section jets on original patch occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Matrix Transfer Weak51
open scoped InnerProductSpace

local notation "Pt" => ℤ × ℤ
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The complete finite compensation jet of the actual principal
section covariance has a Gram factorization after pullback to the
original patch occurrences. The left patch is paid on that same row,
and the geometric insertion sum remains on the right Gram vector. -/
theorem uvPrincipalFamilySectionJet_patchGram_of_externalExponent
    {T : RGTorusShape} (Pdisp : PhysicalDispersionSetup)
    (O : AdaptedInfraredCutoffData) {a κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ Pdisp.s0.val Ci Cg)
    (ha : 0 ≤ a) (hκ : 2*a ≤ κ*Real.sqrt Pdisp.s0.val)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (member : ι) (haExternal : a ≤ C.externalExponent)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    {d : ℕ} (s : Fin d → Pt)
    {Patch : Type*} [Fintype Patch] [DecidableEq Patch]
    {pCount : ℕ} {n t : Patch → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin pCount ≃ Σ v, Fin (n v))
    (weight : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy : ∀ j, ‖y j‖ = 1) (o : X[T] → HexCoord)
    (loc : HexVertex → Fin d)
    (hwhite : ∀ q, s (loc (whiteVertex (o q))) = torusFirstStepModeCoordinates (o q))
    (hblack : ∀ q, s (loc (blackVertex (o q))) = torusFirstStepModeCoordinates (o q))
    {R : ℝ} (hR : 0 ≤ R) (ζ : ℂ) (hζ : ‖ζ‖ ≤ R) (N : ℕ) :
    let B : Matrix (Fin d) (Fin m) ℂ := fun i j =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
        (fun i v => (Real.sqrt C.scale : ℂ) * K.externalKernel member (s i-v.val)) i j
    let W : Matrix (Fin m) (Fin d) ℂ := fun j k =>
      vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
        (fun k v => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel member (v.val-s k)) k j
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let M := vacuumPlanarSpatial_windowCompensator Pdisp V ix
    let q : ℝ := 6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖
    let l := Real.sqrt (Cg * Pdisp.s0.val)
    let jet : Matrix (Fin m) (Fin m) ℂ :=
      ∑ r ∈ Finset.range (N+1), ζ^r • (-(M.transpose*C₀))^r
    let D : Matrix (Fin d) (Fin d) ℂ := B * (C₀ * jet) * W
    let A := vacuumFirstChangeLeftPatch patch e weight y
    let J' := (physicalT3MatchedSiteCovariance y o loc D).submatrix
      (fun i => (rgBerezinCoordinateIndex T).symm
        (((patch (e i).1).white (e i).2).val.1))
      (fun j => (rgBerezinCoordinateIndex T).symm
        (((patch (e j).1).black (e j).2).val.1))
    letI := H.normedGroup
    letI := H.innerSpace
    R*(6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖) < 1 →
    ∃ U U' W' : Fin pCount → H.gramSpace,
      (∀ i j, J' i j = ⟪U i,W' j⟫_ℂ) ∧
      (∀ i j, (A * J') i j = ⟪U' i,W' j⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ Fintype.card JetLeg *
        (Real.sqrt C.scale * C.externalMass) * l) ∧
      (∀ i, ‖U' i‖ ≤ 3 * (Fintype.card JetLeg *
        (Real.sqrt C.scale * C.externalMass) * l)) ∧
      (∀ j, ‖W' j‖ ≤ Fintype.card JetLeg *
        ((Real.sqrt C.scale)⁻¹ * C.externalMass) *
        (l * (1-R*(6 * Fintype.card JetLeg * Ci * ‖Pdisp.y‖))⁻¹)) := by
  classical
  letI normedGroup : NormedAddCommGroup H.gramSpace := H.normedGroup
  letI innerSpace : InnerProductSpace ℂ H.gramSpace := H.innerSpace
  intro B W C₀ M q l jet D A J' hsmall
  obtain ⟨U₀,W₀,hD,hU₀,hW₀⟩ :=
    uvPrincipalFamilySectionJet_gram_of_externalExponent Pdisp O H ha hκ K member
      haExternal ix s s hR ζ hζ N hsmall
  have hD' : ∀ i j, D i j = ⟪U₀ i,W₀ j⟫_ℂ := by
    intro i j
    simpa only [D,B,W,C₀,M,q,l,jet] using hD i j
  let leftBound : ℝ := Fintype.card JetLeg *
    (Real.sqrt C.scale * C.externalMass) * l
  let rightBound : ℝ := Fintype.card JetLeg *
    ((Real.sqrt C.scale)⁻¹ * C.externalMass) *
      (l * (1-R*q)⁻¹)
  have hmass : 0 ≤ C.externalMass := C.externalMass_pos.le
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  have hleft : 0 ≤ leftBound := by
    dsimp [leftBound]
    positivity
  have hU₀' : ∀ i, ‖U₀ i‖ ≤ leftBound := by
    intro i
    simpa only [leftBound,l] using hU₀ i
  have hW₀' : ∀ i, ‖W₀ i‖ ≤ rightBound := by
    intro i
    simpa only [rightBound,q,l] using hW₀ i
  simpa only [leftBound,rightBound,D,B,W,C₀,M,q,l,jet,A] using
    (uvPrincipalMatchedPatch_correctionGram_of_sectionGram patch e weight y hy o loc D
      U₀ W₀ hD' hleft hU₀' hW₀')

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
