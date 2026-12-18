-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorFourier
public import TiltedIsing.Impl.RG.DensityInitialSupportMass
public import TiltedIsing.Impl.RG.DensityInitialBarePair
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialUniform
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Fourier readout of the translated slow exterior rows -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Each translated slow row has an absolutely convergent Fourier series.
The phase is evaluated at the translation of that particular row. -/
theorem FirstStepFamilyData.externalKernel_shifted_latticeFourier
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (P : FirstParametersProfile)
    (hprofile : ∀ k, K.externalMultiplier y k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k)
    (p : ℝ × ℝ) (b : HexCoord) :
    let f := fun x : HexCoord => K.externalKernel y (x - b) *
      Complex.exp (-Complex.I * (momentumPairing p (rgIntegerDisplacement x) : ℂ))
    (Summable fun x => ‖f x‖) ∧
      (∑' x, f x) = K.externalMultiplier y p *
        Complex.exp (-Complex.I * (momentumPairing p (rgIntegerDisplacement b) : ℂ)) := by
  intro f
  let phase (x : HexCoord) :=
    Complex.exp (-Complex.I * (momentumPairing p (rgIntegerDisplacement x) : ℂ))
  have hAdd (x : HexCoord) : phase (x + b) = phase x * phase b := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    simp [momentumPairing, rgIntegerDisplacement]
    ring
  have hNorm (x : HexCoord) : ‖f x‖ = ‖K.externalKernel y (x - b)‖ := by
    change ‖K.externalKernel y (x - b) * phase x‖ = _
    rw [norm_mul, show ‖phase x‖ = 1 by simp [phase, Complex.norm_exp], mul_one]
  constructor
  · simp_rw [hNorm]
    have hs : Summable (fun x => ‖K.externalKernel y x‖) := by
      simpa [FirstStepFamilyData.externalKernelOfOrder] using
        K.externalKernelOfOrder_summable y (0 : Fin 2)
    exact (Equiv.subRight b).summable_iff.mpr hs
  · rw [← (Equiv.addRight b).tsum_eq f]
    have hrow (x : HexCoord) : f (x + b) = (K.externalKernel y x * phase x) * phase b := by
      change K.externalKernel y (x + b - b) * phase (x + b) = _
      rw [add_sub_cancel_right, hAdd, mul_assoc]
    simp_rw [Equiv.coe_addRight, hrow, tsum_mul_right]
    congr 1
    simpa [phase, rgIntegerDisplacement, FirstStepFamilyData.externalKernelOfOrder] using
      K.tiedExterior_latticeFourier y P hprofile (0 : Fin 2) p

/-- Fourier evaluation of the actual signed bare singleton, keeping both
exterior multipliers and the phase from each row's own physical centre. -/
theorem movingFirstStepBareSingleEdge_bilinearReadout
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : TorusFirstTreesPlanarSourceEdge) (p : Fin 2 → ℝ × ℝ) (ω ω' : Fin 2)
    (P : FirstParametersProfile)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k) :
    let patch := firstSourceFreePatch E.toFirstSourceEdge
    let b := -selectedPatchFourierCoord (-patch.white 0)
    let w := -selectedPatchFourierCoord (-patch.black 0)
    let V := coefficientRgZeroJetRaw
      (coefficientRgTorusFirstStepOrderedBulkKernel (movingFirstStepBareSingleEdge D β ξ K q L M sites E) p)
    sourceRGRawBilinearReadout V ω ω' =
      rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val *
        (K.externalMultiplier q (-p ω) * K.externalMultiplier q (p ω')) *
        infraredFermiPhase p ![jetBlackLabel ω, jetWhiteLabel ω'] ![b,w] := by
  intro patch b w V
  let A : Fin 2 → JetLeg := ![(jetBlackLabel ω, JetMultiIndex.zero), (jetWhiteLabel ω', JetMultiIndex.zero)]
  let α : Fin 2 → Fin 4 := ![jetBlackLabel ω, jetWhiteLabel ω']
  let phase (k : ℝ × ℝ) (x : HexCoord) :=
    Complex.exp (-Complex.I * (momentumPairing k (rgIntegerDisplacement x) : ℂ))
  have hPhase (x : Fin 2 → HexCoord) :
      infraredFermiPhase p α x = phase (-p ω) (x 0) * phase (p ω') (x 1) := by
    have hb : infraredSignedMomentum (jetBlackLabel ω)
        (p (infraredLabelFlavor (jetBlackLabel ω))) = p ω := by fin_cases ω <;> rfl
    have hw : infraredSignedMomentum (jetWhiteLabel ω')
        (p (infraredLabelFlavor (jetWhiteLabel ω'))) = -p ω' := by fin_cases ω' <;> rfl
    unfold infraredFermiPhase
    rw [Fin.sum_univ_two]
    change Complex.exp (Complex.I * ((sourceMomentumDot _ _ + sourceMomentumDot _ _) : ℂ)) = _
    have hα0 : α 0 = jetBlackLabel ω := rfl
    have hα1 : α 1 = jetWhiteLabel ω' := rfl
    rw [hα0, hα1, hb, hw]
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    simp [sourceMomentumDot, momentumPairing]
    ring
  let f := fun x => K.externalKernel q (x - b) * phase (-p ω) x
  let g := fun x => K.externalKernel q (x - w) * phase (p ω') x
  have hf := K.externalKernel_shifted_latticeFourier q P hprofile (-p ω) b
  have hg := K.externalKernel_shifted_latticeFourier q P hprofile (p ω') w
  have hrow (x : Fin 2 → HexCoord) :
      V 2 A x = rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val * (f (x 0) * g (x 1)) := by
    have hTuple : initialEndpoint_originalTuple α (fun i => -x i) =
        ![((0 : Fin 4), -x 0), ((1 : Fin 4), -x 1)] := by
      have h0 : initialEndpoint_originalColor (jetBlackLabel ω) = 0 := by fin_cases ω <;> rfl
      have h1 : initialEndpoint_originalColor (jetWhiteLabel ω') = 1 := by fin_cases ω' <;> rfl
      funext i
      fin_cases i <;> simp [α, initialEndpoint_originalTuple, h0, h1]
    have hJet : ∀ i, (A i).2 = JetMultiIndex.zero := by intro i; fin_cases i <;> rfl
    have hα : (fun i => (A i).1) = α := by funext i; fin_cases i <;> rfl
    unfold V coefficientRgZeroJetRaw
    rw [if_pos ⟨le_rfl, hJet⟩, hα, coefficientRgTorusFirstStepOrderedBulkKernel, hTuple,
      movingFirstStepBareSingleEdge_ordered_pair, hPhase]
    simp [f, g, b, w, patch, sub_eq_add_neg, add_comm]
    ring
  change (∑' x, V 2 A x) = _
  simp_rw [hrow, tsum_mul_left]
  let e := finTwoArrowEquiv HexCoord
  rw [show (∑' x : Fin 2 → HexCoord, f (x 0) * g (x 1)) =
      ∑' x : HexCoord × HexCoord, f x.1 * g x.2 from e.tsum_eq (fun x : HexCoord × HexCoord => f x.1 * g x.2)]
  rw [← tsum_mul_tsum_of_summable_norm hf.1 hg.1]
  have hf' : (∑' x, f x) = K.externalMultiplier q (-p ω) * phase (-p ω) b := hf.2
  have hg' : (∑' x, g x) = K.externalMultiplier q (p ω') * phase (p ω') w := hg.2
  rw [hf', hg', hPhase]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- At unit exterior multipliers, the actual diagonal bare row has the
phase of the colour-zero displacement in the raw source convention. -/
theorem movingFirstStepBareSingleEdge_origin_bilinearReadout
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (r : Fin 3) (p : Fin 2 → ℝ × ℝ) (ω : Fin 2)
    (P : FirstParametersProfile)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights P.toFun (2 * C.scale) k)
    (hPlus : K.externalMultiplier q (p ω) = 1)
    (hMinus : K.externalMultiplier q (-p ω) = 1) :
    let E := hmsosSampledPlanarSourceEdge (0, r)
    let V := coefficientRgZeroJetRaw
      (coefficientRgTorusFirstStepOrderedBulkKernel (movingFirstStepBareSingleEdge D β ξ K q L M sites E) p)
    let k := WithLp.toLp 2 ![(p ω).1, (p ω).2]
    sourceRGRawBilinearReadout V ω ω =
      rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val *
        Complex.exp (Complex.I * (Height.heightTestAngle (packet8ModeMomentum k)
          (honeycombNeighborCoord (0, 0) r) : ℂ)) := by
  intro E V k
  have h := movingFirstStepBareSingleEdge_bilinearReadout D β ξ K q L M sites E p ω ω P hprofile
  dsimp only at h
  rw [h, hPlus, hMinus, mul_one, mul_one, hmsosSampledPlanarSourceEdge_label]
  rw [← packet8ModeMomentum_angle]
  have hBlack : infraredSignedMomentum (jetBlackLabel ω)
      (p (infraredLabelFlavor (jetBlackLabel ω))) = p ω := by fin_cases ω <;> rfl
  have hWhite : infraredSignedMomentum (jetWhiteLabel ω)
      (p (infraredLabelFlavor (jetWhiteLabel ω))) = -p ω := by fin_cases ω <;> rfl
  unfold infraredFermiPhase
  rw [Fin.sum_univ_two]
  change _ * Complex.exp (Complex.I *
    ((sourceMomentumDot (infraredSignedMomentum (jetBlackLabel ω)
        (p (infraredLabelFlavor (jetBlackLabel ω)))) _ +
      sourceMomentumDot (infraredSignedMomentum (jetWhiteLabel ω)
        (p (infraredLabelFlavor (jetWhiteLabel ω)))) _) : ℂ)) = _
  rw [hBlack, hWhite]
  simp [firstSourceFreePatch, selectedPatchFourierCoord, torusFirstStepModeCoordinates,
    Height.heightTestAngle, k, sourceMomentumDot, rgIntegerDisplacement, Prod.zero_eq_mk]

end TiltedIsing.Impl.RG
