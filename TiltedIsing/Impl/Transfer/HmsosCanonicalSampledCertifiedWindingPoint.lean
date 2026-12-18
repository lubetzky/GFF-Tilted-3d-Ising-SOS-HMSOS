-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingPrefix
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellCommonLineBudget
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImageLineCap
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImagePacking
import TiltedIsing.Impl.Transfer.LastModeMovingPeriodGeometry
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import Mathlib.Tactic

/-! # One point budget for the two winding injections on a certified stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Both winding classes use the wide lattice point cost with the
same image correction. The correction is bounded after multiplying by
the incoming marked shell weight, so it can enter the certified arity
reserve on every shell through the stop (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.windingImagePointAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    let C := h.data
    let H := max 1 ((FH K hK).slice 0).shapeConstant
    let b := (4 * H)⁻¹
    let cGram := max C.data.C.cΓ C.wideCalc.cΓ
    ∃ N₀ L a : ℝ, 0 < N₀ ∧ 0 < L ∧ 0 < a ∧
      ∀ (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
        (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
        (v : LiquidHoneycombWeights) (hv : v ∈ W.weights),
      let Q := B.bulk β hlarge hβ ξ hξ v hv
      let D := Q.cutoff
      let g := Q.matched.normalizedShells
      ∀ (T : RGTorusShape), T ∈ ((FH K hK).slice β).tori → N₀ ≤ (T.scale : ℝ) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      ∀ j : ℕ, C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell j →
      ∀ ω c : ℝ, 0 ≤ ω → 0 ≤ c → ω + c ≤ C.seedWeight.val →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let s := infraredScale D.shell j
      let c₁ := C.wideCalc.c₁
      let cΓ := C.wideCalc.cΓ
      let factor := 1 + L * Real.exp (-(a / 2) * Real.sqrt (s * (b * (T.scale : ℝ) / 2)))
      let point := (C.widePoint.val / cGram) * factor
      0 < cGram ∧ 0 < point ∧ dyadicWeight (3 / 4) j * factor ≤ 2 ∧
      SourceRGShellBounds D j ω c₁ cΓ (g j) ∧
      SourceRGShellBounds D j c c₁ cΓ (g j) ∧
      SourceRGShellBounds D j (ω + c) c₁ cΓ (g j) ∧
      (∀ l m z, ‖finiteVolumeBBFLiftedUnitPairing D τ (g j) s cGram (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight (ω + c) s z ≤ point) ∧
      ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ (g j) s cGram c l m q *
        finiteVolumeJetBBFLineWeight Γ ω s q ≤ point := by
  intro C H b cGram
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0 < b := inv_pos.mpr (mul_pos (by norm_num) hH)
  have hGram : 0 < cGram := C.wideCalc.cΓ_pos.trans_le (le_max_right _ _)
  let a := C.seedWeight.val / Real.sqrt (Real.sqrt 2)
  have hRoot : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.2 (Real.sqrt_pos.2 zero_lt_two)
  have ha : 0 < a := div_pos C.seedWeight.property hRoot
  have hSpatial : C.seedWeight.val + C.seedWeight.val ≤ C.wideCalc.κ :=
    (C.reserve_winding _ _ C.seedWeight_le le_rfl).trans_eq C.wideKappa_eq.symm
  obtain ⟨L, hL, hLine⟩ := hmsosSampledShell_unitImageEnvelope_le_planarPoint_add_winding
    a b C.data.lo.val ha hb C.data.lo.property
  obtain ⟨N₀, hN₀, hRate⟩ := hmsosSampledShell_imageExcess_mul_dyadicWeight_le_of_size
    (a / 2) (b / 2) L (3 / 4) C.frame.s.val 1 (half_pos ha) (half_pos hb) hL
    (by norm_num) C.frame.s.property zero_lt_one
  refine ⟨N₀, L, a, hN₀, hL, ha, ?_⟩
  intro β hlarge hβ ξ hξ v hv Q D g T hT hSize θ hθ j hStop ω c hω hc hωc Γ τ s c₁ cΓ factor point
  have hTShape : rgTorusShapeNorm T ≤ H :=
    (((FH K hK).slice β).bounded_shape T hT).trans (le_max_right _ _)
  have hDStar : D.shell.dStar.val = C.frame.s.val := by
    have hf := (C.atFrame β hlarge hβ ξ hξ v hv).2.choose_spec.choose_spec.choose_spec.choose_spec
    exact (congrArg (fun X : AdaptedInfraredCutoffData => X.shell.dStar.val) hf.2.1).symm.trans hf.1.1
  have hτ (i : Fin 2) (z : ℤ × ℤ) : ‖τ i z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ i z
  have hN : 0 < (T.scale : ℝ) := hN₀.trans_le hSize
  have hSpace : ω + c + a * Real.sqrt (Real.sqrt 2) ≤ C.wideCalc.κ := by
    rw [show a * Real.sqrt (Real.sqrt 2) = C.seedWeight.val from div_mul_cancel₀ _ hRoot.ne']
    exact (show ω + c + C.seedWeight.val ≤ C.seedWeight.val + C.seedWeight.val by
      linarith only [hωc]).trans hSpatial
  have hWideWeight : ω + c ≤ C.wideCalc.κ :=
    (le_add_of_nonneg_right (mul_nonneg ha.le hRoot.le)).trans hSpace
  have hWide := C.widePairing β hlarge hβ ξ hξ v hv j
  change SourceRGShellBounds D j C.wideCalc.κ c₁ cΓ (g j) ∧
    (∀ l m : JetLeg × (ℤ × ℤ), ‖(sourceRGPairing D g j).value l m‖ *
      jetKernelOneStepLineWeight C.wideCalc.κ s (l.2 - m.2) ≤
        C.widePoint.val * s ^ (1 + (l.1.2.order + m.1.2.order))) at hWide
  have hg := lastMode_sourceShellBounds_weakenWeight (add_nonneg hω hc) hWideWeight hWide.1
  have hgω := lastMode_sourceShellBounds_weakenWeight hω (le_add_of_nonneg_right hc) hg
  have hgc := lastMode_sourceShellBounds_weakenWeight hc (le_add_of_nonneg_left hω) hg
  have hPoint (l m : JetLeg) (z : ℤ × ℤ) :
      ‖(sourceRGShellPairing D (g j)).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight C.wideCalc.κ s z ≤
          C.widePoint.val * s ^ (1 + (l.2.order + m.2.order)) := by
    simpa only [sourceRGPairing, sourceRGShellPairing, sub_zero] using hWide.2 (l, z) (m, 0)
  have hBound := hLine Γ (lastMode_shellPeriodBasis T) (T.scale : ℝ) D j hN hStop
    (lastMode_shellPeriodBasis_lower T hH hTShape) (g j) τ hτ C.widePoint.val cGram C.wideCalc.κ
  have hFactor : 0 < factor :=
    add_pos zero_lt_one (mul_pos hL (Real.exp_pos _))
  have hImageRate : dyadicWeight (3 / 4) j * factor ≤ 2 := by
    have he : s * (b * (T.scale : ℝ) / 2) = b / 2 * (T.scale : ℝ) * s := by ring
    have h := hRate D.shell hDStar.ge T.scale hSize j
    have hTwo : (1 + 1 : ℝ) = 2 := by norm_num
    simpa only [factor, he, hTwo] using h
  refine ⟨hGram, mul_pos (div_pos C.widePoint.property hGram) hFactor, hImageRate, hgω, hgc, hg, ?_, ?_⟩
  · intro l m z
    have h0 := hBound 0 (ω + c) C.widePoint.property.le hGram le_rfl
      (by simpa only [zero_add] using hSpace) hPoint l m (z : Q[Γ])
    simp only [finiteVolumeJetBBFLineWeight, zero_mul, Real.exp_zero, mul_one] at h0
    simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using
      (hmsosSampledShell_latticeLine_le_imageEnvelope Γ D j (ω + c) c₁ cΓ cGram hGram
        τ hτ (g j) hg l m z).trans h0
  · exact hBound ω c C.widePoint.property.le hGram hω hSpace hPoint

end TiltedIsing.Impl.Transfer

end
