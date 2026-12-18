-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSourceCertificate
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalFrame
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedReadout
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPhysicalWick
import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactChartBounds
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget

/-! # Uniform winding geometry and pairing on a certified member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- A single bound for the inverse momentum chart applies to every
certified bulk member. The no-wrap condition at each shell follows
from that member's adapted cutoff (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.windingGeometryAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    ∃ I : ℝ, 1 ≤ I ∧
      ∀ (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
        (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
        (w : LiquidHoneycombWeights) (hw : w ∈ W.weights),
      let D := (B.bulk β hlarge hβ ξ hξ w hw).cutoff
      ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
        ∀ j, ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi := by
  let C := h.data
  obtain ⟨I, _, _, _, _, _, _, _, _, _, hGeom⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor _ (hmsosCanonicalSampledWeights_compact W)
      C.frame.exactZero C.frame.s.val C.frame.s.property
      (fun v => (congrArg Subtype.val (C.frame.s_eq v)).ge) C.frame.chart_eq
  let e := Complex.equivRealProdCLM
  let bound := ‖e.symm.toContinuousLinearMap‖ * (I * ‖e.toContinuousLinearMap‖)
  refine ⟨max 1 bound, le_max_left _ _, ?_⟩
  intro β hlarge hβ ξ hξ w hw D
  let member := (C.atFrame β hlarge hβ ξ hξ w hw).2
  let M := member.choose
  have hD : M.chart = D := member.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hInv := (hGeom _ M.param M.chart M.coordinate_eq M.symbol_eq M.centers_eq).1
  refine ⟨?_, lastMode_outerShell_chartRadius_lt_pi D⟩
  rw [← hD]
  unfold jetAdaptedMomentumInverse
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  change ‖e.symm.toContinuousLinearMap‖ *
    ‖M.chart.A.symm.toContinuousLinearMap.comp e.toContinuousLinearMap‖ ≤ max 1 bound
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (norm_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
    (norm_nonneg _)).trans (le_max_right _ _)

/-- The principal and long lift estimates can use the same exponent
reserve, measured pairing and uniform point bound on the certified
member. The two shell estimates use the comparison weight and that
weight plus the lift reserve (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.windingPairingAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    {cLift : ℝ} (hcLift : 0 ≤ cLift) (hcLift₁ : cLift ≤ h.data.seedWeight.val) :
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
      (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) (j : ℕ),
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let w₀ := C.seedWeight.val
    let s := infraredScale D.shell j
    SourceRGShellBounds D j w₀ C.wideCalc.c₁ C.wideCalc.cΓ (g j) ∧
    SourceRGShellBounds D j (w₀ + cLift) C.wideCalc.c₁ C.wideCalc.cΓ (g j) ∧
    ∀ (l m : JetLeg × (ℤ × ℤ)),
      ‖(sourceRGPairing D g j).value l m‖ * jetKernelOneStepLineWeight (w₀ + cLift) s (l.2 - m.2) ≤
        C.widePoint.val * s ^ (1 + (l.1.2.order + m.1.2.order)) := by
  intro β hlarge hβ ξ hξ w hw j C Q D g w₀ s
  have hWide : w₀ + cLift ≤ C.wideCalc.κ :=
    (C.reserve_winding w₀ cLift C.seedWeight_le hcLift₁).trans_eq C.wideKappa_eq.symm
  have hw₀ : 0 ≤ w₀ := C.seedWeight.property.le
  obtain ⟨hShell, hPoint⟩ := C.widePairing β hlarge hβ ξ hξ w hw j
  refine ⟨lastMode_sourceShellBounds_weakenWeight hw₀ ((le_add_of_nonneg_right hcLift).trans hWide) hShell,
    lastMode_sourceShellBounds_weakenWeight (add_nonneg hw₀ hcLift) hWide hShell, fun l m => ?_⟩
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hPoint l m)
  unfold jetKernelOneStepLineWeight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hWide (Real.sqrt_nonneg _))

/-- The physical grid on the certificate's normalization member uses
the actual planar Wick multiplier and causal field ratio at every
order. This includes the first annulus (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.measuredWickAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (w : LiquidHoneycombWeights) (hw : w ∈ W.weights)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) :
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let M := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose
    let D := M.chart
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let G := hmsosSampledShell_physicalGrid D M.history Γ θ grid
    ∀ j, (∀ a, G.eigenvalue j a = Q.matched.normalizedShells j (grid a).1
        (finiteVolumeBBFGridMomentum Γ τ (grid a))) ∧
      (∀ k : ℕ, (G.fieldScale j) ^ (2 * k) = (Q.matched.prescribedHistory.normalization j)⁻¹ ^ k) := by
  intro C Q M D τ G j
  let _ := Q.ord
  have hMember := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨_, hChart, hHistory, _, _⟩ := hMember
  obtain ⟨_, _, _, _, _, _, _, _, _, hCausal, _⟩ := Q.member
  dsimp only [D, τ, G]
  rw [hChart, hHistory]
  exact hmsosSampledShell_physicalGrid_matches_planarWick Q.matched hCausal Γ θ grid j

end TiltedIsing.Impl.Transfer

end
