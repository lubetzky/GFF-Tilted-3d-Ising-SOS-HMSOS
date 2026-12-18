-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledQuantitativeIncomingCorrected
public import TiltedIsing.Impl.RG.Elementary
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # The ordinary comparison on the measured kinetic-corrected history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The measured corrected history and its periodized planar input
have the same kinetic term. The literal stopped chart therefore
supplies the ordinary winding rate, periodized-input identity, mass
bound and contraction budget on one witness (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeSampledQuantitativeIncomingChartAt.ordinaryComparisonAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape} {y : Fin 3 → ℂ}
    {β : ℝ} {ξ : Ξ} {hT : T ∈ F.tori} {hy : IsUnitTwist y} {S : LastModeMovingCoordinates T y}
    {D : AdaptedInfraredCutoffData} {H : SourceCriticalHistory}
    {cut : TorusFirstStepCutoff} {r : ℝ} {n d : ℕ}
    {out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis)}
    {grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)}
    {C : JetFlowConstants} {V δ : ℝ} {interaction : JetKernel D.shell.p}
    {bounds : LastModeSampledIncomingBounds}
    (h : LastModeSampledQuantitativeIncomingChartAt β ξ hT hy S D H cut r out grid C V interaction δ bounds)
    {c B₀ : ℝ} (hδ : 0 ≤ δ) (hB₀ : bounds.wind * δ ≤ B₀) (hc : c ≤ bounds.rate / 2) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let hτ (ν : Fin 2) (x : ℤ × ℤ) : ‖τ ν x‖ = 1 :=
      finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ
        (fun x => by rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]) ν x
    let phase (k : ℕ) (α : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) :=
      (if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1)).compAddMonoidHom Γ.subtype
    let hphase (k : ℕ) (α : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) (γ : Γ) :
        ‖phase k α j γ‖ = 1 := by
      change ‖(if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1)) γ.val‖ = 1
      split
      · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
      · exact hτ _ _
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)
    letI := jetF54SamplingKernel D
    let input j := (sourceRGIntegration D g).flowInput D.shell history interaction j
    let s := infraredScale D.shell
    let κ := C.κ / 2
    let hρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
    ∃ Uplanar : ℕ → FiniteVolumeJetChart Γ, ∀ j < S.J + 1,
      (∃ hf : (input j).FiniteAt κ C.ρ (s j),
        Uplanar j = (input j).periodizedChart Γ phase hphase κ C.ρ (s j)
          (half_pos C.κ_pos).le hρ (hs j) hf) ∧
      ‖h.corrected j - Uplanar j‖ ≤ B₀ * Real.exp
        (-c * Real.sqrt (dyadicScale j * ((T.scale : ℝ) * D.shell.dStar.val))) ∧
      ‖Uplanar j‖ ≤ bounds.mass * δ ∧ (C.c₁ / C.cΓ) * ‖h.corrected j‖ / 2 ≤ 1 / 32 := by
  intro Γ θ τ hτ phase hphase R ζ Dh g history
  let _ := jetF54SamplingKernel D
  intro input s κ hρ hs
  let A := lastModeSampledIncomingCorrection D H Γ τ hτ κ C.ρ hρ
  obtain ⟨hCorrected, sampled, hTie, hWind, hMass, hOrders⟩ := h.corrected_prefix
  refine ⟨fun j => sampled j + A j, fun j hj => ⟨hTie j hj, ?_, hMass j hj, ?_⟩⟩
  · have hC : h.corrected j = h.2.choose j + A j := hCorrected j hj
    have hScale : (T.scale : ℝ) * s j = dyadicScale j * ((T.scale : ℝ) * D.shell.dStar.val) := by
      rw [dyadicScale_eq_rpow, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      change (T.scale : ℝ) * (D.shell.dStar.val / (2 : ℝ) ^ j) = _
      rw [div_eq_mul_inv]
      ac_rfl
    rw [hC, add_sub_add_right_eq_sub, ← hScale]
    exact (hWind j hj).trans (mul_le_mul hB₀
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Real.sqrt_nonneg _)))
      (Real.exp_nonneg _) ((mul_nonneg bounds.wind_nonneg hδ).trans hB₀))
  · have hC : h.corrected j = h.2.choose j + A j := hCorrected j hj
    rw [hC]
    exact (hOrders j hj).1

end TiltedIsing.Impl.Transfer

end
