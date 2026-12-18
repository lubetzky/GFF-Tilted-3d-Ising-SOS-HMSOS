-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeMarkedRestoredComparison
public import TiltedIsing.Impl.Reference.NativeColumnIncomingComparison

/-! # Restored marked shell comparison on the full period filter -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The restored shell comparison also holds on the real period filter used
by the next shell's incoming comparison. -/
theorem selectedPositionMarkedRestoredShell_tendsto_atTop
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R)
        (plane : NativePositionPlaneWords labels κ ρ R) (hκ : 0 ≤ κ),
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*θ) →
      let V (L : ℝ) := nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ plane
      let Δ (L : ℝ) (m : Fin 2) := nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - V L m)
      Tendsto (fun L => ∑ m, Δ L m) atTop (𝓝 0) →
      let contacts : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases
        (fun _ => 0) (fun _ => nativePositionPlaneMarkedTaylorContact labels D g j
          (fun m => (plane m).val))
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows (L : ℝ) := if hL : 0 < L then
        haveI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        haveI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellRowsT_withContacts labels D g j L (fun m => (U L m).val) 1
        else 0
      Tendsto (fun L => nativeJetFamilyMassAt (out.degree 1) (T L) κ ρ (R/2) (R/2)
        (out.directions 1) (rows L - nativePositionShellRowsP labels
            nativePositionLocalWordLabels D g j (fun m => (plane m).val) contacts 1))
        atTop (𝓝 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, h⟩ :=
    selectedPositionMarkedRestoredShell_tendsto_of_incomingComparison P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz hdiv hin hout κ ρ hκpos hcap hρ I labels hdirs U plane hκ hactivity V Δ hcmp contacts out rows
  have hT : ∀ L > 0, 0 < (R/2)*T L := fun L hL =>
    mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
      (mul_pos (packet7InitialRadius_half_pos D) hL)
  apply nativeJetFamilyMassAt_tendsto_of_positivePeriods _ _ _ _ _ _ hT
  have hc := h i g j hz hdiv hin hout κ ρ hκpos hcap hρ labels hdirs U plane hκ hactivity hcmp
  simpa only [rows, dif_pos, Subtype.property] using hc

end TiltedIsing.Impl.Reference.Packet7R1
