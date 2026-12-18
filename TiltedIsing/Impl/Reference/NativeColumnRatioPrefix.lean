-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import Mathlib.Tactic

/-! # Small-disc ratio guards from the ordinary comparison prefix -/

public section

open Filter
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The UV kinetic estimate starts the small-disc ratio induction. At a
successor only the incoming comparison, ordinary mass, and native readout
and vacuum obligations under the already established prefix are needed. -/
theorem selectedPositionTorusRun_allDepth_stepRatio_of_prefixComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (U : ∀ j, ℝ → NativePositionWords (nativePositionTrackLabels base j).2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ‖g‖ < δ → (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ j, (∀ k ≤ j, ‖nativeStepRatio D g k‖ ≤ 1/201) →
        let p := 0 + j
        let R := ((2 : ℝ)^p)⁻¹
        let labels := (nativePositionTrackLabels base j).2
        Packet7R1LatticeReceivingRows D (fun k => 0 + k) (nativePositionTorusTrackRow base D)
          (nativePositionTorusTrackTarget D g w 0) j (U j) ∧
        (∀ᶠ L : ℝ in atTop, ∀ k < p, nativeReceivingVacuum D g L k ≠ 0) ∧
        ∃ plane : NativePositionPlaneWords labels κ ρ R,
          Tendsto (fun L => ∑ m : Fin 2, nativeJetFamilyMassAt (labels.degree m) (c/2*L) κ ρ R R
            (labels.directions m) (U j L m - (plane m).val)) atTop (𝓝 0) ∧
          nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (plane 0).val ≤
            ENNReal.ofReal (min (1/(8*θ))
              (min 1 ((ρ * Real.sqrt (1/2))^2 * (1/201) / (72 * (N + 8 * θ + 1)))))) →
      ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201 := by
  obtain ⟨θ, Γ, N, κ₀, δ, hθ, hΓ, hN, hκ₀, hδ, hStep⟩ :=
    selectedPositionTorusRun_stepRatio_succ_of_planeComparison P
  obtain ⟨du, C, hdu, hC, hUV⟩ := selectedNativeUV_kinetic_le P
  let d := min δ (min du ((1/201) / C))
  refine ⟨θ, Γ, N, κ₀, d, hθ, hΓ, hN, hκ₀, lt_min hδ (lt_min hdu (by positivity)), ?_⟩
  intro i g w base U D c hg hDirs κ ρ hκ hκcap hρ hPrefix j
  have hgStep := hg.trans_le (min_le_left δ _)
  have hgUV := hg.trans_le ((min_le_right δ _).trans (min_le_left du _))
  have hUVSmall := hg.trans_le ((min_le_right δ _).trans (min_le_right du _))
  have hz₀ : ‖nativeStepRatio D g 0‖ ≤ 1/201 := by
    exact (hUV i g hgUV).1.trans (by
      rw [mul_comm]
      exact ((lt_div_iff₀ hC).mp hUVSmall).le)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact hz₀
    | succ p =>
      have hprev : ∀ k ≤ p, ‖nativeStepRatio D g k‖ ≤ 1/201 :=
        fun k hk => ih k (Nat.lt_succ_of_le hk)
      obtain ⟨hRows, hVac, plane, hCmp, hMass⟩ := hPrefix p hprev
      have hcur : ‖nativeStepRatio D g (0+p)‖ ≤ 1/2 := by
        rw [Nat.zero_add]
        exact (hprev p le_rfl).trans (by norm_num)
      have hz := (hStep i g w 0 p base (U p) hgStep hDirs hcur hRows hVac
        κ ρ hκ hκcap hρ plane hCmp (1/201) (by norm_num) hMass).2.2.1
      rwa [Nat.zero_add] at hz

end TiltedIsing.Impl.Reference.Packet7R1
