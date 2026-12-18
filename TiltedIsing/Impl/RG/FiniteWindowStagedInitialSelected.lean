-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialEstimates
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialVacuum
import TiltedIsing.Impl.RG.SelectedUVFiniteSeedBudget
import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedGuards
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Common stage-zero seed reserve on selected charts -/

public section

open Filter MeasureTheory Metric Set
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun Packet7R1

/-- The selected member and the physical UV ball supply a common seed
price and coupling radius for stage zero, given full-period bounds on
the actual Schwartz tests. -/
theorem packet9StagedInitialJetEstimates_on_selected_of_physicalBall_and_fullProfileBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {v : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support v b)
    (H : ℝ) (hH : 0 < H) {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : W.weights × DressedSourceParameter v.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter v.val b) (u : ℝ), |u| < δ →
      ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (P₁ : ℝ≥0∞) (Psup : ℝ),
      let D := packet7C3SelectedChart P i
      let s := packet7InitialRadius D / 2
      let hs := packet7InitialRadius_half_pos D
      P₁ < ⊤ →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        let T := s*L
        letI : Fact (0 < T) := ⟨mul_pos hs hL⟩
        ∀ i b, let f := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i b))
               let Z (x : ReferenceUVSquareTorus T) := ∑' q, f q * referenceUV_densityPhase T (-q) x
               (∫⁻ x, ‖Z x‖ₑ) ≤ P₁ ∧ ∀ x, ‖Z x‖ ≤ Psup) →
      ∃ B : ℕ → ℝ, Packet9StagedInitialJetEstimates D u J H B := by
  let R : ℝ≥0 := R₀ / 2
  have hR : 0 < R := div_pos hR₀ (by norm_num)
  have hRlt : R < R₀ := by
    exact div_lt_self hR₀ (by norm_num)
  have hVac (i : W.weights × DressedSourceParameter v.val b) :=
    packet9StageZero_vacuum_of_physicalRescaledBall (packet7C3SelectedChart P i) hRlt (hBall i)
  let l := v.val / (4 * (1 + b * v.val))
  let K := Icc l (1 / 2)
  have hl : 0 < l := div_pos v.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le v.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨κ,hκ,σ,hσ,γ,hγ,A,hA,hSeed⟩ := nativeUVC3Top_finitePreparedSeed_jointDegree_on_compact
    K isCompact_Icc hpos ((8*H)*2) (by positivity)
  obtain ⟨r,hr,hRatio⟩ := packet9StagedSeedGuard P
  let δ := min r (min (γ*v.val^2) R)
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hδ : 0 < δ := lt_min hr (lt_min (mul_pos hγ (pow_pos v.property 2)) hR')
  refine ⟨δ,hδ,?_⟩
  intro i u hu m J P₁ Psup D s hs hP₁ hProfiles
  have hDisc := packet7W4_selectedChart_discriminant_ge P i
  have hWidth : s ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have huR : ‖(u : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hCoupling : ‖(u : ℂ) / (packet7C3Parameters D).discriminant‖ₑ ≤ ENNReal.ofReal γ := by
    have hDnorm : ‖((packet7C3Parameters D).discriminant : ℂ)‖ =
        (packet7C3Parameters D).discriminant :=
      Complex.norm_of_nonneg (packet7C3Parameters D).discriminant_pos.le
    rw [← ofReal_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, hDnorm]
    apply ENNReal.ofReal_le_ofReal
    have hD : 0 < (packet7C3Parameters D).discriminant :=
      (packet7C3Parameters D).discriminant_pos
    apply (div_le_iff₀ hD).2
    have hu' := hu.le.trans ((min_le_right r _).trans (min_le_left (γ*v.val^2) (R : ℝ)))
    exact hu'.trans (by simpa only [mul_comm γ] using mul_le_mul_of_nonneg_left hDisc hγ.le)
  have hUv : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      ‖(1 + zAt ⟨D,L,hL,M⟩ u 0)⁻¹‖ ≤ 2 ∧
      ∀ z ∈ closedBall (0 : ℂ) R,
        scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian z L M) ≠ 0 := by
    filter_upwards [hRatio i u (hu.trans_le (min_le_left _ _)), hVac i] with L hLratio hLvac hL
    filter_upwards [hLratio hL, hLvac hL] with M hz hvac
    refine ⟨?_, hvac⟩
    rw [norm_inv, show (2 : ℝ) = (1/2 : ℝ)⁻¹ by norm_num]
    have hDen : (1/2 : ℝ) ≤ ‖1 + zAt ⟨D,L,hL,M⟩ u 0‖ := by
      have hTriangle := norm_sub_norm_le (1 : ℂ) (-zAt ⟨D,L,hL,M⟩ u 0)
      simp only [norm_one, norm_neg, sub_neg_eq_add] at hTriangle
      linarith
    exact inv_anti₀ (by norm_num) hDen
  refine packet9StagedInitialJetEstimates_of_seedPrice_and_fullProfileBounds D u J H κ H 2
    hH.le hκ.le hH le_rfl (by norm_num) (ENNReal.ofReal γ) (ENNReal.ofReal σ) A P₁
    (ENNReal.ofReal_pos.mpr hσ).ne' ENNReal.ofReal_ne_top hA.lt_top hP₁ Psup hR huR hCoupling hUv
    (fun hT hSide top N => hSeed ⟨s,hWidth⟩ _ hT hSide top N) hProfiles

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
