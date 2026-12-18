-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodCarrierMixedLog
public import TiltedIsing.Impl.RG.NativeFixedPeriodSelectedFamilyVacuumUniform
import all TiltedIsing.Impl.RG.NativeFixedPeriodSelectedFamilyVacuumUniform
import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import Mathlib.Tactic

/-! # Uniform native fixed-period cancellation on the selected family -/

public section

open Filter
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TiltedIsing.Impl.Height

/-- One radius supplies both the finite-vacuum nonvanishing and the
all-period annular cancellation throughout a fixed-profile chart family. -/
theorem packet9_fixedPeriodCancellation_uniform_of_chartProfile
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (hχ : ∀ i q, (D i).shell.chi q = GMT17Native.chartProfile (momentumNorm q)) :
    ∃ r : ℝ, 0 < r ∧
      ∀ i (u : ℝ) (c : Fin 3 → Bool → ℂ),
        ‖(u : ℂ) / ((packet7C3Parameters (D i)).discriminant : ℂ)‖ ≤ r →
          Packet9NativeFixedPeriodCancellationAllPeriodOn (D i) u c ∧
            ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∀ a : Fin m → EdgeSourceProfiles,
              Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, ∀ L : ℝ, 1 ≤ L →
              Tendsto (packet9FiniteCumulant (D i) u
                (fun j ω => packet9TransportedSourceR c (a j) k ω) L) atTop (𝓝 0) := by
  classical
  by_cases he : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun i => isEmptyElim i⟩
  letI : Nonempty ι := not_isEmpty_iff.mp he
  let i₀ : ι := Classical.choice inferInstance
  let P := referenceLatticeDimerFixedWardParameters (D i₀)
  let χ := (D i₀).shell.referenceLatticeProfile
  let ha := packet9_cancellation_of_fullWardReadout P χ
  obtain ⟨rv, hrv, hv⟩ := packet9_selectedFiniteVacuumUniformRadius_of_chartProfile D hχ
  refine ⟨min rv ha.choose, lt_min hrv ha.choose_spec.1, ?_⟩
  intro i u c hsmall
  have hχi : (D i).shell.referenceLatticeProfile = χ :=
    packet9_referenceProfile_eq_of_chartProfile D hχ i i₀
  have hAll (m : ℕ) (hm : 3 ≤ m) (ε R : ℝ) (S : ℕ × ℕ → ℝ)
      (a : Fin m → EdgeSourceProfiles) (hA : Packet10UniformAnnularEdgeProfiles ε R S a)
      (k : ℕ+) (L : ℝ) (hL : 1 ≤ L) :
      Tendsto (packet9FiniteCumulant (D i) u
        (fun j ω => packet9TransportedSourceR c (a j) k ω) L) atTop (𝓝 0) := by
    have hLpos : 0 < L := zero_lt_one.trans_le hL
    have hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
      exact mul_ne_zero (pow_ne_zero 2 hLpos.ne') one_ne_zero
    obtain ⟨δ, hδ, hVac⟩ := hv i u L hL hB (hsmall.trans (min_le_left _ _))
    let test j ω := packet9FullWardReferenceTest (D i) u c (a j) k ω
    let hcomp j ω := packet9FullWardReferenceTest_fourier_hasCompactSupport hA (D i) u c k j ω
    apply ha.choose_spec.2 (D i) u (hsmall.trans (min_le_right _ _)) L hL hB m hm
      (fun j ω => packet9TransportedSourceR c (a j) k ω) test hcomp
      (fun j ω => packet9FullWardReferenceTest_fourier_awayZero hA (D i) u c k j ω)
    filter_upwards [hVac] with n hn
    rw [← hχi]
    exact packet9_nativeFiniteCumulant_eq_fullWardAnnularCutoff
      (D i) (hχ i) P L hLpos hB n u c (by omega) a k hcomp hn
  refine ⟨⟨min rv ha.choose, lt_min hrv ha.choose_spec.1, hsmall, ?_⟩, hAll⟩
  intro m hm ε R S
  exact ⟨1, fun k _ a hA L hL => hAll m hm ε R S a hA k L hL⟩

/-- The joint radius on the selected member can be imposed directly on the
unnormalized coupling via the member's discriminant floor. The inner
coupling and chart are quantified after the radius. -/
theorem packet9_fixedPeriodCancellation_uniform_of_selectedMember
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ r : ℝ, 0 < r ∧
      ∀ i (u : ℝ) (c : Fin 3 → Bool → ℂ), |u| ≤ s.val ^ 2 * r →
        Packet9NativeFixedPeriodCancellationAllPeriodOn (packet7C3SelectedChart M i) u c ∧
          ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∀ a : Fin m → EdgeSourceProfiles,
            Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+, ∀ L : ℝ, 1 ≤ L →
            Tendsto (packet9FiniteCumulant (packet7C3SelectedChart M i) u
              (fun j ω => packet9TransportedSourceR c (a j) k ω) L) atTop (𝓝 0) := by
  obtain ⟨r, hr, hFamily⟩ := packet9_fixedPeriodCancellation_uniform_of_chartProfile
    (packet7C3SelectedChart M) (packet7C3SelectedChart_profile M)
  refine ⟨r, hr, ?_⟩
  intro i u c hu
  have hΔ := Packet7R1.packet7W4_selectedChart_discriminant_ge M i
  have hΔpos : 0 < (packet7C3Parameters (packet7C3SelectedChart M i)).discriminant :=
    (pow_pos s.property 2).trans_le hΔ
  apply hFamily i u c
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hΔpos, div_le_iff₀ hΔpos]
  calc
    |u| ≤ s.val ^ 2 * r := hu
    _ ≤ (packet7C3Parameters (packet7C3SelectedChart M i)).discriminant * r :=
      mul_le_mul_of_nonneg_right hΔ hr.le
    _ = _ := mul_comm _ _

end TiltedIsing.Impl.RG.Weak51
