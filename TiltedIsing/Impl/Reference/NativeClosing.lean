-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeComplexDisc
public import TiltedIsing.Impl.Reference.ComplexAmplitude
public import TiltedIsing.Impl.Reference.WardClosing
public import TiltedIsing.Impl.Reference.C3SelectedReadouts
import Mathlib.Tactic

/-! # The half-rate on the selected chart after the tested Ward comparison -/

public section

open Filter Finset Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open Packet7R1 TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A signed shell scalar decomposed by the origin of its first label.
The local columns include the other label, with its actual coefficient.
The initial column includes joint endpoints and is charged at scale zero. -/
structure Packet7R1ScalarColumns (q : ℕ → ℂ) (S : ℕ → (ℝ × ℝ) → ℂ) (R : ℝ) where
  initial : ℕ → (ℝ × ℝ) → ℂ
  localColumn : ℕ → ℕ → (ℝ × ℝ) → ℂ
  budget : ℝ
  budget_nonneg : 0 ≤ budget
  signed_sum : ∀ j p, p ∈ ball 0 R →
    S j p = initial j p + ∑ t ∈ range (j + 1), q t * localColumn j t p
  initial_bound : ∀ j p, p ∈ ball 0 R → ‖initial j p‖ ≤ budget * decay (1 / 4) ^ j
  local_bound : ∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R →
    ‖localColumn j t p‖ ≤ budget * decay (1 / 4) ^ (j - t)

/-- The native density bound charges the first local label by its actual
half-rate multiplier. The second label is already included in the unit
columns, which are estimated with that label bounded. -/
theorem Packet7R1ScalarColumns.marked_estimate {ι : Type*}
    {q : ι → ℂ → ℕ → ℂ} {rho : ι → ℂ → ℂ} {r C R : ℝ}
    (h : ComplexHalfRateOn q r C rho) (hC : 0 ≤ C) (i : ι)
    {g : ℂ} (hg : g ∈ ball (0 : ℂ) r) {S : ℕ → (ℝ × ℝ) → ℂ}
    (M : Packet7R1ScalarColumns (q i g) S R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j p, p ∈ ball 0 R → ‖S j p‖ ≤
      B * (decay (1 / 4) ^ j +
        ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * ‖rho i g‖ ^ t) := by
  let Q := (1 + C * ‖g‖)^2
  refine ⟨M.budget * max 1 Q, mul_nonneg M.budget_nonneg
    (zero_le_one.trans (le_max_left ..)), fun j p hp => ?_⟩
  rw [M.signed_sum j p hp]
  exact marked_scalar_le_of_signed_columns M.budget_nonneg (sq_nonneg _) (norm_nonneg _)
    (fun t => h.density_le hC i hg t) (M.initial_bound j p hp)
    (fun t ht => M.local_bound j t ht p hp)

/-- The native normalized densities have an analytic amplitude on the
same complex disc, with a common additive half-rate bound. -/
theorem Packet7C3NativeOneSourceComplexDisc.analytic_amplitude {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} {r : ℝ} {rho : ι → ℤˣ → ℂ → ℂ}
    (h : Packet7C3NativeOneSourceComplexDisc D r rho) :
    ∃ C : ℝ, 0 < C ∧ ∀ i w, ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b (ball 0 r) ∧
      ∀ g ∈ ball (0 : ℂ) r, b g ≠ 0 ∧ ‖b g - 1‖ ≤ C * ‖g‖ ∧
        ∀ j, ‖packet7C3ComplexDensity (D i) g j w / rho i w g ^ j - b g‖ ≤
          C * ‖g‖ * decay (1 / 2) ^ j := by
  obtain ⟨hr, ⟨C, hC, hsrc⟩, _, _⟩ := h
  let M := (1 + C * r) * C
  have hM : C ≤ M := le_mul_of_one_le_left hC.le
    (le_add_of_nonneg_right (mul_nonneg hC.le hr.le))
  refine ⟨M, hC.trans_le hM, fun i w => ?_⟩
  obtain ⟨b, hb, hbound⟩ := hsrc.exists_analytic_amplitude hr hC.le (i,w)
  refine ⟨b, hb, fun g hg => ?_⟩
  obtain ⟨hnz, hclose, hdecay⟩ := hbound g hg
  exact ⟨hnz, hclose.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)), hdecay⟩

/-- The anchored Fourier shell majorant and the tested Ward comparison close
the exponent on the native complex disc, the proof of Proposition 5.50 [`thm:sharp-source-flow`]. -/
theorem p8Rho_eq_one_of_majorant_and_testedWard {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} {r R : ℝ} (hR : 0 < R)
    {rho : ι → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc D r rho)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hUV : ∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R))
    (hShell : ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R))
    (hMark : ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j p, p ∈ ball 0 R → ‖S i w g j p‖ ≤
        B * (decay (1 / 4) ^ j +
          ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * ‖rho i w g‖ ^ t))
    (hTestedWard : ∀ i w g, g ∈ ball (0 : ℂ) r →
      ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0 ∧
        TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g)) :
    ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r) := by
  obtain ⟨hr, ⟨_, _, hsource⟩, _, _⟩ := hR1
  intro i w
  have hz : rho i w 0 = 1 := by
    have h := ((hsource (i,w)).2.2.2 0 (mem_ball_self hr)).2.2.1
    simpa [norm_le_zero_iff, sub_eq_zero] using h
  refine rho_eq_one_of_norm_ge_one hr (hsource (i,w)).1 hz (fun g hg => ?_)
  by_contra! hlt
  obtain ⟨B, _, hB⟩ := hMark i w g hg hlt
  have hs := continuousOn_scalar_of_marked_majorant (norm_nonneg _) hlt (hShell i w g hg) hB
  obtain ⟨hA, hA0, hWard⟩ := hTestedWard i w g hg
  have hTested := hWard.of_summable_majorant (hUV i w g hg) (hShell i w g hg)
    ((summable_marked_scalar_majorant (norm_nonneg _) hlt).mul_left B) hB
  have hw : ((((w : ℤˣ) : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast Units.ne_zero w
  exact not_testedWardIdentity_of_continuous hR hw ((hUV i w g hg).add hs) hA hA0 hTested

/-- Close the exponent on the common native complex disc, the proof of Proposition 5.50 [`thm:sharp-source-flow`].
In the contraction branch the marked columns allow testing the pointwise sum
using the Ward comparison for the sum of tested shells. -/
theorem packet7C3_rho_eq_one_of_scalar_columns_and_testedWard {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} {r R : ℝ} (hR : 0 < R)
    {rho : ι → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc D r rho)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hUV : ∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R))
    (hShell : ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R))
    (hColumns : ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
      Nonempty (Packet7R1ScalarColumns (fun j => packet7C3ComplexDensity (D i) g j w)
        (S i w g) R))
    (hTestedWard : ∀ i w g, g ∈ ball (0 : ℂ) r →
      ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0 ∧
        TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g)) :
    ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r) := by
  apply p8Rho_eq_one_of_majorant_and_testedWard hR hR1 uv A S hUV hShell ?_ hTestedWard
  obtain ⟨_, ⟨_, hC, hsource⟩, _, _⟩ := hR1
  intro i w g hg hlt
  obtain ⟨M⟩ := hColumns i w g hg hlt
  exact M.marked_estimate hsource hC.le (i,w) hg

/-- Closing the exponent gives the half-rate at a real coupling.
The returned amplitude is in the oriented chirality of the same chart. -/
theorem packet7C3_halfRate_of_closed_multiplier {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} {r : ℝ} {rho : ι → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc D r rho)
    (hClosed : ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i (g : ℝ), |g| < r → ∃ b : Fin 2 → ℂ,
      (∀ ω, b ω ≠ 0 ∧ ‖b ω - 1‖ ≤ C * |g|) ∧
      ∀ j ω, ‖packet7C3Density (D i) g j
        (packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω)) - b ω‖ ≤
        C * |g| * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  classical
  obtain ⟨hr, C, hC, hsrc⟩ := hR1.real_halfRate
  let M := (1 + C * r) * C
  have hM : C ≤ M := by
    exact le_mul_of_one_le_left hC.le (le_add_of_nonneg_right (mul_nonneg hC.le hr.le))
  refine ⟨M, hC.trans_le hM, fun i g hg => ?_⟩
  have hgC : (g : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff] using hg
  let w (ω : Fin 2) := packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω)
  have h (ω : Fin 2) := ((hsrc i (w ω)).2 g hg).2.2.2.2
  choose b hb hclose e he using h
  refine ⟨b, fun ω => ⟨hb ω, (hclose ω).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))⟩,
    fun j ω => ?_⟩
  change ‖packet7C3Density (D i) g j (w ω) - b ω‖ ≤ _
  have hρ : rho i (w ω) g = 1 := hClosed i (w ω) hgC
  have hq : packet7C3Density (D i) g j (w ω) = b ω * (1 + e ω j) := by
    simpa [hρ] using (he ω j).1
  have hbnd : ‖b ω‖ ≤ 1 + C * r := by
    calc
      _ = ‖1 + (b ω - 1)‖ := by ring_nf
      _ ≤ 1 + ‖b ω - 1‖ := by simpa using norm_add_le (1 : ℂ) (b ω - 1)
      _ ≤ 1 + C * |g| := add_le_add le_rfl (hclose ω)
      _ ≤ _ := by gcongr
  rw [hq, mul_add, mul_one, add_sub_cancel_left, norm_mul]
  calc
    _ ≤ (1 + C * r) * (C * |g| * (2 : ℝ) ^ (-(j : ℝ) / 2)) :=
      mul_le_mul hbnd (he ω j).2 (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [M]; ring

/-- The coupling and the half-rate amplitude are attached to the same
selected chart and use the history's outgoing field units. -/
theorem packet7C3_selectedQClose_of_couplingSelection_and_closed_multiplier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) {r : ℝ}
    {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hR0 : Packet7C3NativeCouplingSelection (packet7C3SelectedChart P))
    (hR1 : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho)
    (hClosed : ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
        ∃ R : Packet8ReferenceDensityHistory (packet7C3SelectedChart P i),
          ∀ ell, |ell| < σ →
            |R.coupling ell| ≤ C * |ell| ∧
            Tendsto (R.quartic (R.coupling ell)) atTop (𝓝 ell) ∧
            (∀ ω, R.rawDensity (R.coupling ell) 0 ω ≠ 0) ∧
            ∃ b : Fin 2 → ℂ, (∀ ω, b ω ≠ 0 ∧ ‖b ω - 1‖ ≤ C * |ell|) ∧
              ∀ j ω, ‖R.density (R.coupling ell) j ω - b ω‖ ≤
                C * |ell| * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨σ, C₀, hσ, hC₀, hRead⟩ :=
    packet7C3SelectedReadouts_of_couplingSelection_and_oneSourceHalfRate P hR0 hR1.real_halfRate
  obtain ⟨C₁, hC₁, hQ⟩ := packet7C3_halfRate_of_closed_multiplier hR1 hClosed
  let C := max C₀ (C₁ * C₀)
  refine ⟨σ, C, hσ, hC₀.trans_le (le_max_left ..), fun i => ?_⟩
  obtain ⟨R, hR⟩ := hRead i
  refine ⟨R, fun ell hell => ?_⟩
  obtain ⟨hsmall, hg, hlim, hread⟩ := hR ell hell
  obtain ⟨b, hb, hq⟩ := hQ i (R.coupling ell) hg
  have hc : C₁ * |R.coupling ell| ≤ C * |ell| := by
    calc
      _ ≤ C₁ * (C₀ * |ell|) := mul_le_mul_of_nonneg_left hsmall hC₁.le
      _ = (C₁ * C₀) * |ell| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)
  refine ⟨hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)),
    hlim, fun ω => (hread ω).1, b, fun ω => ⟨(hb ω).1, (hb ω).2.trans hc⟩, fun j ω => ?_⟩
  rw [(hread ω).2 j]
  exact (hq j ω).trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-- The same selected history gives the half-rate at the cold scale when
the quartic limit is bounded by that scale. -/
theorem packet7C3_selectedColdQClose_of_couplingSelection_and_closed_multiplier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) {r B : ℝ} (hB : 0 < B)
    {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hR0 : Packet7C3NativeCouplingSelection (packet7C3SelectedChart P))
    (hR1 : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho)
    (hClosed : ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
        ∃ R : Packet8ReferenceDensityHistory (packet7C3SelectedChart P i),
          ∀ ell d, |ell| < σ → |ell| ≤ B * d →
            |R.coupling ell| ≤ C * d ∧
            Tendsto (R.quartic (R.coupling ell)) atTop (𝓝 ell) ∧
            (∀ ω, R.rawDensity (R.coupling ell) 0 ω ≠ 0) ∧
            ∃ b : Fin 2 → ℂ, (∀ ω, b ω ≠ 0 ∧ ‖b ω - 1‖ ≤ C * d) ∧
              ∀ j ω, ‖R.density (R.coupling ell) j ω - b ω‖ ≤
                C * d * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨σ, C, hσ, hC, hRead⟩ :=
    packet7C3_selectedQClose_of_couplingSelection_and_closed_multiplier P hR0 hR1 hClosed
  refine ⟨σ, C * B, hσ, mul_pos hC hB, fun i => ?_⟩
  obtain ⟨R, hR⟩ := hRead i
  refine ⟨R, fun ell d hell hd => ?_⟩
  obtain ⟨hg, hlambda, hraw, b, hb, hq⟩ := hR ell hell
  have hc : C * |ell| ≤ (C * B) * d := (mul_le_mul_of_nonneg_left hd hC.le).trans_eq (by ring)
  exact ⟨hg.trans hc, hlambda, hraw, b, fun ω => ⟨(hb ω).1, (hb ω).2.trans hc⟩,
    fun j ω => (hq j ω).trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

end TiltedIsing.Impl.Reference
