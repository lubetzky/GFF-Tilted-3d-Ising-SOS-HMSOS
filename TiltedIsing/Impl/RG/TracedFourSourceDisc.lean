-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.RG.ReferenceTerminalTailSmall
import TiltedIsing.Impl.RG.ReferenceTerminalTailRepairedClause
import Mathlib.Tactic

/-! # Common-disc placement for the tested shells -/

public section

open Filter
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ContDiff NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- A cold bound below the smaller radius places the same physical coupling
in the UV germ ball and the receiving vacuum ball. -/
theorem packet8_coupling_mem_uv_and_receiving_discs_of_cold
    {g B Rv : ℝ} {Ru : ℝ≥0}
    (hg : |g| ≤ B) (hCold : B < min (Ru : ℝ) Rv) :
    ‖(g : ℂ)‖₊ < Ru ∧ (g : ℂ) ∈ Metric.ball (0 : ℂ) Rv := by
  have h := hg.trans_lt hCold
  refine ⟨NNReal.coe_lt_coe.mp ?_, ?_⟩
  · rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
    exact h.trans_le (min_le_left _ _)
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact h.trans_le (min_le_right _ _)

/-- Tested four-source regularity in the atomic binder, at the physical coupling
on the same chart as the period-uniform UV and receiving vacuum discs. -/
theorem packet8_atomicShellRegularity_of_common_discs
    {B Rv : ℝ} {Ru : ℝ≥0}
    (hCold : B < min (Ru : ℝ) Rv)
    (D : AdaptedInfraredCutoffData) (g r : ℝ) (hg : |g| ≤ B)
    (hUV : ∀ (g : ℝ), ‖(g : ℂ)‖₊ < Ru →
      (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
      ∀ {m : ℕ} {r' : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r' J → ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
          AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0)
    (hVac : ∀ k, ∀ᶠ L : ℝ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) Rv,
      nativeReceivingVacuum D z L k ≠ 0) :
    ∀ j J₁ J₂, (J₁, J₂) ∈ packet8TestPairs r →
      ∀ᶠ L : ℝ in atTop, ContDiffAt ℂ 2 (fun t : Fin 4 → ℂ =>
        packet8SignedShellScalar D g (packet8FourProfiles J₁ J₂) j L t) 0 := by
  obtain ⟨hRu, hRv⟩ := packet8_coupling_mem_uv_and_receiving_discs_of_cold hg hCold
  intro j J₁ J₂ hPair
  have hPair' : (J₁, J₂) ∈ packet9FourierSupportedPairs r :=
    packet8TestPairs_subset_fourierSupportedPairs r hPair
  have hFour : Packet9FourierSupportedIn r (packet8FourProfiles J₁ J₂) :=
    packet9FourierSupportedIn_four hPair'
  exact (hUV g hRu (fun k => (hVac k).mono fun _ h => h _ hRv) hFour j).mono
    fun _ h => h.contDiffAt

end TiltedIsing.Impl.RG.Weak51
