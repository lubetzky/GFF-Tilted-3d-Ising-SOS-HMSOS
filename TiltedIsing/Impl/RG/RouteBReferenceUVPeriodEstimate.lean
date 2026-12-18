-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUVWardSeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow

import TiltedIsing.Impl.RG.SelectedUVScalarWardReadout
import TiltedIsing.Impl.RG.UVScalarSupportedCompact
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV
import TiltedIsing.Impl.RG.UVSchwartzScalarSeriesCompact
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

/-! # The reference ultraviolet period bound from the spatial tests -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The small coupling threshold is uniform over the compact scale range
and the positive discriminant bound. A common integrated and supremum budget of the
actual periodized Ward tests gives the UV bound at large period
after the upper cutoff has been removed. -/
theorem packet9ReferenceUVScalarAt_scaled_le_of_WardProfileBudgets
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    let s := packet7InitialRadius D / 2
    ∀ g : ℝ, ‖(g : ℂ)‖₊ < R →
      ∀ q : ℕ, ∀ A : ℝ, 0 ≤ A → ∃ C ≥ (0 : ℝ),
        ∀ (J : Fin (q+3) → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
          Packet9FourierSupportedIn r J → ∀ k : ℝ, 0 < k →
          let a L i (ω : ℤˣ) := packet7C3WardPeriodizedFourier D L
            (packet9BareProfileFourier J (fun _ => 1) i ω)
          (∀ᶠ L : ℝ in atTop, ∃ hL : 0 < L,
            ∃ S : Fin (q+3) → ℤˣ → Finset (ℤ × ℤ),
              letI : Fact (0 < s*L) := ⟨mul_pos (packet7C3PositionScale_pos D) hL⟩
              let test i ω := packet7C3WardSpatialProfile (s*L) (S i ω) (a L i ω)
              (∀ i ω z, z ∉ S i ω → a L i ω z = 0) ∧
              (∀ ω, (∫⁻ x, ‖test 0 ω x‖ₑ ∂volume) ≤ ENNReal.ofReal (A*k)) ∧
              (∀ i ω x, ‖test i ω x‖ ≤ A/k)) →
          ∀ᶠ L : ℝ in atTop, ‖packet9UVScalarAt D g J L‖ ≤ C * k ^ (2 - ((q+3 : ℕ) : ℝ)) := by
  let K := Icc lo hi
  have hPos : K ⊆ Ioi 0 := fun _ h => hlo.trans_le h.1
  have hSmooth := packet9UV_compactSmoothedPairBound K isCompact_Icc hPos ε hε hsmall
  obtain ⟨R₁, hR₁, hSeries⟩ :=
    packet9UV_schwartzScalarSeries_on_compact_of_smoothedPairing hlo hd₀ ε hε hsmall hSmooth
  obtain ⟨R₂, hR₂, hLimit⟩ :=
    packet9UVScalar_supported_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨γ, hγ, hTest⟩ := packet9UV_finiteWardScalarGroups_scaled_le_on_compact
    K isCompact_Icc hPos ε hε hsmall
  let R₃ := Real.toNNReal (γ * d₀)
  have hR₃ : 0 < R₃ := Real.toNNReal_pos.mpr (mul_pos hγ hd₀)
  refine ⟨min R₁ (min R₂ R₃), lt_min hR₁ (lt_min hR₂ hR₃), ?_⟩
  intro D hWidth hDisc s g hg q A hA
  let P := packet7C3Parameters D
  have hs : 0 < s := hPos hWidth
  have hDiscPos : 0 < P.discriminant := hd₀.trans_le hDisc
  have hg₁ := hg.trans_le (min_le_left _ _)
  have hg₂ := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃ := hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgTest : ‖(g : ℂ) / (P.discriminant : ℂ)‖ ≤ γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hDiscPos.le, div_le_iff₀ hDiscPos]
    have h : ‖(g : ℂ)‖ < (R₃ : ℝ) := NNReal.coe_lt_coe.mpr hg₃
    change _ < (Real.toNNReal (γ * d₀) : ℝ) at h
    rw [Real.coe_toNNReal _ (mul_nonneg hγ.le hd₀.le)] at h
    simpa only [Complex.norm_real] using
      h.le.trans (mul_le_mul_of_nonneg_left hDisc hγ.le)
  obtain ⟨C, hC, hEstimate⟩ := hTest D hWidth g hgTest q A hA
  refine ⟨C, hC, ?_⟩
  intro J r hJ k hk a hProfile
  have hCut := hLimit D hWidth hDisc hJ g hg₂
  obtain ⟨_, j₀, hj₀, top, hTop⟩ := packet7C3_selectedTopCarrier D
  filter_upwards [hProfile, hCut, eventual_admissible_period D] with L hProfileL hCutL hL
  obtain ⟨hLp, hSide⟩ := hL
  obtain ⟨_, S, hS, hAnchor, hSup⟩ := hProfileL
  letI : Fact (0 < s*L) := ⟨mul_pos hs hLp⟩
  obtain ⟨δ, hδ, hp⟩ := hSeries D hWidth hDisc hLp hSide J (packet9InitialDensity D g)
  apply le_of_tendsto hCutL.2.norm
  filter_upwards [hp, eventually_ge_atTop (j₀+2)] with N hN hLarge
  obtain ⟨p, hDiag, hSum⟩ := hN
  let M := (N-j₀-1).toNat
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMN : (M : ℤ)+j₀+1 = N := by dsimp [M]; omega
  have hWard := packet9UVScalarDFAt_hasSum_wardOrders_of_vacuumSeries D g hLp N
    (by omega : 0 < q+3) J hg₁ δ hδ p hSum hDiag
  rw [← hMN] at hWard
  rw [← hMN, ← hWard.tsum_eq]
  exact (hEstimate L hLp hSide j₀ hj₀ top M hM (hTop L hLp M) k hk S (a L) hS hAnchor hSup).2

end TiltedIsing.Impl.RG.Weak51
end
