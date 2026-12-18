-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
import TiltedIsing.Impl.RG.RouteBReferenceUVCharge
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness

public section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- The compact-width cutoff and volume limits give separate chirality
support for every UV coefficient used by the prescribed reference run.
The zero-activity ordinary term is empty even before taking limits. -/
theorem routeBReferenceOrders_neutral_of_compactLimits
    {K : Set ℝ} (hpos : K ⊆ Set.Ioi 0) (V : K → RouteBReferenceOrders)
    (hV : ∀ f m hf χ α,
      let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
      ∃ (U : K → Set.Ici (1 : ℝ) → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        (C δ : ℝ≥0∞), C ≠ ⊤ ∧ 0 < δ ∧
        (∀ (w : K) (L : Set.Ici (1 : ℝ)) top M,
          let hL := zero_lt_one.trans_le L.property
          letI : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α j)) ≤
              C * (3/4 : ℝ≥0∞)^M) ∧
        (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter (Set.Ici (1 : ℝ))), ∀ w : K,
          VectorMeasure.etvDist (U w L r) (V w f m hf χ α r) ≤ η))
    (w : K) (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (ω : Bool)
    (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0)
    (r : ℕ) : V w f m hf χ α r = 0 := by
  obtain ⟨U, C, δ, hC, hδ, hCut, hVol⟩ := hV f m hf χ α
  let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have hplane (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
        VectorMeasure.etvDist (U w L r) (V w f m hf χ α r) ≤ ε :=
    (hVol r ε hε).mono fun L h => h w
  by_cases hOcc : 0 < r + m
  · exact routeBReferenceUVCoefficient_eq_zero_of_compactLimits hOcc w
      (hpos w.property) top χ α j ω hα (U w) _ C δ hC hδ
      (fun L M => hCut w L top M) hplane
  · obtain rfl : r = 0 := by omega
    obtain rfl : m = 0 := by omega
    have hPer (L : Set.Ici (1 : ℝ)) : U w L 0 = 0 := by
      let hL : 0 < L.val := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      have h := packet7C3Seed_orderCutoff_tendsto_of_geometric (U w L)
        (fun M k => nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M k χ α j)
        hδ hC (hCut w L top) 0
      have hzero (M : ℕ) :
          nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M 0 χ α j = 0 :=
        nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources L w hL
          (hpos w.property) top 0 M χ α j
      change Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L 0)
        (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M 0 χ α j))
        atTop (𝓝 0) at h
      simp only [hzero] at h
      exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp
        (tendsto_nhds_unique tendsto_const_nhds h)
    have hLim : Tendsto (fun _ : Set.Ici (1 : ℝ) =>
        VectorMeasure.etvDist 0 (V w f 0 hf χ α 0)) atTop (𝓝 0) :=
      ENNReal.tendsto_nhds_zero.mpr (by simpa only [hPer] using hplane)
    exact ((VectorMeasure.etvDist_eq_zero_iff _ _).mp
      (tendsto_nhds_unique tendsto_const_nhds hLim)).symm

end TiltedIsing.Impl.RG.Packet3
