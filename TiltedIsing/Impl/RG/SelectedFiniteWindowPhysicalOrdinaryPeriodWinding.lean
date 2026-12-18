-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapChecklist
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation

/-! # The physical winding comparison after cutoff removal -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A vanishing fixed-depth winding price survives the UV cutoff on the
same aligned ordinary words. The auxiliary period limit then gives the
physical period limit of those words. -/
theorem stagedOrdinaryPhysicalCutoffPeriod_of_winding_and_auxiliary
    (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (j : ℕ) (q : SectorWord 0) (hq : 0 < q.1)
    (u v : ∀ (L : ℝ), 0 < L → ℕ → ℕ → ∀ p : SectorWord 0, VM p.1 0)
    (U V : ℝ → VM q.1 0) (Y : VM q.1 0) (e : ℝ → ℝ≥0∞)
    (he : Tendsto e atTop (𝓝 0)) :
    let T (L : ℝ) := packet7InitialRadius D/2*L
    let R := stagedScale j
    let mass (L : ℝ) (μ : VM q.1 0) :=
      if hL : 0 < L then
        letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
      else 0
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N : ℕ in atTop, stagedOrdinaryInputDefect ⟨D,L,hL,N⟩ κ ρ (u L hL N) (v L hL N) j ≤ e L) ∧
      Tendsto (fun N => VectorMeasure.etvDist (u L hL N j q) (U L)) atTop (𝓝 0) ∧
      Tendsto (fun N => VectorMeasure.etvDist (v L hL N j q) (V L)) atTop (𝓝 0)) →
    Tendsto (fun L => mass L (V L - Y)) atTop (𝓝 0) →
    Tendsto (fun L => mass L (U L - Y)) atTop (𝓝 0) := by
  intro T R mass hCut hPeriod
  let d := selectedPlaneDirections ∘ q.2.1
  let c := ENNReal.ofReal (ρ^q.1 * (Real.sqrt R)^q.1 * R^(ordinaryJetOrder d) / R^2)
  have hR := stagedScale_pos j
  have hc : c ≠ 0 := by
    change (ENNReal.ofReal (ρ^q.1 * (Real.sqrt R)^q.1 * R^(ordinaryJetOrder d) / R^2)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hPrice : ∀ᶠ L : ℝ in atTop, mass L (U L - Y) ≤ c⁻¹ * e L + mass L (V L - Y) := by
    filter_upwards [hCut,eventually_gt_atTop (0 : ℝ)] with L hCut hL
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    let u' (N : ℕ) := u L hL N j q
    let v' (N : ℕ) := v L hL N j q
    obtain ⟨hDef,hu,hv⟩ := hCut hL
    have hDiff : Tendsto (fun N => VectorMeasure.etvDist (u' N - v' N) (U L - V L)) atTop (𝓝 0) := by
      have h := hu.add hv
      rw [add_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun N => ?_
      change (u' N - v' N - (U L - V L)).variation univ ≤
        (u' N - U L).variation univ + (v' N - V L).variation univ
      rw [show u' N - v' N - (U L - V L) = (u' N - U L) - (v' N - V L) by abel]
      exact VectorMeasure.variation_sub_le univ
    have hNative : ∀ᶠ N : ℕ in atTop, nativeJetMass (T L) κ ρ R R d (u' N - v' N) ≤ e L := by
      filter_upwards [hDef] with N hN
      exact (ENNReal.le_tsum (f := fun p : SectorWord 0 => nativeJetMass (T L) κ ρ R R
        (selectedPlaneDirections ∘ p.2.1) ((u L hL N j - v L hL N j) p)) q).trans hN
    have hMass := nativeJetMass_limit_le_of_fixedTorus_etvDist hq (T L) κ ρ R d
      (fun N => u' N - v' N) (U L - V L) (e L) hNative hDiff
    have hScale : nativeJetMass (T L) κ ρ R R d (U L - V L) = c * mass L (U L - V L) := by
      simp only [nativeJetMass,mass,dite_eq_left hL,add_zero,c]
      rfl
    rw [hScale] at hMass
    have hWind : mass L (U L - V L) ≤ c⁻¹ * e L := by
      have h := mul_le_mul' (le_refl c⁻¹) hMass
      rwa [← mul_assoc,ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top,one_mul] at h
    have hTriangle : mass L (U L - Y) ≤ mass L (U L - V L) + mass L (V L - Y) := by
      rw [show U L - Y = (U L - V L) + (V L - Y) by abel]
      simp only [mass,dite_eq_left hL]
      exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
    exact hTriangle.trans (add_le_add hWind le_rfl)
  have hUpper := (ENNReal.Tendsto.const_mul he (Or.inr (ENNReal.inv_ne_top.mpr hc))).add hPeriod
  rw [mul_zero,zero_add] at hUpper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (.of_forall fun _ => bot_le) hPrice

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
