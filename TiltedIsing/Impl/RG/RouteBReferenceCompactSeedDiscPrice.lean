-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactSamplingGeometry

/-! # The sampled degree price on the compact Route B seed -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun

/-- A fixed positive UV spatial exponent permits the sampled degree price
to be chosen before the UV degree weight on the compact selection. -/
theorem routeBSelected_seedDiscMass_of_compactRows_at_price
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (bWide η widthFloor : ℝ) (hb : 0 < bWide) (hbπ : 2*bWide < Real.pi)
    (hη : 0 < η) (hw : 0 < widthFloor) :
    ∃ cap > 0, ∀ (τ ρ : ℝ), 0 ≤ τ → τ ≤ cap → 0 < ρ →
      ∃ a > 0, ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let A := movingNativeChart (P.O i.1 i.2)
        let σ := infraredScale D.shell 0
        widthFloor ≤ packet7InitialRadius D / 2 →
        ∀ (g : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
          (price γ : ℝ), 0 < price →
        ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 →
        ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
        (∀ f hf χ α r, ∀ᵐ u ∂(V f 1 hf χ α r).variation, u (.inl ⟨0, by omega⟩) = 0) →
        (∑' f : ℕ, ENNReal.ofReal (a^f * price) * ∑' r : ℕ, ENNReal.ofReal (γ^r) *
          (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
            (fun χ α => V f 1 hf χ α r) else 0)) < ⊤ →
        ∀ e : Fin 3,
          let X := (routeBRestoreInitialOrdinaryQuartic A g
            (routeBOrientedTaylorRun A bWide g c V hfin)).toPrimitive
          Summable fun z : HmsosSampledSourceCoefficient =>
            hmsosSampledSourceDiscWeight τ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖ := by
  let floor := min s.val bWide
  let L := max 1 (8 * support / s.val)
  obtain ⟨B, κ₀, hB, hκ₀, hRows⟩ := routeBReferenceUVMeasure_oneSourceMass_le_of_radiusFloor
    floor η L (lt_min s.property hb) hη (le_max_left ..)
  refine ⟨2 * κ₀ / Real.sqrt (s.val / 2), by positivity [s.property], ?_⟩
  intro τ ρ hτ hCap hρ
  let a := B * (2 * ρ * ((s.val / 2) / widthFloor))
  refine ⟨a, by positivity [s.property], ?_⟩
  intro i D A σ hWidth g c V hfin price γ hPrice hDiv hg hPin hMass e X
  obtain ⟨hRadius, hMap⟩ := routeB_selectedChart_samplingGeometry_zero P i
  obtain ⟨ha', hK, hSample⟩ := hRows a price (by positivity [s.property]) hPrice
  have hσ : σ = s.val / 2 := packet7W4_selectedChart_infraredScale_zero P i
  have hσPos : 0 < σ := hσ ▸ half_pos s.property
  have hRate : τ * Real.sqrt σ ≤ 2 * κ₀ := by
    rw [hσ]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (half_pos s.property))).mp hCap
  have hSampleFinite := hSample D bWide ((min_le_left ..).trans hRadius) (min_le_right ..)
    hbπ hMap κ₀ τ σ hκ₀.le le_rfl hτ hσPos.le hRate g V
    (fun f hf χ α => hfin f 1 hf χ α) γ hg hPin _ le_rfl
  have hPriceLe : ρ ≤ (a / B) * ((packet7InitialRadius D / 2) / σ) / 2 := by
    have hUnit : (σ / widthFloor) * ((packet7InitialRadius D / 2) / σ) =
        (packet7InitialRadius D / 2) / widthFloor := by
      field_simp [hσPos.ne', hw.ne']
    have h₁ : 1 ≤ (packet7InitialRadius D / 2) / widthFloor := (one_le_div hw).mpr hWidth
    rw [show a / B = 2 * ρ * (σ / widthFloor) by
      dsimp only [a]
      rw [hσ, mul_comm B, mul_div_cancel_right₀ _ hB.ne'], mul_assoc, hUnit]
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * ρ by positivity)]
  exact routeBRestoredInitialOrdinaryQuartic_seedDiscMass_of_sampledRows
    A bWide g c V hfin τ ρ (a / B) hρ ha' e hPriceLe hDiv
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK)
      hMass.ne) hSampleFinite)

end TiltedIsing.Impl.RG.Packet3
