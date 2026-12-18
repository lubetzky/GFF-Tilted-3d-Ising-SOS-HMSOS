-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedEvaluatedVolume
public import TiltedIsing.Impl.Reference.C3SeedCompactVolume
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartMeasures
import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import Mathlib.Tactic

/-! # Volume convergence to the same plane measures as the sampled restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The period measures used to construct the sampled seed agree order
by order with the measures carrying the compact native mass bound.
The evaluated volume limit therefore uses the supplied plane family. -/
theorem packet7C3Seed_sameFamily_evaluatedVolume_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (top : NativeUVC3TopDilation) :
    let Side := {L : ℝ // 1 ≤ L}
    let X (f : ℕ) := (Fin f ⊕ Fin 0) → ℝ × ℝ
    ∃ γ > 0, ∀ (w : K) (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool)
      (U : Side → ℕ → VectorMeasure (X f) ℂ) (V : ℕ → VectorMeasure (X f) ℂ),
      (∀ (L : Side) r,
        let hL := zero_lt_one.trans_le L.property
        letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
        Tendsto (fun M : ℕ => VectorMeasure.etvDist (U L r)
          (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β
            (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) →
      (∀ r, Tendsto (fun L : Side => VectorMeasure.etvDist (U L r) (V r)) atTop (𝓝 0)) →
      (∀ L r, IsFiniteMeasure (U L r).variation) ∧
      (∀ r : ℕ, ∀ᵐ x ∂(V (r+1)).variation, x (.inl ⟨0, by omega⟩) = 0) ∧
      ∀ u : ℂ, ‖u‖ < γ →
      ∃ (hU : ∀ L, (∑' r : ℕ, (u^(r+1) • U L (r+1)).variation univ) ≠ ⊤)
        (hV : (∑' r : ℕ, (u^(r+1) • V (r+1)).variation univ) ≠ ⊤),
        Tendsto (fun L : Side => VectorMeasure.etvDist
          (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • U L (r+1)) (hU L))
          (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V (r+1)) hV)) atTop (𝓝 0) := by
  intro Side X
  obtain ⟨γ, hγ, C, S, _, hS, _, hMass⟩ :=
    packet7C3OrdinaryPinnedUV_orderBounds_on_compact K hK hpos top
  refine ⟨γ, hγ, ?_⟩
  intro w f hf β U V hCut hVol
  let pin : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
  let W (L : Side) (M r : ℕ) :=
    let hL := zero_lt_one.trans_le L.property
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β pin
  have hEq (L : Side) (r : ℕ) : U L r = S w L f hf β r :=
    eq_of_etvDist_cutoffLimits _ _ (fun M => W L M r) (hCut L r) (hS w L f hf β r)
  have hBound (L : Side) (r : ℕ) : (ENNReal.ofReal γ)^r * (U L r).variation univ ≤
      ENNReal.ofReal C := by
    rw [hEq L r]
    exact hMass w L f hf β r
  have hγ₀ : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  refine ⟨fun L r => ⟨?_⟩, ?_, ?_⟩
  · exact ENNReal.lt_top_of_mul_ne_top_right
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBound L r)) (pow_ne_zero _ hγ₀)
  · intro r
    let sideNonempty : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
    have hVol' : Tendsto (fun L : Side => VectorMeasure.etvDist (V (r+1)) (U L (r+1)))
        atTop (𝓝 0) := by simpa only [VectorMeasure.etvDist_comm (V (r+1))] using hVol (r+1)
    apply packet7C3Seed_ae_of_tendsto_etvDist atTop (fun L : Side => U L (r+1)) (V (r+1)) hVol'
    exact Eventually.of_forall fun L => by
      apply packet7C3Seed_ae_of_tendsto_etvDist atTop (fun M => W L M (r+1)) (U L (r+1))
        (hCut L (r+1))
      let hL : 0 < L.val := zero_lt_one.trans_le L.property
      let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
      let couplingOrder : Nonempty (Fin (r+1+0)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨_, _, _, _, _, _, hPotential⟩ :=
        nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
      exact Eventually.of_forall fun M =>
        nativeUVC3TopCoefficient_pin_ae (r := r+1) L w hL (hpos w.property)
          (hPotential L hL L.property).continuous top 0 M Fin.elim0 β pin
  · intro u hu
    let sideNonempty : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
    have hu' : ‖u‖ₑ < ENNReal.ofReal γ := by
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hγ]
      exact hu
    exact packet7C3SeedSeries_evaluatedVolume_of_orderBound (atTop : Filter (Ici (1 : ℝ)))
      (fun L r => U L (r+1)) (fun r => V (r+1)) u ENNReal.ofReal_ne_top hu'
      ENNReal.ofReal_ne_top (fun L r => hBound L (r+1)) (fun r => hVol (r+1))

/-- The coefficient estimates returned by the sampled ordinary seed
give the evaluated volume limit on those same measures. The compact
coupling reserve is chosen before the width and the ordered labels. -/
theorem packet7C3Seed_sameFamily_evaluatedVolume_of_geometricCutoff
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    let Side := {L : ℝ // 1 ≤ L}
    let X (f : ℕ) := (Fin f ⊕ Fin 0) → ℝ × ℝ
    ∃ γ > 0, ∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool)
      (U : K → Side → ℕ → VectorMeasure (X f) ℂ)
      (V : K → ℕ → VectorMeasure (X f) ℂ)
      (A δ : ℝ≥0∞), A ≠ ⊤ → 0 < δ →
      (∀ (w : K) (L : Side) top M,
        let hL := zero_lt_one.trans_le L.property
        letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
        (∑' r, δ^r * VectorMeasure.etvDist (U w L r)
          (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β
            (.inl ⟨0, by omega⟩))) ≤ A * (3/4 : ℝ≥0∞)^M) →
      (∀ r ε, 0 < ε → ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
        VectorMeasure.etvDist (U w L r) (V w r) ≤ ε) →
      ∀ w : K, (∀ L r, IsFiniteMeasure (U w L r).variation) ∧
        (∀ r : ℕ, ∀ᵐ x ∂(V w (r+1)).variation, x (.inl ⟨0, by omega⟩) = 0) ∧
        ∀ u : ℂ, ‖u‖ < γ →
        ∃ (hU : ∀ L, (∑' r : ℕ, (u^(r+1) • U w L (r+1)).variation univ) ≠ ⊤)
          (hV : (∑' r : ℕ, (u^(r+1) • V w (r+1)).variation univ) ≠ ⊤),
          Tendsto (fun L : Side => VectorMeasure.etvDist
            (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • U w L (r+1)) (hU L))
            (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V w (r+1)) hV)) atTop (𝓝 0) := by
  intro Side X
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨γ, hγ, H⟩ := packet7C3Seed_sameFamily_evaluatedVolume_on_compact K hK hpos top
  refine ⟨γ, hγ, ?_⟩
  intro f hf β U V A δ hA hδ hCutoff hVolume w
  apply H w f hf β (U w) (V w)
  · intro L r hL
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    exact packet7C3Seed_orderCutoff_tendsto_of_geometric (U w L) _
      hδ hA (hCutoff w L top) r
  · intro r
    exact ENNReal.tendsto_nhds_zero.mpr fun ε hε =>
      (hVolume r ε hε).mono fun _ hL => hL w

end TiltedIsing.Impl.Reference
