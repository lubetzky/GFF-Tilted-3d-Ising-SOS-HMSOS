-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVPeriod
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRestart
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Degree and coupling-order budget of the actual ordinary UV restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem ordinaryPinnedRestart_etvDist_tendsto
    {Y : Type*} [MeasurableSpace Y] (weight : Y → ℝ≥0∞)
    (hweight : ∀ x, 1 ≤ weight x) (U : VectorMeasure Y ℂ)
    (V : ℕ → VectorMeasure Y ℂ) {Q B : ℝ≥0∞}
    (hQ₀ : Q ≠ 0) (hQt : Q ≠ ⊤) (hBt : B ≠ ⊤)
    (h : ∀ M, Q * (∫⁻ y, weight y ∂(U - V M).variation) ≤ B * (3/4 : ℝ≥0∞)^M) :
    Tendsto (fun M => VectorMeasure.etvDist U (V M)) atTop (𝓝 0) := by
  let a := Q⁻¹ * B
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hQ₀) hBt
  have hb (M : ℕ) : VectorMeasure.etvDist U (V M) ≤ a * (3/4 : ℝ≥0∞)^M := by
    have hV : VectorMeasure.etvDist U (V M) ≤ ∫⁻ y, weight y ∂(U - V M).variation := by
      change (U - V M).variation univ ≤ _
      rw [← lintegral_one]
      exact lintegral_mono hweight
    refine hV.trans ?_
    have hm := mul_le_mul' (le_refl Q⁻¹) (h M)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hQ₀ hQt, one_mul, ← mul_assoc] at hm
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hlim := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr ha)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hb

/-- The signed coefficients carrying the full degree and order budget
are the same coefficients whose Haar-restored pairings sum to the
actual ordinary restart. The orderwise total-variation limit uses
these coefficients on the same compact width set. -/
theorem nativeOrdinaryUVRestart_signedMass_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    let Side := {T : ℝ // 1 ≤ T}
    ∃ κ > 0, ∃ d > 0, ∃ C > 0,
      ∃ (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → Side → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (Uplane : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) (η : ℝ≥0∞), 0 < η →
          ∀ᶠ T in (atTop : Filter Side), ∀ w : K,
            VectorMeasure.etvDist (U f hf β w T r) (Uplane f hf β w r) ≤ η) ∧
        (∀ (w : K) (T : Side) (u : ℂ), ‖u‖ < d →
          letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
          let A (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            ∑ α, ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
              ∂(U f hf α w T r).variation
            else 0
          (∑' f : ℕ, ENNReal.ofReal (a^f) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f (r+1)) ≤
              ENNReal.ofReal (C * ‖u‖)) ∧
        ∀ (G : AdaptedInfraredCutoffData) (hG : packet7InitialRadius G / 2 ∈ K),
          let P := packet7C3Parameters G
          let c := packet7InitialRadius G
          let s := c/2
          ∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ s*L),
          let T := s*L
          let side : Side := ⟨T, hSide⟩
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let w : K := ⟨s, hG⟩
          let α : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
          ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < d →
          ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
            HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) *
              ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T α u β
                (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
                ∂[ContinuousLinearMap.mul ℝ ℂ;
                  referenceUV_restoreCoefficient T (U u.card hu β w side (r+1))])
              ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  intro Side
  obtain ⟨κ, hκ, d, hd, C, hC, δ, hδ, U, Uplane, hU, hmass⟩ :=
    nativeUV_ordinaryPeriodMass_on_compact K hK hpos a ha
  obtain ⟨γ, hγ, H⟩ := nativeOrdinaryUVRestart_coord_hasSum_of_pinnedLimits K hK hpos
  refine ⟨κ, hκ, min d γ, lt_min hd hγ, C, hC, U, Uplane, ?_, ?_, ?_⟩
  · intro f hf β r η hη
    obtain ⟨_, _, _, hplane⟩ := hU f hf β
    exact hplane r η hη
  · intro w T u hu
    exact hmass w T u (hu.le.trans (min_le_left _ _))
  · intro G hG P c s L hL hSide T side w α g hg u hu
    obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier G
    let hT : 0 < T := mul_pos hs hL
    let periodPositive : Fact (0 < T) := ⟨hT⟩
    let j : Fin u.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
    let W β (M r : ℕ) :=
      nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β j
    have hLim (β : Fin u.card → Bool × Bool) (r : ℕ) :
        Tendsto (fun M : ℕ => VectorMeasure.etvDist (U u.card hu β w side (r+1))
          (W β M r)) atTop (𝓝 0) := by
      obtain ⟨B, hB, hcut, _⟩ := hU u.card hu β
      let weight (x : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :=
        nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
      let Q := ENNReal.ofReal δ ^ (r+1)
      refine ordinaryPinnedRestart_etvDist_tendsto (Q := Q) (B := B) weight
        (fun _ => nativeUVWeight_one_le κ hκ.le _) _ _ (pow_ne_zero _
          (ENNReal.ofReal_pos.mpr hδ).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hB ?_
      intro M
      exact (ENNReal.le_tsum (r+1)).trans (hcut w side top M)
    have hFin (β : Fin u.card → Bool × Bool) (r : ℕ) :
        IsFiniteMeasure (U u.card hu β w side (r+1)).variation := by
      obtain ⟨M, hM⟩ := ((hLim β r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
      let couplingNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
      have hW : IsFiniteMeasure (W β M r).variation :=
        topCoefficient_finiteVariation (r := r+1) T hT s hs
          (Hpot T hT hSide).continuous top 0 M Fin.elim0 β j
      exact finiteVariation_of_etvDist_lt_top _ (W β M r) hM
    exact H G hG L hL hs hSide k hk top (htop L hL) u hu
      (fun β r => U u.card hu β w side (r+1)) hFin hLim g (hg.trans_le (min_le_right _ _))

end TiltedIsing.Impl.Reference.Packet7R1
