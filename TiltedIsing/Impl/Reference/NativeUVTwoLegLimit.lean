-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVMarkedPeriodMass
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # Compatibility of the pinned UV mass and volume limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Each positive-degree component of the source-pinned UV endpoint has
the plane limit of the corresponding C.3 coefficient, order by order. -/
theorem nativeUVMarked_tendsto_of_cutoffLimits
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (t : NativeUVC3TopDilation)
    (w : K) {f : ℕ} (hf : 2 ≤ f) (χ : Fin 1 → Bool) (β : Fin f → Bool × Bool) (r : ℕ)
    (U : Ici (1 : ℝ) → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hU : ∀ L : Ici (1 : ℝ),
      let hL : 0 < L.val := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M => VectorMeasure.etvDist (U L)
        (nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r χ β (.inr 0))) atTop (𝓝 0)) :
    ∃ V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ,
      Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ, hκ, γ, hγ, h⟩ :=
    nativeUVC3Top_positiveCoefficient_iterated_on_compact K hK hpos ε hε hsmall t
  obtain ⟨Q, V, A, hA, hcut, hvol⟩ := h 0 1 f hf χ β (.inr 0)
  have he (L : Ici (1 : ℝ)) : U L = Q w L r := by
    let hL : 0 < L.val := zero_lt_one.trans_le L.property
    letI : Fact (0 < L.val) := ⟨hL⟩
    let W M := nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r χ β (.inr 0)
    let q := (ENNReal.ofReal γ)^r
    have hq : q ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
    have hqt : q ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hterm (M : ℕ) : VectorMeasure.etvDist (Q w L r) (W M) ≤
        q⁻¹ * A * (3/4 : ℝ≥0∞)^M := by
      have hterm := (ENNReal.le_tsum r).trans (hcut w L t M (Nat.zero_le M))
      simp only [Nat.sub_zero] at hterm
      have hpay : q * VectorMeasure.etvDist (Q w L r) (W M) ≤ A * (3/4 : ℝ≥0∞)^M := by
        change q * (∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x)
          ∂(Q w L r - W M).variation) ≤ _ at hterm
        refine (mul_le_mul' le_rfl ?_).trans hterm
        unfold VectorMeasure.etvDist
        rw [← lintegral_one]
        exact lintegral_mono fun _ => nativeUVWeight_one_le κ hκ.le _
      have hp := mul_le_mul' (le_rfl (a := q⁻¹)) hpay
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hq hqt, one_mul, ← mul_assoc] at hp
    have hθ : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hlim : Tendsto (fun M => q⁻¹ * A * (3/4 : ℝ≥0∞)^M) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ)
        (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hq) hA))
    have hl : Tendsto (fun M => VectorMeasure.etvDist (Q w L r) (W M)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hterm
    have hh := (hU L).add hl
    rw [add_zero] at hh
    have hz : VectorMeasure.etvDist (U L) (Q w L r) ≤ 0 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hh
      exact Eventually.of_forall fun M => by
        change VectorMeasure.etvDist (U L) (Q w L r) ≤
          VectorMeasure.etvDist (U L) (W M) + VectorMeasure.etvDist (Q w L r) (W M)
        rw [VectorMeasure.etvDist_comm (Q w L r) (W M)]
        exact VectorMeasure.etvDist_triangle (U L) (W M) (Q w L r)
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (le_antisymm hz bot_le)
  refine ⟨V w r, tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, ?_⟩⟩
  intro a ha
  obtain ⟨η, hη, hηa⟩ := exists_between ha
  exact (hvol r η hη).mono fun L hL => he L ▸ (hL w).trans_lt hηa

/-- The degree-two specialization gives the input to the lowest-mode probe. -/
theorem nativeUVMarkedTwoLeg_tendsto_of_cutoffLimits
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (t : NativeUVC3TopDilation)
    (w : K) (χ : Fin 1 → Bool) (β : Fin 2 → Bool × Bool) (r : ℕ)
    (U : Ici (1 : ℝ) → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hU : ∀ L : Ici (1 : ℝ),
      let hL : 0 < L.val := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M => VectorMeasure.etvDist (U L)
        (nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r χ β (.inr 0))) atTop (𝓝 0)) :
    ∃ V : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ,
      Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0) :=
  nativeUVMarked_tendsto_of_cutoffLimits K hK hpos t w le_rfl χ β r U hU

end TiltedIsing.Impl.Reference.Packet7R1
