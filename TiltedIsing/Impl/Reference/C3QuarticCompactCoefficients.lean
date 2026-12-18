-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # Total variation of the positive orders of the ordinary C.3 quartic -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The compact-width quartic cutoff and volume limits use the same
pinned measures. Orders at least two have a geometric mass bound from
the unit empty band. The cutoff limit uses every top dilation. -/
theorem nativeUVC3Top_ordinaryQuarticLimits_on_compact_allTop
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ β : Fin 4 → Bool × Bool,
      let Side := {L : ℝ // 1 ≤ L}
      let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
      ∃ (U : K → Side → ℕ → VectorMeasure X ℂ)
        (V : K → ℕ → VectorMeasure X ℂ) (A : ℝ≥0∞), A ≠ ⊤ ∧
        (∀ (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ), 0 < r →
          let hL := zero_lt_one.trans_le L.property
          let _ : Fact (0 < L.val) := ⟨hL⟩
          IsFiniteMeasure (U w L r).variation ∧
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
            atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), 0 < r →
          IsFiniteMeasure (V w r).variation ∧
          Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r)) atTop (𝓝 0)) ∧
        (∀ (w : K) (L : Side) (r : ℕ), 2 ≤ r →
          (U w L r).variation Set.univ ≤ A / ENNReal.ofReal γ^r) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_planeDiagonal_on_compact K hK hpos ε hε hsmall ⟨1, by norm_num⟩
  refine ⟨γ,hγ,?_⟩
  intro β Side X
  obtain ⟨U,V,A,hA,hCut,hVol,_⟩ := H 4 0 (by omega) Fin.elim0 β (.inl 0)
  let hp (L : Side) : 0 < L.val := zero_lt_one.trans_le L.property
  let W (w : K) (L : Side) (t : NativeUVC3TopDilation) (M r : ℕ) :=
    let periodPositive : Fact (0 < L.val) := ⟨hp L⟩
    nativeUVC3TopCoefficient L w (hp L) (hpos w.property) t 0 M r Fin.elim0 β (.inl 0)
  let d (r : ℕ) := ENNReal.ofReal γ^r
  have hd (r : ℕ) : d r ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hdt (r : ℕ) : d r ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let θ : ℝ≥0∞ := 3/4
  have hθ : θ < 1 := by norm_num [θ, ENNReal.div_lt_iff]
  have hBound (w : K) (L : Side) (t : NativeUVC3TopDilation) (M r : ℕ) :
      VectorMeasure.etvDist (U w L r) (W w L t M r) ≤ (d r)⁻¹*A*θ^M := by
    let periodPositive : Fact (0 < L.val) := ⟨hp L⟩
    have h := (ENNReal.le_tsum r).trans (hCut w L t M)
    have hVar : VectorMeasure.etvDist (U w L r) (W w L t M r) ≤
        ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U w L r - W w L t M r).variation := by
      unfold VectorMeasure.etvDist
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have hb := mul_le_mul' (le_rfl (a := (d r)⁻¹)) ((mul_le_mul' (le_rfl (a := d r)) hVar).trans h)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (hd r) (hdt r), one_mul, ← mul_assoc] at hb
  have hUV (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ) :
      Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r) (W w L top M r)) atTop (𝓝 0) := by
    have hc : (d r)⁻¹*A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hd r)) hA
    have hm := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hc)
    rw [mul_zero] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun M => hBound w L top M r)
  have hPot (w : K) (L : Side) [Fact (0 < L.val)] :
      Continuous (nativeUVTorusPotential L w (hp L) (hpos w.property)) := by
    obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
    exact (H L (hp L) L.property).continuous
  have hUf (w : K) (L : Side) (r : ℕ) (hr : 0 < r) :
      IsFiniteMeasure (U w L r).variation := by
    let periodPositive : Fact (0 < L.val) := ⟨hp L⟩
    let couplingNonempty : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
    let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    obtain ⟨M,hM⟩ := ((hUV w L top r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    let finiteCutoff : IsFiniteMeasure (W w L top M r).variation :=
      topCoefficient_finiteVariation (r := r) L (hp L) w (hpos w.property)
        (hPot w L) top 0 M Fin.elim0 β (.inl 0)
    exact finiteVariation_of_etvDist_lt_top _ _ hM
  have hPlane (w : K) (r : ℕ) :
      Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ h => (not_lt_zero h).elim, fun a ha => ?_⟩
    have hmin : min 1 (a/2) < a := by
      by_cases h : a = ⊤
      · exact (min_le_left _ _).trans_lt (h ▸ ENNReal.one_lt_top)
      · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self ha.ne' h)
    filter_upwards [hVol r (min 1 (a/2)) (lt_min zero_lt_one (ENNReal.half_pos ha.ne'))] with L hL
    rw [VectorMeasure.etvDist_comm]
    exact (hL w).trans_lt hmin
  refine ⟨U,V,A,hA,fun w L top r hr => ⟨hUf w L r hr,hUV w L top r⟩,?_,?_⟩
  · intro w r hr
    obtain ⟨L,hL⟩ := ((hPlane w r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    let finitePeriod : IsFiniteMeasure (U w L r).variation := hUf w L r hr
    exact ⟨finiteVariation_of_etvDist_lt_top _ _ hL,hPlane w r⟩
  · intro w L r hr
    let periodPositive : Fact (0 < L.val) := ⟨hp L⟩
    let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    have hzero : W w L t 0 r = 0 :=
      nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (by omega : 2 ≤ r+0)
        L w (hp L) (hpos w.property) (hPot w L) 0 Fin.elim0 β (.inl 0)
    have h := hBound w L t 0 r
    rw [hzero, VectorMeasure.etvDist_zero_right, pow_zero, mul_one] at h
    simpa only [div_eq_mul_inv, mul_comm A] using h

/-- The compact-width quartic cutoff and volume limits use the same
pinned measures. Orders at least two have a geometric mass bound from
the unit empty band. -/
theorem nativeUVC3Top_ordinaryQuarticLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (top : NativeUVC3TopDilation) :
    ∃ γ > 0, ∀ β : Fin 4 → Bool × Bool,
      let Side := {L : ℝ // 1 ≤ L}
      let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
      ∃ (U : K → Side → ℕ → VectorMeasure X ℂ)
        (V : K → ℕ → VectorMeasure X ℂ) (A : ℝ≥0∞), A ≠ ⊤ ∧
        (∀ (w : K) (L : Side) (r : ℕ), 0 < r →
          let hL := zero_lt_one.trans_le L.property
          let _ : Fact (0 < L.val) := ⟨hL⟩
          IsFiniteMeasure (U w L r).variation ∧
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
            atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), 0 < r →
          IsFiniteMeasure (V w r).variation ∧
          Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r)) atTop (𝓝 0)) ∧
        (∀ (w : K) (L : Side) (r : ℕ), 2 ≤ r →
          (U w L r).variation Set.univ ≤ A / ENNReal.ofReal γ^r) := by
  obtain ⟨γ, hγ, H⟩ := nativeUVC3Top_ordinaryQuarticLimits_on_compact_allTop K hK hpos
  refine ⟨γ, hγ, fun β => ?_⟩
  obtain ⟨U, V, A, hA, hCut, hVol, hMass⟩ := H β
  exact ⟨U, V, A, hA, fun w L r hr => hCut w L top r hr, hVol, hMass⟩

end TiltedIsing.Impl.Reference
