-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopDisplacementMoment
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

/-! # Second displacement moments on both sides of the C.3 UV limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem displacement_etvDist_le {X : Type*} [MeasurableSpace X]
    (D : X → ℝ × ℝ) (hD : Measurable D) (μ ν : VectorMeasure X ℂ) :
    VectorMeasure.etvDist (μ.map D) (ν.map D) ≤ VectorMeasure.etvDist μ ν := by
  unfold VectorMeasure.etvDist
  let F : VectorMeasure X ℂ →+ VectorMeasure (ℝ × ℝ) ℂ := VectorMeasure.mapGm D
  have hF : (μ-ν).map D = μ.map D - ν.map D := map_sub F μ ν
  rw [← hF]
  exact (VectorMeasure.variation_map_le (μ := μ-ν) (φ := D) univ).trans
    (by rw [Measure.map_apply hD MeasurableSet.univ, preimage_univ])

private theorem finiteVariation_of_etvDist_lt_top {X : Type*} [MeasurableSpace X]
    (μ ν : VectorMeasure X ℂ) [IsFiniteMeasure ν.variation]
    (h : VectorMeasure.etvDist μ ν < ⊤) : IsFiniteMeasure μ.variation := by
  have finiteDifference : IsFiniteMeasure (μ-ν).variation := ⟨h⟩
  have hd : μ.variation ≤ (μ-ν).variation + ν.variation := by
    simpa only [sub_add_cancel] using (VectorMeasure.variation_add_le (μ := μ-ν) (ν := ν))
  exact isFiniteMeasure_of_le _ hd

private theorem secondMoment_le_of_etvDist_tendsto
    (W : ℕ → VectorMeasure (ℝ × ℝ) ℂ) (U : VectorMeasure (ℝ × ℝ) ℂ) (B : ℝ≥0∞)
    (hU : Tendsto (fun k => VectorMeasure.etvDist U (W k)) atTop (𝓝 0))
    (hB : ∀ᶠ k in atTop, (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂(W k).variation) ≤ B) :
    (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂U.variation) ≤ B := by
  let F (x : ℝ × ℝ) := 1 + ENNReal.ofReal (‖x‖^2)
  let E (n : ℕ) : Set (ℝ × ℝ) := {x | ‖x‖ ≤ n}
  have hF : Measurable F := measurable_const.add
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le continuous_norm.measurable measurable_const
  have hMono : Monotone E := by
    intro n m h x hx
    change ‖x‖ ≤ (m : ℝ)
    exact hx.trans (by exact_mod_cast h)
  have hCover : ⋃ n, E n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hBound (n : ℕ) : ∃ R : ℝ≥0∞, R ≠ ⊤ ∧ ∀ x ∈ E n, F x ≤ R :=
    ⟨1 + ENNReal.ofReal ((n : ℝ)^2), ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩,
      fun x hx => add_le_add_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx _)) _⟩
  exact (referencePlanar_lintegral_variation_le_liminf W U hU F hF (fun _ => F)
    E hE hMono hCover hBound (fun _ => Eventually.of_forall fun _ _ _ => le_rfl)).trans
    (liminf_le_of_frequently_le' hB.frequently)

/-- The ordinary two-field coefficient retains the uniform displacement
moment in both the UV limit at fixed period and the subsequent plane
limit. The same measures witness the cutoff and period limits for every top dilation. -/
theorem nativeUVC3Top_ordinaryDisplacementLimit_on_compact_allTop
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∃ C > 0, ∀ β : Fin 2 → Bool × Bool,
      let Side := {L : ℝ // 1 ≤ L}
      let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
      let D (x : X) := x (.inl 1) - x (.inl 0)
      ∃ (U : K → Side → ℕ → VectorMeasure X ℂ)
        (V : K → ℕ → VectorMeasure X ℂ),
        (∀ (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ),
          let hL := zero_lt_one.trans_le L.property
          let _ : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
            atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r))
          atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), 0 < r →
          (∀ L : Side, IsFiniteMeasure (U w L r).variation ∧
            (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((U w L r).map D).variation) ≤
              ENNReal.ofReal (C/γ^r)) ∧
          IsFiniteMeasure (V w r).variation ∧
          (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((V w r).map D).variation) ≤ ENNReal.ofReal (C/γ^r)) := by
  obtain ⟨γ, hγ, C, hC, H⟩ := nativeUVC3Top_ordinaryDisplacementMoment_on_compact K hK hpos
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ,hκ,η,hη,Hlim⟩ := nativeUVC3Top_planeDiagonal_on_compact K hK hpos ε hε hsmall ⟨1, by norm_num⟩
  refine ⟨γ,hγ,C,hC,?_⟩
  intro β Side X D
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  obtain ⟨U,V,A,hA,hCut,hSide,hDiag⟩ := Hlim 2 0 (by omega) Fin.elim0 β (.inl 0)
  have hUV (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ) :
      let hL := zero_lt_one.trans_le L.property
      let _ : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r)
        (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
        atTop (𝓝 0) := by
    intro hL
    let _ : Fact (0 < L.val) := ⟨hL⟩
    let d := ENNReal.ofReal η ^ r
    let θ : ℝ≥0∞ := 3/4
    let W M := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
    have hd : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hη).ne'
    have hd' : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hbound (M : ℕ) : VectorMeasure.etvDist (U w L r) (W M) ≤ (d⁻¹*A) * θ^M := by
      have hTerm := (ENNReal.le_tsum r).trans (hCut w L top M)
      have hVar : (U w L r - W M).variation univ ≤ ∫⁻ x,
          nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U w L r - W M).variation := by
        rw [← lintegral_one]
        exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
      have h := mul_le_mul' (le_refl (a := d⁻¹)) ((mul_le_mul' (le_refl (a := d)) hVar).trans hTerm)
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hd hd', one_mul, ← mul_assoc] at h
    have ht : θ < 1 := by norm_num [θ, ENNReal.div_lt_iff]
    have hc : d⁻¹ * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hA
    have hm := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht) (Or.inr hc)
    rw [mul_zero] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hbound)
  have hVolume (w : K) (r : ℕ) :
      Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ h => (not_lt_zero h).elim, fun a ha => ?_⟩
    have hmin : min 1 (a / 2) < a := by
      by_cases h : a = ⊤
      · exact (min_le_left _ _).trans_lt (h ▸ ENNReal.one_lt_top)
      · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self ha.ne' h)
    filter_upwards [hSide r (min 1 (a/2)) (lt_min zero_lt_one (ENNReal.half_pos ha.ne'))] with L hL
    rw [VectorMeasure.etvDist_comm]
    exact (hL w).trans_lt hmin
  refine ⟨U,V,hUV,hVolume,?_⟩
  intro w r hr
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have hU (L : Side) :
      (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((U w L r).map D).variation) ≤ ENNReal.ofReal (C/γ^r) := by
    let hL := zero_lt_one.trans_le L.property
    let _ : Fact (0 < L.val) := ⟨hL⟩
    let W M := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
    apply secondMoment_le_of_etvDist_tendsto (fun M => (W M).map D)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hUV w L top r)
        (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun M => ?_)
      exact displacement_etvDist_le D hD (U w L r) (W M)
    · exact Eventually.of_forall fun M => H w L hL L.property top M r hr β
  have hUf (L : Side) : IsFiniteMeasure (U w L r).variation := by
    let hL := zero_lt_one.trans_le L.property
    let _ : Fact (0 < L.val) := ⟨hL⟩
    let couplingNonempty : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨M, hM⟩ := ((hUV w L top r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    let W := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
    obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
    have hW : IsFiniteMeasure W.variation :=
      topCoefficient_finiteVariation (r := r) L hL w (hpos w.property)
        (Hpot L hL L.property).continuous top 0 M Fin.elim0 β (.inl 0)
    exact finiteVariation_of_etvDist_lt_top _ W hM
  have hVf : IsFiniteMeasure (V w r).variation := by
    obtain ⟨L, hL⟩ := ((hVolume w r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have := hUf L
    exact finiteVariation_of_etvDist_lt_top _ (U w L r) hL
  refine ⟨fun L => ⟨hUf L, hU L⟩,hVf,?_⟩
  let L (n : ℕ) : Side := ⟨(1 : ℝ)+n, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [ht.eventually_ge_atTop s.val] with n hn
    exact hn.trans (le_add_of_nonneg_left zero_le_one)
  apply secondMoment_le_of_etvDist_tendsto (fun n => (U w (L n) r).map D)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((hVolume w r).comp hL)
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
    exact displacement_etvDist_le D hD (V w r) (U w (L n) r)
  · exact Eventually.of_forall fun n => hU (L n)

/-- The ordinary two-field coefficient retains the uniform displacement
moment in both the UV limit at fixed period and the subsequent plane
limit. The same measures witness the cutoff and period limits. -/
theorem nativeUVC3Top_ordinaryDisplacementLimit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (top : NativeUVC3TopDilation) :
    ∃ γ > 0, ∃ C > 0, ∀ β : Fin 2 → Bool × Bool,
      let Side := {L : ℝ // 1 ≤ L}
      let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
      let D (x : X) := x (.inl 1) - x (.inl 0)
      ∃ (U : K → Side → ℕ → VectorMeasure X ℂ)
        (V : K → ℕ → VectorMeasure X ℂ),
        (∀ (w : K) (L : Side) (r : ℕ),
          let hL := zero_lt_one.trans_le L.property
          let _ : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
            atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r))
          atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), 0 < r →
          (∀ L : Side, IsFiniteMeasure (U w L r).variation ∧
            (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((U w L r).map D).variation) ≤
              ENNReal.ofReal (C/γ^r)) ∧
          IsFiniteMeasure (V w r).variation ∧
          (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((V w r).map D).variation) ≤ ENNReal.ofReal (C/γ^r)) := by
  obtain ⟨γ, hγ, C, hC, H⟩ := nativeUVC3Top_ordinaryDisplacementLimit_on_compact_allTop K hK hpos
  refine ⟨γ, hγ, C, hC, fun β => ?_⟩
  obtain ⟨U, V, hCut, hVol, hMass⟩ := H β
  exact ⟨U, V, fun w L r => hCut w L top r, hVol, hMass⟩

end TiltedIsing.Impl.Reference
