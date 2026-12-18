-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
import TiltedIsing.Impl.RG.SelectedTwoSourceUVJointDegree
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVPeriod
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Joint UV period limits and degree mass at the same field pin -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The two-source positive-field cutoff limits retain the joint degree
budget at every period. The fixed-order plane limits use the very same
cutoff witnesses, with both marked slots kept in the coefficient. -/
theorem nativeUV_jointPeriodMass_and_planeLimits_on_compact_uniformTop
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    :
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ top : NativeUVC3TopDilation, ∃ (U : (f : ℕ) → (hf : 2 ≤ f) → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → (hf : 2 ≤ f) → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ f hf χ α w (L : {L : ℝ // 1 ≤ L}) r,
        let hL := zero_lt_one.trans_le L.property
        letI : Fact (0 < L.val) := ⟨hL⟩
        Tendsto (fun M : ℕ => ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
          (U f hf χ α w L r - nativeUVC3TopCoefficient L w hL (hpos w.property)
            top 0 M r χ α (.inl ⟨0, by omega⟩)).variation) atTop (𝓝 0)) ∧
      (∀ f hf χ α w r, Tendsto (fun L => VectorMeasure.etvDist
        (U f hf χ α w L r) (V f hf χ α w r)) atTop (𝓝 0)) ∧
      ∀ w (L : {L : ℝ // 1 ≤ L}),
        letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
        (∑' r : ℕ, ENNReal.ofReal γ ^ r * ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
            nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf.1 χ α w L r).variation
          else 0) ≤ A := by
  classical
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let top₀ : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ₀, hκ₀, δ, hδ, H⟩ :=
    nativeUVC3Top_positiveCoefficient_iterated_on_compact K hK hpos ε hε hsmall top₀
  obtain ⟨κ₁, hκ₁, γ, hγ, A, hA, hMass⟩ :=
    nativeUVC3Top_twoSourcePositive_jointDegree_on_compact K hK hpos a ha
  let κ := min κ₀ κ₁
  refine ⟨κ, γ, lt_min hκ₀ hκ₁, hγ, A, hA, ?_⟩
  intro top
  have hH (f : ℕ) (hf : 2 ≤ f) (χ : Fin 2 → Bool) (α : Fin f → Bool × Bool) :=
    H 0 2 f hf χ α (.inl ⟨0, by omega⟩)
  dsimp only at hH
  choose U V B hB hCut hPlane using hH
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top).mp
    norm_num [ENNReal.toReal_div]
  have hConv (f : ℕ) (hf : 2 ≤ f) (χ : Fin 2 → Bool) (α : Fin f → Bool × Bool)
      (w : K) (L : {L : ℝ // 1 ≤ L}) (r : ℕ) :
      let hL := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M : ℕ => ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
        (U f hf χ α w L r - nativeUVC3TopCoefficient L w hL (hpos w.property)
          top 0 M r χ α (.inl ⟨0, by omega⟩)).variation) atTop (𝓝 0) := by
    let hL : 0 < L.val := zero_lt_one.trans_le L.property
    let : Fact (0 < L.val) := ⟨hL⟩
    dsimp only
    let Q := ENNReal.ofReal δ ^ r
    have hQ : Q ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne'
    have hQt : Q ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hFin : Q⁻¹ * B f hf χ α ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hQ) (hB f hf χ α)
    have hLimit : Tendsto (fun M : ℕ => Q⁻¹ * B f hf χ α * (3/4 : ℝ≥0∞)^M) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hFin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit (fun _ => bot_le) ?_
    intro M
    have hTerm := (ENNReal.le_tsum r).trans (hCut f hf χ α w L top M (Nat.zero_le M))
    simp only [Nat.sub_zero] at hTerm
    have hScaled := mul_le_mul' (le_refl Q⁻¹) hTerm
    change Q⁻¹ * (Q * _) ≤ _ at hScaled
    rw [← mul_assoc, ENNReal.inv_mul_cancel hQ hQt, one_mul, ← mul_assoc] at hScaled
    exact (lintegral_mono fun _ => nativeUVWeight_exp_mono (min_le_left _ _) _).trans hScaled
  refine ⟨U, V, hConv, ?_, ?_⟩
  · intro f hf χ α w r
    apply ENNReal.tendsto_nhds_zero.mpr
    intro η hη
    exact (hPlane f hf χ α r η hη).mono fun _ h => h w
  · intro w L
    let hL : 0 < L.val := zero_lt_one.trans_le L.property
    let : Fact (0 < L.val) := ⟨hL⟩
    let mass (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f ∧ Even f then
      ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
        nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf.1 χ α w L r).variation
      else 0
    let cutoff (M f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f ∧ Even f then
      ENNReal.ofReal (a^f) * ∑ χ : Fin 2 → Bool, ∑ α : Fin f → Bool × Bool, ∫⁻ x,
        nativeUVWeight κ₁ (referenceUV_toSquareTorus L ∘ x) ∂
          (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α
            (.inl ⟨0, zero_lt_two.trans_le hf.1⟩)).variation
      else 0
    have hFatou (f r : ℕ) : mass f r ≤ liminf (fun M => cutoff M f r) atTop := by
      by_cases hf : 2 ≤ f ∧ Even f
      · simp only [mass, cutoff, dite_eq_left hf]
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        apply mul_le_mul' le_rfl
        refine (Finset.sum_le_sum fun χ _ => (Finset.sum_le_sum fun α _ => ?_).trans
          (referencePlanar_fintypeSum_liminf_le _)).trans (referencePlanar_fintypeSum_liminf_le _)
        refine (weighted_variation_liminf_of_error _ _ _ (hConv f hf.1 χ α w L r)).trans ?_
        exact liminf_le_liminf (Eventually.of_forall fun M => lintegral_mono
          fun _ => nativeUVWeight_exp_mono (min_le_right _ _) _) (by isBoundedDefault) (by isBoundedDefault)
      · simp [mass, hf]
    let q (r : ℕ) := ENNReal.ofReal γ ^ r
    change (∑' r, q r * ∑' f, mass f r) ≤ A
    calc
      _ = ∑' r, ∑' f, q r * mass f r := by simp only [ENNReal.tsum_mul_left]
      _ ≤ ∑' r, ∑' f, liminf (fun M => q r * cutoff M f r) atTop := by
        refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun f => ?_
        rw [ENNReal.liminf_const_mul_of_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
        exact mul_le_mul' le_rfl (hFatou f r)
      _ ≤ ∑' r, liminf (fun M => ∑' f, q r * cutoff M f r) atTop :=
        ENNReal.tsum_le_tsum fun _ => referencePlanar_tsum_liminf_le _
      _ ≤ liminf (fun M => ∑' r, ∑' f, q r * cutoff M f r) atTop :=
        referencePlanar_tsum_liminf_le _
      _ ≤ A := by
        apply liminf_le_of_frequently_le'
        refine (Eventually.of_forall fun M => ?_).frequently
        simpa only [ENNReal.tsum_mul_left, cutoff, q] using hMass w L hL L.property top M

/-- Specialize the joint degree budget and cutoff limits to one upper dilation. -/
theorem nativeUV_jointPeriodMass_and_planeLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) :
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∃ (U : (f : ℕ) → (hf : 2 ≤ f) → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → (hf : 2 ≤ f) → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      (∀ f hf χ α w (L : {L : ℝ // 1 ≤ L}) r,
        let hL := zero_lt_one.trans_le L.property
        letI : Fact (0 < L.val) := ⟨hL⟩
        Tendsto (fun M : ℕ => ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
          (U f hf χ α w L r - nativeUVC3TopCoefficient L w hL (hpos w.property)
            top 0 M r χ α (.inl ⟨0, by omega⟩)).variation) atTop (𝓝 0)) ∧
      (∀ f hf χ α w r, Tendsto (fun L => VectorMeasure.etvDist
        (U f hf χ α w L r) (V f hf χ α w r)) atTop (𝓝 0)) ∧
      ∀ w (L : {L : ℝ // 1 ≤ L}),
        letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
        (∑' r : ℕ, ENNReal.ofReal γ ^ r * ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a^f) * ∑ χ, ∑ α, ∫⁻ x,
            nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf.1 χ α w L r).variation
          else 0) ≤ A := by
  obtain ⟨κ, γ, hκ, hγ, A, hA, hTop⟩ :=
    nativeUV_jointPeriodMass_and_planeLimits_on_compact_uniformTop K hK hpos a ha
  exact ⟨κ, γ, hκ, hγ, A, hA, hTop top⟩

end TiltedIsing.Impl.Reference.Packet7R1
