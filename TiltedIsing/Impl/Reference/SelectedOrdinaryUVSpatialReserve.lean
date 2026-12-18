-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSpatialReserve
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! # Joint ordinary UV budget at fixed period

The signed coefficients entering the plane comparison must first have a
joint degree and order bound at the finite period at which the shell
acts. The weighted upper-cutoff convergence supplies that bound in the
normalized width coordinates of C.3 (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem nativeUVWeight_exp_mono {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    {κ κ' : ℝ} (hκ : κ ≤ κ') (x : I → X) : nativeUVWeight κ x ≤ nativeUVWeight κ' x := by
  classical
  let s := Finset.univ.image x
  have hlen : 0 ≤ nativeUVTreeLength s := by
    unfold nativeUVTreeLength
    apply Real.sInf_nonneg
    rintro _ ⟨T, _, rfl⟩
    exact Finset.sum_nonneg fun e _ => steinerEdge_nonneg s e
  unfold nativeUVWeight
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hlen)) (sq_nonneg _))

private theorem weighted_variation_liminf_of_error {Y : Type*} [MeasurableSpace Y]
    (w : Y → ℝ≥0∞) (U : VectorMeasure Y ℂ) (T : ℕ → VectorMeasure Y ℂ)
    (h : Tendsto (fun M => ∫⁻ x, w x ∂(U - T M).variation) atTop (𝓝 0)) :
    (∫⁻ x, w x ∂U.variation) ≤ liminf (fun M => ∫⁻ x, w x ∂(T M).variation) atTop := by
  let mass (V : VectorMeasure Y ℂ) := ∫⁻ x, w x ∂V.variation
  have hstep (M : ℕ) : mass U ≤ mass (T M) + mass (U - T M) := by
    have he : T M + (U - T M) = U := by abel
    conv_lhs => rw [← he]
    exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
      (lintegral_add_measure _ _ _)
  have hl := liminf_le_liminf (f := atTop) (Eventually.of_forall hstep)
    (by isBoundedDefault) (by isBoundedDefault)
  change liminf (fun _ : ℕ => mass U) atTop ≤
    liminf ((fun M => mass (T M)) + (fun M => mass (U - T M))) atTop at hl
  rwa [liminf_const, ENNReal.liminf_add_of_right_tendsto_zero h] at hl

/-- The unlabelled C.3 coefficient family after the upper cutoff is
removed has a joint degree-weighted `O(‖u‖)` bound at the finite period.
The same signed coefficients converge order by order to the plane
endpoint. The spatial exponent is fixed before the degree weight. -/
theorem nativeUV_ordinaryPeriodMass_withSpatialReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    let Side := {L : ℝ // 1 ≤ L}
    ∃ κ > 0, ∀ a : ℝ, 0 < a → ∃ d > 0, ∃ C > 0, ∃ δ > 0,
      ∃ (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → Side → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool), ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
          (∀ (w : K) (L : Side) (top : NativeUVC3TopDilation) (M : ℕ),
            let hL := zero_lt_one.trans_le L.property
            letI : Fact (0 < L.val) := ⟨hL⟩
            (∑' r, ENNReal.ofReal δ ^ r * ∫⁻ x,
              nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
                (U f hf α w L r - nativeUVC3TopCoefficient L w hL (hpos w.property)
                  top 0 M r Fin.elim0 α (.inl ⟨0, by omega⟩)).variation) ≤
              B * (3/4 : ℝ≥0∞)^M) ∧
          ∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
            VectorMeasure.etvDist (U f hf α w L r) (V f hf α w r) ≤ η) ∧
        ∀ (w : K) (L : Side) (u : ℂ), ‖u‖ ≤ d →
          letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
          let A (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            ∑ α, ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x)
              ∂(U f hf α w L r).variation
            else 0
          (∑' f : ℕ, ENNReal.ofReal (a^f) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f (r+1)) ≤
              ENNReal.ofReal (C * ‖u‖) := by
  classical
  intro Side
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000*ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ₀, hκ₀, δ, hδ, H⟩ :=
    nativeUVC3Top_positiveCoefficient_iterated_on_compact K hK hpos ε hε hsmall t
  have hH (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) :=
    H 0 0 f hf Fin.elim0 α (.inl ⟨0, by omega⟩)
  dsimp only at hH
  choose U V B hB hcut hplane using hH
  obtain ⟨κ₁, hκ₁, hEndpoint⟩ :=
    nativeUVC3Top_nativeEndpoint_withSpatialReserve_on_compact K hK hpos
  let κ := min κ₀ κ₁
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  refine ⟨κ, lt_min hκ₀ hκ₁, ?_⟩
  intro a ha
  obtain ⟨b₁, hb₁, γ, hγ, C, hC, hmass⟩ := hEndpoint a ha
  refine ⟨γ, hγ, C/γ, div_pos hC hγ, δ, hδ, U, V, ?_, ?_⟩
  · intro f hf α
    refine ⟨B f hf α, hB f hf α, ?_, hplane f hf α⟩
    intro w L top M
    exact (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl
      (lintegral_mono fun x => nativeUVWeight_exp_mono (min_le_left _ _) _)).trans
      (by simpa only [Nat.sub_zero] using hcut f hf α w L top M (Nat.zero_le M))
  · intro w L u hu
    dsimp only
    let hL : 0 < L.val := zero_lt_one.trans_le L.property
    letI periodPositive : Fact (0 < L.val) := ⟨hL⟩
    let A (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑ α, ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U f hf α w L r).variation
      else 0
    change (∑' f : ℕ, ENNReal.ofReal (a^f) * ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
      A f (r+1)) ≤ ENNReal.ofReal (C/γ * ‖u‖)
    let T (M f r : ℕ) :=
      nativeUVC3TopEndpointMass L w hL (hpos w.property) t M κ₁ f 0 r
    have hFatou (f r : ℕ) : A f r ≤ liminf (fun M => T M f r) atTop := by
      by_cases hf : 2 ≤ f
      · let weight (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :=
          nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x)
        let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
        let F (α : Fin f → Bool × Bool) (M : ℕ) :=
          nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r Fin.elim0 α j
        let G (α : Fin f → Bool × Bool) (M : ℕ) :=
          ∫⁻ x, nativeUVWeight κ₁ (referenceUV_toSquareTorus L ∘ x) ∂(F α M).variation
        have hconv (α : Fin f → Bool × Bool) : Tendsto
            (fun M => ∫⁻ x, weight x ∂(U f hf α w L r - F α M).variation) atTop (𝓝 0) := by
          let Q := (ENNReal.ofReal δ) ^ r
          have hQ : Q ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne'
          have hQt : Q ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
          have hBt : Q⁻¹ * B f hf α ≠ ⊤ := ENNReal.mul_ne_top
            (ENNReal.inv_ne_top.mpr hQ) (hB f hf α)
          have hlim : Tendsto (fun M : ℕ => (Q⁻¹ * B f hf α) * (3/4 : ℝ≥0∞)^M) atTop (𝓝 0) := by
            simpa only [mul_zero] using ENNReal.Tendsto.const_mul
              (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hBt)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
            (fun _ => bot_le) (fun M => ?_)
          have hM := (ENNReal.le_tsum r).trans (hcut f hf α w L t M (Nat.zero_le M))
          simp only [Nat.sub_zero] at hM
          have hm := mul_le_mul' (le_refl Q⁻¹) hM
          change Q⁻¹ * (Q * ∫⁻ x, nativeUVWeight κ₀ (referenceUV_toSquareTorus L ∘ x)
            ∂(U f hf α w L r - F α M).variation) ≤ _ at hm
          rw [← mul_assoc, ENNReal.inv_mul_cancel hQ hQt, one_mul, ← mul_assoc] at hm
          exact (lintegral_mono fun x => nativeUVWeight_exp_mono (min_le_left _ _) _).trans hm
        have hsub (α : Fin f → Bool × Bool) :
            (∫⁻ x, weight x ∂(U f hf α w L r).variation) ≤
              liminf (G α) atTop := by
          refine (weighted_variation_liminf_of_error weight _ _ (hconv α)).trans ?_
          exact liminf_le_liminf (Eventually.of_forall fun M => lintegral_mono
            fun x => nativeUVWeight_exp_mono (min_le_right _ _) _) (by isBoundedDefault)
            (by isBoundedDefault)
        have hG (M : ℕ) : T M f r = ∑ α, G α M := by
          simp only [T, nativeUVC3TopEndpointMass, dite_eq_left hf, nativeUVFamilyMass, G, F, j]
          rw [Fintype.sum_unique]
          congr
        change (if hf : 2 ≤ f then ∑ α, ∫⁻ x, weight x ∂(U f hf α w L r).variation else 0) ≤ _
        rw [dite_eq_left hf, show (fun M => T M f r) = (fun M => ∑ α, G α M) from funext hG]
        exact (Finset.sum_le_sum fun α _ => hsub α).trans (referencePlanar_fintypeSum_liminf_le _)
      · simp [A, hf]
    let Q (f r : ℕ) := ENNReal.ofReal (a^f) * ENNReal.ofReal (‖u‖^(r+1))
    have hQ (f r : ℕ) : Q f r ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc
      _ = ∑' f, ∑' r, Q f r * A f (r+1) := by simp only [Q, ENNReal.tsum_mul_left, mul_assoc]
      _ ≤ ∑' f, ∑' r, liminf (fun M => Q f r * T M f (r+1)) atTop := by
        refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun r => ?_
        rw [ENNReal.liminf_const_mul_of_ne_top (hQ f r)]
        exact mul_le_mul' le_rfl (hFatou f (r+1))
      _ ≤ ∑' f, liminf (fun M => ∑' r, Q f r * T M f (r+1)) atTop :=
        ENNReal.tsum_le_tsum fun _ => referencePlanar_tsum_liminf_le _
      _ ≤ liminf (fun M => ∑' f, ∑' r, Q f r * T M f (r+1)) atTop :=
        referencePlanar_tsum_liminf_le _
      _ ≤ ENNReal.ofReal (C/γ * ‖u‖) := by
        apply liminf_le_of_frequently_le'
        refine (Eventually.of_forall fun M => ?_).frequently
        have h := (hmass w w.property L hL L.property t M).2 u hu
        refine le_trans ?_ h
        apply ENNReal.tsum_le_tsum
        intro f
        simpa only [T, Q, ENNReal.tsum_mul_left, mul_assoc, pow_zero, mul_one] using
          (ENNReal.le_tsum (f := fun m : ℕ => ENNReal.ofReal (a^f*b₁^m) *
            ∑' r, ENNReal.ofReal (‖u‖^(r+1)) *
              nativeUVC3TopEndpointMass L w hL (hpos w.property) t M κ₁ f m (r+1)) 0)

end TiltedIsing.Impl.Reference.Packet7R1
