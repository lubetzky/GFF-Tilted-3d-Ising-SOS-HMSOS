-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopNativeEndpoint
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellArityBound
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

/-! # Joint weighted mass of the UV-removed finite-period endpoint -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem wardTorusSteinerMass_le_liminf
    {I : Type*} [Fintype I] [Nonempty I] (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (V : VectorMeasure (I → ℝ × ℝ) ℂ) (W : ℕ → VectorMeasure (I → ℝ × ℝ) ℂ)
    (hVW : Tendsto (fun n => VectorMeasure.etvDist V (W n)) atTop (𝓝 0)) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂V.variation) ≤ liminf
      (fun n => ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W n).variation) atTop := by
  let F := referenceUV_torusSteinerWeight (I := I) L κ
  let E (_ : ℕ) : Set (I → ℝ × ℝ) := univ
  obtain ⟨B,_,hFB⟩ := referencePlanar_torusSteinerWeight_bounded (I := I) L κ
  exact referencePlanar_lintegral_variation_le_liminf W V hVW F
    (referenceUV_torusSteinerWeight_measurable L κ) (fun _ => F)
    E (fun _ => MeasurableSet.univ) (fun _ _ _ => Subset.rfl)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0, Set.mem_univ x⟩)
    (fun _ => ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,fun x _ => hFB x⟩)
    (fun _ => Eventually.of_forall fun _ _ _ => le_rfl)

/-- At each fixed period the joint weighted bound holds on the actual
UV-cutoff limits for the fixed upper dilation, with one set of
constants for all periods and labels. This is the incoming bound in cutoff-one units,
before the first kinetic subtraction. -/
theorem packet7C3WardUVEndpoint_jointSteiner_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) :
    ∃ κ b γ C : ℝ, 0 < κ ∧ 0 < b ∧ 0 < γ ∧ 0 < C ∧
      ∀ (w : K) (L : {L : ℝ // 1 ≤ L}),
        let hL := zero_lt_one.trans_le L.property
        letI : Fact (0 < L.val) := ⟨hL⟩
        ∃ U : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
            ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ,
          (∀ f m hf χ α r,
            Tendsto (fun M : ℕ => VectorMeasure.etvDist (U f m hf χ α r)
                (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α
                  (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
          let A (f m r : ℕ) : ℝ≥0∞ :=
            if hf : 2 ≤ f then
              letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
              nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ)
                (fun χ α => U f m hf χ α r)
            else 0
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
            ∑' r : ℕ, ENNReal.ofReal (γ^r) * A f m r) ≤ ENNReal.ofReal C ∧
          ∀ u : ℂ, ‖u‖ ≤ γ →
            (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
              ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) ≤
              ENNReal.ofReal (C/γ * ‖u‖) := by
  classical
  let ε := min a⁻¹ (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have hεa : a ≤ ε⁻¹ := (le_inv_comm₀ ha hε).mpr (min_le_left _ _)
  obtain ⟨κ,hκ,b,hb,γ,hγ,C,hC,H⟩ :=
    nativeUVC3Top_uniformComparison_on_compact K hK hpos ε hε hsmall
  obtain ⟨κ',hκ',δ,hδ,HU⟩ :=
    nativeUVC3Top_planeDiagonal_on_compact K hK hpos ε hε hsmall top
  refine ⟨κ,b,γ,C,hκ,hb,hγ,hC,?_⟩
  intro w L hL
  let periodPositive : Fact (0 < L.val) := ⟨hL⟩
  have hU (f m : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) :
      ∃ U : ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ,
        ∀ r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U r)
          (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α
            (.inl ⟨0, by omega⟩))) atTop (𝓝 0) := by
    obtain ⟨U,_,A,hA,hCut,_,_⟩ := HU f m hf χ α (.inl ⟨0, by omega⟩)
    refine ⟨U w L,fun r => ?_⟩
    let d := ENNReal.ofReal δ ^ r
    have hd : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne'
    have hd' : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    let W M := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α
      (.inl ⟨0, by omega⟩)
    have hUpper M : VectorMeasure.etvDist (U w L r) (W M) ≤ (d⁻¹*A)*(3/4 : ℝ≥0∞)^M := by
      have h := (ENNReal.le_tsum r).trans (hCut w L top M)
      have hVar : VectorMeasure.etvDist (U w L r) (W M) ≤ ∫⁻ x,
          nativeUVWeight κ' (referenceUV_toSquareTorus L ∘ x) ∂(U w L r - W M).variation := by
        rw [VectorMeasure.etvDist, ← lintegral_one]
        exact lintegral_mono fun x => nativeUVWeight_one_le κ' hκ'.le _
      have h' := mul_le_mul' (le_refl (a := d⁻¹))
        ((mul_le_mul' (le_refl (a := d)) hVar).trans h)
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hd hd', one_mul, ← mul_assoc] at h'
    have hfin : d⁻¹*A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hA
    have ht : (3/4 : ℝ≥0∞) < 1 := by norm_num [ENNReal.div_lt_iff]
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht) (Or.inr hfin)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hUpper)
  choose U hLim using hU
  refine ⟨U,hLim,?_⟩
  intro A
  let T (M f m r : ℕ) : ℝ≥0∞ :=
    if hf : 2 ≤ f then
      letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
      nativeUVFamilyMass (f := f) (m := m) (referenceUV_torusSteinerWeight L κ)
        (fun χ α => nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α
          (.inl ⟨0, by omega⟩))
    else 0
  have hMass (M : ℕ) :
      (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f*b^m) *
        ∑' r : ℕ, ENNReal.ofReal (γ^r)* T M f m r) ≤ ENNReal.ofReal C := by
    have H₀ := ((H γ hγ.le le_rfl w w.property L hL L.property).1 top M 0 (Nat.zero_le M)).2
    simp only [Nat.cast_zero, referenceUV_uvNormScale, referenceUV_sourceFugacity,
      referenceUV_fermionFugacity, mul_zero, zpow_zero, Real.sqrt_one, one_div,
      one_mul, mul_one, ENNReal.ofReal_one,
      referenceUV_uvJointMass] at H₀
    let row (r m f : ℕ) := ENNReal.ofReal γ^r * ENNReal.ofReal b^m *
      nativeUVC3TopSteinerInputMass L w hL (hpos w.property) top M 0 κ ε⁻¹ r m f
    have hRows : (∑' f, ∑' m, ∑' r, row r m f) ≤ ENNReal.ofReal C := by
      calc
        _ = ∑' f, ∑' r, ∑' m, row r m f := tsum_congr fun _ => ENNReal.tsum_comm
        _ = ∑' r, ∑' f, ∑' m, row r m f := ENNReal.tsum_comm
        _ = ∑' r, ∑' m, ∑' f, row r m f := tsum_congr fun _ => ENNReal.tsum_comm
        _ ≤ _ := by simpa only [row, ENNReal.tsum_mul_left, mul_assoc] using H₀
    refine le_trans ?_ hRows
    refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun m => ?_
    rw [← ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.tsum_le_tsum fun r => ?_
    have hPowγ (r : ℕ) : ENNReal.ofReal γ ^ r = ENNReal.ofReal (γ^r) :=
      (ENNReal.ofReal_pow hγ.le r).symm
    have hPowb (m : ℕ) : ENNReal.ofReal b ^ m = ENNReal.ofReal (b^m) :=
      (ENNReal.ofReal_pow hb.le m).symm
    simp only [row,hPowγ,hPowb]
    have hdegree : ENNReal.ofReal (a^f)* T M f m r ≤
        nativeUVC3TopSteinerInputMass L w hL (hpos w.property) top M 0 κ ε⁻¹ r m f := by
      by_cases hf : 2 ≤ f
      · simp only [T,dite_eq_left hf]
        rcases Nat.even_or_odd f with he | ho
        · unfold nativeUVC3TopSteinerInputMass
          rw [dite_eq_left ⟨hf,he⟩]
          have hpin : (finSumFinEquiv (m := f) (n := m)).symm ⟨0, by omega⟩ =
              Sum.inl (⟨0, by omega⟩ : Fin f) := by
            apply finSumFinEquiv.injective
            rw [Equiv.apply_symm_apply]
            rfl
          rw [hpin]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hεa f)) le_rfl
        · unfold nativeUVC3TopSteinerInputMass
          rw [dite_eq_right (fun h : 2 ≤ f ∧ Even f => (Nat.not_even_iff_odd.mpr ho) h.2)]
          simp [nativeUVFamilyMass, nativeUVC3TopCoefficient_eq_zero_of_odd ho L w hL
            (hpos w.property) top 0 M r]
      · simp [T, hf]
    exact ((show ENNReal.ofReal (a^f) * ENNReal.ofReal (b^m) *
      (ENNReal.ofReal (γ^r) * T M f m r) = ENNReal.ofReal (γ^r) *
        ENNReal.ofReal (b^m) * (ENNReal.ofReal (a^f) * T M f m r) by ac_rfl)).le.trans
      (mul_le_mul' le_rfl hdegree)
  have hFatou (f m r : ℕ) : A f m r ≤ liminf (fun M => T M f m r) atTop := by
    by_cases hf : 2 ≤ f
    · let slotWitness : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
      let D (M : ℕ) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) :=
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
          (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α
            (.inl ⟨0, by omega⟩)).variation
      simp only [A, T, dite_eq_left hf, nativeUVFamilyMass]
      calc
        _ ≤ ∑ χ, ∑ α, liminf (fun M => D M χ α) atTop :=
          Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
            wardTorusSteinerMass_le_liminf L κ _ _ (hLim f m hf χ α r)
        _ ≤ ∑ χ, liminf (fun M => ∑ α, D M χ α) atTop :=
          Finset.sum_le_sum fun χ _ => referencePlanar_fintypeSum_liminf_le _
        _ ≤ _ := referencePlanar_fintypeSum_liminf_le _
    · simp only [A, dite_eq_right hf, zero_le]
  have hB := endpointMass_le_of_liminf hFatou hMass
  exact ⟨hB, positive_orders_le hγ hB⟩

end TiltedIsing.Impl.Reference
