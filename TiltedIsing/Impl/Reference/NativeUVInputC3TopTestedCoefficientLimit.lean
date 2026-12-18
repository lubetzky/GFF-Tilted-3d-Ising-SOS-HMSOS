-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformWeightLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import TiltedIsing.Impl.RG.ReferenceUVBareCouplingAnalytic
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import all TiltedIsing.Impl.Reference.GMT20UVFixedPeriod
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import Mathlib.Tactic

/-! # Fixed-period cutoff limits of tested positive-field C.3 coefficients

A fixed exterior and source test can be paired after restoring the
common torus translation. The signed Haar test on the pinned measure
keeps the boundary signs of the surviving fermion legs.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem c3RestoredTest_measurable_bounded
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    let T := fun y => ∫ a : ReferenceUVSquareTorus L,
      F (referenceUV_restoreLift L (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))
    Measurable T ∧ ∀ y, ‖T y‖ ≤ C * (volume : Measure (ReferenceUVSquareTorus L)).real univ := by
  intro T
  let J (p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin q) → ℝ × ℝ)) :=
    F (referenceUV_restoreLift L p) * referenceUV_liftSign (referenceUV_restoreLiftImages L p)
  have hJ : Measurable J := (hF.comp (referenceUV_restoreLift_measurable L)).mul
    ((measurable_of_countable (referenceUV_liftSign (f := f) (q := q))).comp
      (referenceUV_restoreLiftImages_measurable L))
  refine ⟨hJ.stronglyMeasurable.integral_prod_left'.measurable, fun y => ?_⟩
  apply norm_integral_le_of_norm_le_const
  filter_upwards [] with a
  have hs : ‖referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L (a,y)))
  rw [norm_mul, hs, mul_one]
  exact hC _

/-- At fixed period, each restored marked coefficient paired against a
bounded measurable exterior and source test has a limit independent of
the residual upper dilation. The result allows a different chirality
and test at each source slot and includes the signed contact strata. -/
theorem nativeUVC3TopFullCoefficient_pair_tendsto_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : 1 ≤ L)
    {f q r : ℕ} [Nonempty (Fin (r+q))] (hf : 2 ≤ f)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    ∃ a : ℂ, ∀ t : NativeUVC3TopDilation,
      Tendsto (fun M : ℕ => ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) L hL
          (nativeUVTorusPotential L w hL (hpos w.property)) t 0 M χ α j])
        atTop (𝓝 a) := by
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_positiveSeries_uniformWeight_limit_on_compact K hK hpos ε hε hsmall
  obtain ⟨A,hA,HL⟩ := H 0 q f hf
  obtain ⟨U,hU⟩ := HL w w.property L hL hside χ α j
  let X (t : NativeUVC3TopDilation) (M : ℕ) :=
    nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r χ α j
  let T y := ∫ a : ReferenceUVSquareTorus L,
    F (referenceUV_restoreLift L (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))
  let B := ContinuousLinearMap.mul ℝ ℂ
  let G := ENNReal.ofReal γ^r
  let θ : ℝ≥0∞ := 3/4
  have hG : G ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hGt : G ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (by unfold θ; finiteness) (by finiteness)).mp
    norm_num [θ, ENNReal.toReal_div]
  have hA' : G⁻¹*A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hG) hA
  have hGeom : Tendsto (fun M : ℕ => G⁻¹*A*θ^M) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hA')
  have hVar (t : NativeUVC3TopDilation) (M : ℕ) :
      (U r-X t M).variation univ ≤ G⁻¹*A*θ^M := by
    have hm : G*(U r-X t M).variation univ ≤ G*∫⁻ x,
        nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U r-X t M).variation := by
      apply mul_le_mul' le_rfl
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have hc := (ENNReal.le_tsum r).trans (hU t M (Nat.zero_le M))
    rw [Nat.sub_zero] at hc
    have hh := mul_le_mul' (le_refl G⁻¹) (hm.trans hc)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hG hGt, one_mul, ← mul_assoc] at hh
  obtain ⟨_,_,_,_,_,_,hp⟩ := nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
  have hv := (hp L hL hside).continuous
  have hFinite (t : NativeUVC3TopDilation) (M : ℕ) : IsFiniteMeasure (X t M).variation :=
    topCoefficient_finiteVariation L hL w (hpos w.property) hv t 0 M χ α j
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have : IsFiniteMeasure (U r-X unit 0).variation :=
    ⟨(hVar unit 0).trans_lt (by rw [pow_zero, mul_one]; exact hA'.lt_top)⟩
  have : IsFiniteMeasure (U r).variation := by
    have := hFinite unit 0
    rw [show U r = (U r-X unit 0)+X unit 0 by abel]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  obtain ⟨hTm,hTb⟩ := c3RestoredTest_measurable_bounded L F hF C hC
  refine ⟨∫ᵛ y, T y ∂[B; U r], fun t => ?_⟩
  have hLimit := pair_tendsto_of_variation (U r) (X t) (hFinite t)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGeom
      (fun _ => zero_le) (hVar t)) T hTm _ hTb
  refine hLimit.congr fun M => ?_
  have := hFinite t M
  have h := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
    L hL w (hpos w.property) hv t 0 M χ α j
  simp only [Nat.cast_zero] at h
  rw [h]
  exact (referenceUV_restoreCoefficient_complexPair L (X t M) F hF C hC).symm

/-- Fixed-period cutoff estimates for a positive retained word whenever the
total number of vertices is positive. In particular, they allow an empty
source word at positive coupling orders. -/
theorem nativeUVC3TopFullPairing_geometric_of_positive_vertices_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ γ > 0, ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ {f q : ℕ} (_ : 2 ≤ f)
      (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
      (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ), Measurable F →
      ∀ C : ℝ, (∀ y, ‖F y‖ ≤ C) →
        let c (t : NativeUVC3TopDilation) (M r : ℕ) :=
          ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r) L hL
              (nativeUVTorusPotential L w hL (hpos w.property)) t 0 M χ α j]
        ∃ A ≥ 0, ∃ b : ℕ → ℂ, ∀ t : NativeUVC3TopDilation, ∀ M r, 0 < r+q →
          ‖c t M r‖ * γ^r ≤ A ∧ ‖c t M r - b r‖ * γ^r ≤ A * (3/4 : ℝ)^M := by
  obtain ⟨κ,hκ,γ,hγ,H⟩ :=
    nativeUVC3Top_positiveSeries_uniformWeight_limit_on_compact K hK hpos ε hε hsmall
  refine ⟨γ,hγ,?_⟩
  intro w L _ hL hside f q hf χ α j F hF C hC c
  obtain ⟨A,hA,HA⟩ := H 0 q f hf
  obtain ⟨U,hU⟩ := HA w w.property L hL hside χ α j
  let X (t : NativeUVC3TopDilation) (M r : ℕ) :=
    nativeUVC3TopCoefficient L w hL (hpos w.property) t 0 M r χ α j
  let T y := ∫ a : ReferenceUVSquareTorus L,
    F (referenceUV_restoreLift L (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))
  let B := ContinuousLinearMap.mul ℝ ℂ
  let p t M r := ∫ᵛ y, T y ∂[B; X t M r]
  let b r := ∫ᵛ y, T y ∂[B; U r]
  let Ktest := C * (volume : Measure (ReferenceUVSquareTorus L)).real univ
  let θ : ℝ≥0∞ := 3/4
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have hθ : θ ≠ ⊤ := by unfold θ; finiteness
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hKtest : 0 ≤ Ktest := mul_nonneg hC₀ ENNReal.toReal_nonneg
  have hW (t : NativeUVC3TopDilation) (M r : ℕ) :
      ENNReal.ofReal γ^r*(U r-X t M r).variation univ ≤ A*θ^M := by
    have hterm := (ENNReal.le_tsum r).trans (hU t M (Nat.zero_le M))
    rw [Nat.sub_zero] at hterm
    refine le_trans (mul_le_mul' le_rfl ?_) hterm
    rw [← lintegral_one]
    exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
  obtain ⟨_,_,_,_,_,_,hp⟩ := nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
  have hv := (hp L hL hside).continuous
  let vertices (r : ℕ) (hr : 0 < r+q) : Nonempty (Fin (r+q)) := ⟨⟨0, hr⟩⟩
  have hFin (t : NativeUVC3TopDilation) (M r : ℕ) (hr : 0 < r+q) :
      IsFiniteMeasure (X t M r).variation := by
    have := vertices r hr
    exact topCoefficient_finiteVariation L hL w (hpos w.property) hv t 0 M χ α j
  have hUF (r : ℕ) (hr : 0 < r+q) : IsFiniteMeasure (U r).variation := by
    let G := ENNReal.ofReal γ^r
    have hG : G ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
    have hGt : G ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have h := mul_le_mul' (le_refl G⁻¹) (hW unit 0 r)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hG hGt, one_mul, pow_zero, mul_one] at h
    have : IsFiniteMeasure (U r-X unit 0 r).variation :=
      ⟨h.trans_lt (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hG) hA).lt_top⟩
    have := hFin unit 0 r hr
    rw [show U r = (U r-X unit 0 r) + X unit 0 r by abel]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  obtain ⟨hTm,hTb⟩ := c3RestoredTest_measurable_bounded L F hF C hC
  let E := Ktest * ‖B‖ * A.toReal
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hKtest (norm_nonneg _)) ENNReal.toReal_nonneg
  have hDiff (t : NativeUVC3TopDilation) (M r : ℕ) (hr : 0 < r+q) :
      ‖p t M r - b r‖ * γ^r ≤ E * (3/4 : ℝ)^M := by
    have := hFin t M r hr
    have := hUF r hr
    have hV : γ^r * (U r-X t M r).variation.real univ ≤ A.toReal * (3/4 : ℝ)^M := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hA (ENNReal.pow_ne_top hθ)) (hW t M r)
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le,
        ← Measure.real_def, show θ.toReal = (3/4 : ℝ) by norm_num [θ, ENNReal.toReal_div]] using h
    have hNorm : ‖p t M r - b r‖ ≤ Ktest * ‖B‖ * (U r-X t M r).variation.real univ := by
      change ‖(∫ᵛ y, T y ∂[B; X t M r]) - (∫ᵛ y, T y ∂[B; U r])‖ ≤ _
      have hInt (Z : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure Z.variation] :
          Z.Integrable T := Integrable.of_bound hTm.aestronglyMeasurable Ktest (.of_forall hTb)
      have : IsFiniteMeasure (U r-X t M r).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
      rw [norm_sub_rev, ← VectorMeasure.integral_sub_vectorMeasure (hInt (U r)) (hInt (X t M r))]
      exact VectorMeasure.norm_integral_le_of_norm_le_const (.of_forall hTb)
    calc
      _ ≤ (Ktest * ‖B‖ * (U r-X t M r).variation.real univ) * γ^r :=
        mul_le_mul_of_nonneg_right hNorm (by positivity)
      _ = (Ktest * ‖B‖) * (γ^r * (U r-X t M r).variation.real univ) := by ring
      _ ≤ E * (3/4 : ℝ)^M := by
        rw [show E * (3/4 : ℝ)^M = (Ktest * ‖B‖) * (A.toReal * (3/4 : ℝ)^M) by simp only [E, mul_assoc]]
        exact mul_le_mul_of_nonneg_left hV (mul_nonneg hKtest (norm_nonneg _))
  have hRestored (t : NativeUVC3TopDilation) (M r : ℕ) (hr : 0 < r+q) : c t M r = p t M r := by
    have := vertices r hr
    have := hFin t M r hr
    change (∫ᵛ y, F y ∂[B; nativeUVC3TopFullCoefficient (r := r) L hL
      (nativeUVTorusPotential L w hL (hpos w.property)) t 0 M χ α j]) = _
    have h := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r)
      L hL w (hpos w.property) hv t 0 M χ α j
    simp only [Nat.cast_zero] at h
    rw [h]
    exact referenceUV_restoreCoefficient_complexPair L (X t M r) F hF C hC
  have hLarge (r : ℕ) (hr : 2 ≤ r) : ‖b r‖*γ^r ≤ E := by
    have hz : X unit 0 r = 0 :=
      nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (by omega) L w hL
        (hpos w.property) hv 0 χ α j
    have hp₀ : p unit 0 r = 0 := by simp only [p, hz, VectorMeasure.integral_zero_vectorMeasure]
    simpa only [hp₀, zero_sub, norm_neg, pow_zero, mul_one] using hDiff unit 0 r (by omega)
  let A' := E + E + ‖b 0‖ + ‖b 1‖*γ
  have hBase (t : NativeUVC3TopDilation) (M r : ℕ) (hr : 0 < r+q) : ‖p t M r‖*γ^r ≤ A' := by
    have hd : ‖p t M r - b r‖*γ^r ≤ E :=
      (hDiff t M r hr).trans (mul_le_of_le_one_right hE (pow_le_one₀ (by norm_num) (by norm_num)))
    have hsum : ‖p t M r‖*γ^r ≤ ‖p t M r - b r‖*γ^r + ‖b r‖*γ^r := by
      rw [← add_mul]
      have h := norm_add_le (p t M r - b r) (b r)
      rw [sub_add_cancel] at h
      exact mul_le_mul_of_nonneg_right h (by positivity)
    have hSmall : ‖b r‖*γ^r ≤ E + ‖b 0‖ + ‖b 1‖*γ := by
      have h1 := mul_nonneg (norm_nonneg (b 1)) hγ.le
      rcases lt_or_ge r 2 with hr | hr
      · interval_cases r <;> simp only [pow_zero, pow_one, mul_one] <;>
          linarith [norm_nonneg (b 0)]
      · exact (hLarge r hr).trans (by linarith [norm_nonneg (b 0)])
    exact hsum.trans ((add_le_add hd hSmall).trans_eq (by unfold A'; ring))
  have hEA : E ≤ A' := by
    unfold A'
    linarith [norm_nonneg (b 0), mul_nonneg (norm_nonneg (b 1)) hγ.le]
  refine ⟨A', hE.trans hEA, b, fun t M r hr => ?_⟩
  rw [hRestored t M r hr]
  exact ⟨hBase t M r hr, (hDiff t M r hr).trans
    (mul_le_mul_of_nonneg_right hEA (by positivity))⟩

/-- A bounded Haar test of the restored positive-field coefficients has a
geometric coupling-order majorant and a geometric cutoff error on the same
radius. The limiting coefficients are independent of the upper dilation. -/
theorem nativeUVC3TopFullMarkedPairing_geometric_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ γ > 0, ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ {f q : ℕ} [Nonempty (Fin q)] (_ : 2 ≤ f)
      (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
      (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ), Measurable F →
      ∀ C : ℝ, (∀ y, ‖F y‖ ≤ C) →
        let c (t : NativeUVC3TopDilation) (M r : ℕ) :=
          ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r) L hL
              (nativeUVTorusPotential L w hL (hpos w.property)) t 0 M χ α j]
        ∃ A ≥ 0, ∃ b : ℕ → ℂ, ∀ t : NativeUVC3TopDilation, ∀ M r,
          ‖c t M r‖ * γ^r ≤ A ∧ ‖c t M r - b r‖ * γ^r ≤ A * (3/4 : ℝ)^M := by
  obtain ⟨γ, hγ, H⟩ :=
    nativeUVC3TopFullPairing_geometric_of_positive_vertices_on_compact K hK hpos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro w L _ hL hside f q _ hf χ α j F hF C hC
  obtain ⟨A, hA, b, hb⟩ := H w L hL hside hf χ α j F hF C hC
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin q))
  exact ⟨A, hA, b, fun t M r => hb t M r (by have := i.isLt; omega)⟩

/-- The marked, positive-field coefficient pairings can be summed over
coupling order on a common disc before removing the upper cutoff. Its
radius precedes the period, mark labels, exterior degree and test. The
same holomorphic limit works for every residual dilation. -/
theorem nativeUVC3TopFullMarkedPairing_analyticCutoffLimit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ γ > 0, ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
    ∀ {f q : ℕ} [Nonempty (Fin q)] (_ : 2 ≤ f)
      (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
      (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ), Measurable F →
      ∀ C : ℝ, (∀ y, ‖F y‖ ≤ C) →
        let c (t : NativeUVC3TopDilation) (M r : ℕ) :=
          ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r) L hL
              (nativeUVTorusPotential L w hL (hpos w.property)) t 0 M χ α j]
        let D := Metric.ball (0 : ℂ) γ
        ∃ b : ℕ → ℂ, ∀ t : NativeUVC3TopDilation,
          (∀ M, AnalyticOnNhd ℂ (fun g => ∑' r, c t M r * g^r) D) ∧
          AnalyticOnNhd ℂ (fun g => ∑' r, b r * g^r) D ∧
          TendstoLocallyUniformlyOn (fun M (g : ℂ) => ∑' r, c t M r * g^r)
            (fun g => ∑' r, b r * g^r) atTop D := by
  obtain ⟨γ, hγ, H⟩ := nativeUVC3TopFullMarkedPairing_geometric_on_compact K hK hpos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro w L _ hL hside f q _ hf χ α j F hF C hC c D
  obtain ⟨A, _, b, h⟩ := H w L hL hside hf χ α j F hF C hC
  refine ⟨b, fun t => ?_⟩
  let R : ℝ≥0 := ⟨γ, hγ.le⟩
  have hR : 0 < R := hγ
  exact referenceUV_sourcePairing_analyticCutoffLimit_of_geometric (c t) b R hR A (3/4)
    (by norm_num) (by norm_num) (fun M r => (h t M r).1) (fun M r => (h t M r).2)

end TiltedIsing.Impl.Reference
