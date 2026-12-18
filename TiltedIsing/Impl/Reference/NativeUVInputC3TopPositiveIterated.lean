-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformWeightLimit
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
import TiltedIsing.Impl.Reference.NativeUVInputC3UniformVolumeLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # The positive-field iterated limit at a fixed coupling order

The same fixed-period limits work for the whole compact width family
and every upper dilation. Fixed-order total variation converges
uniformly over this family as the real side tends to infinity.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The positive-field fixed-period cutoff estimate and the
fixed-order plane limit of the same coefficients. The planar
approximation retains a fixed upper dilation along the cofinal sequence. -/
theorem nativeUVC3Top_positiveCoefficient_iterated_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (t : NativeUVC3TopDilation) :
    ∃ κ > 0, ∃ γ > 0, ∀ (h q f : ℕ), 2 ≤ f →
      ∀ (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q),
      let X := (Fin f ⊕ Fin q) → ℝ × ℝ
      let Side := {L : ℝ // 1 ≤ L}
      ∃ (U : K → Side → ℕ → VectorMeasure X ℂ)
        (V : K → ℕ → VectorMeasure X ℂ) (A : ℝ≥0∞), A ≠ ⊤ ∧
        (∀ (w : K) (L : Side) (t : NativeUVC3TopDilation) (M : ℕ), h ≤ M →
          let hL := zero_lt_one.trans_le L.property
          letI : Fact (0 < L.val) := ⟨hL⟩
          (∑' r, ENNReal.ofReal γ ^ r * ∫⁻ x,
            nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂
              (U w L r - nativeUVC3TopCoefficient L w hL (hpos w.property) t h M r χ α j).variation)
            ≤ A*(3/4 : ℝ≥0∞)^(M-h)) ∧
        ∀ (r : ℕ) (η : ℝ≥0∞), 0 < η →
          ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
            VectorMeasure.etvDist (U w L r) (V w r) ≤ η := by
  classical
  have hinterval : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ K ⊆ Icc a b := by
    by_cases hKn : K.Nonempty
    · obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hKn continuous_id.continuousOn
      obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hKn continuous_id.continuousOn
      exact ⟨a,b,hpos ha,hmin hb,fun w hw => ⟨hmin hw,hmax hw⟩⟩
    · exact ⟨1,1,zero_lt_one,le_rfl,fun w hw => (hKn ⟨w,hw⟩).elim⟩
  obtain ⟨a,b,ha,hab,hset⟩ := hinterval
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_positiveSeries_uniformWeight_limit_on_compact K hK hpos ε hε hsmall
  refine ⟨κ,hκ,γ,hγ,?_⟩
  intro h q f hf χ α j X Side
  obtain ⟨A,hA,HL⟩ := H h q f hf
  let slots : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  let θ : ℝ≥0∞ := 3/4
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (by unfold θ; finiteness) (by finiteness)).mp
    norm_num [θ, ENNReal.toReal_div]
  let hp (L : Side) : 0 < L.val := zero_lt_one.trans_le L.property
  let W (w : K) (L : Side) (N r : ℕ) :=
    letI : Fact (0 < L.val) := ⟨hp L⟩
    nativeUVC3TopCoefficient L w (hp L) (hpos w.property) t h (h+N) r χ α j
  have hchoose (w : K) (L : Side) :=
    letI : Fact (0 < L.val) := ⟨hp L⟩
    HL w w.property L (hp L) L.property χ α j
  choose U hU using hchoose
  have hUtv (r : ℕ) (w : K) (L : Side) (N : ℕ) :
      VectorMeasure.etvDist (W w L N r) (U w L r) ≤ ((ENNReal.ofReal γ)^r)⁻¹*A*θ^N := by
    letI : Fact (0 < L.val) := ⟨hp L⟩
    let g := (ENNReal.ofReal γ)^r
    let D (k : ℕ) := (ENNReal.ofReal γ)^k * ∫⁻ x,
      nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U w L k - W w L N k).variation
    have hg : g ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
    have hgt : g ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hsum : (∑' k, D k) ≤ A*θ^N := by
      simpa only [D, W, θ, Nat.add_sub_cancel_left] using hU w L t (h+N) (Nat.le_add_right h N)
    have hterm : g * VectorMeasure.etvDist (W w L N r) (U w L r) ≤ D r := by
      rw [VectorMeasure.etvDist_comm]
      apply mul_le_mul' le_rfl
      unfold VectorMeasure.etvDist
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have hpay := mul_le_mul' (le_rfl (a := g⁻¹)) (hterm.trans ((ENNReal.le_tsum r).trans hsum))
    rw [← mul_assoc, ENNReal.inv_mul_cancel hg hgt, one_mul, ← mul_assoc] at hpay
    exact hpay
  have hV (r : ℕ) : ∃ V : K → VectorMeasure X ℂ,
      ∀ (η : ℝ≥0∞), 0 < η → ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
        VectorMeasure.etvDist (U w L r) (V w) ≤ η := by
    let g := (ENNReal.ofReal γ)^r
    have hg : g ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
    have hAt : g⁻¹*A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hg) hA
    let P (w : K) (N : ℕ) :=
      if 0 < r+q then nativeUVC3TopPlaneCoefficient (r := r) t w h (h+N) χ α j else 0
    have hperiod (N : ℕ) (η : ℝ≥0∞) (hη : 0 < η) :
        ∀ᶠ L in (atTop : Filter Side), ∀ w : K,
          VectorMeasure.etvDist (P w N) (W w L N r) ≤ η := by
      by_cases hrq : 0 < r+q
      · let vertices : Nonempty (Fin (r+q)) := ⟨⟨0,hrq⟩⟩
        obtain ⟨L₀,hL₀⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r) ha hab t h (h+N)
          (Nat.le_add_right h N) χ α j η hη
        let lower : Side := ⟨max 1 L₀,le_max_left _ _⟩
        filter_upwards [eventually_ge_atTop lower] with L hL w
        letI : Fact (0 < L.val) := ⟨hp L⟩
        simpa only [P, W, ite_eq_left hrq, VectorMeasure.etvDist] using
          (hL₀ L (hp L) ((le_max_right _ _).trans hL) w (hset w.property)).le
      · filter_upwards with L w
        letI : Fact (0 < L.val) := ⟨hp L⟩
        have hf' : 4*r+2*q < f := by omega
        have hz := nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt hf' L w (hp L) (hpos w.property)
          t h (h+N) χ α j
        simp only [P, W, ite_eq_right hrq, hz, VectorMeasure.etvDist, sub_zero,
          VectorMeasure.variation_zero, Measure.coe_zero, Pi.zero_apply, zero_le]
    obtain ⟨V,_,hV⟩ := uniform_volume_limit_of_geometric (fun w L N => W w L N r)
      (fun w L => U w L r) P (g⁻¹*A) θ hAt hθ (hUtv r) hperiod
    exact ⟨V,hV⟩
  choose V hV using hV
  exact ⟨U,fun w r => V r w,A,hA,hU,hV⟩

end TiltedIsing.Impl.Reference
