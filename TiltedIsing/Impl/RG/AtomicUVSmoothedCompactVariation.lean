-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedVolume
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedIterated
import TiltedIsing.Impl.Reference.NativeUVInputC3UniformVolumeLimit
import Mathlib.Tactic

/-! # Compact coupling budget for the smoothed UV scalar -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Keep the fixed-period UV limit and its plane limit in total variation
at each coupling order. The UV error and the fixed-period limit's mass
have one common geometric coupling budget, independent of both labels. -/
theorem nativeUVC3TopSmoothed_totalVariation_on_interval {lo hi : ℝ}
    (hlo : 0 < lo) :
    let K := Icc lo hi
    let hpos : K ⊆ Ioi 0 := fun _ hw => hlo.trans_le hw.1
    ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (w : K) (t : NativeUVC3TopDilation)
        (χ : Fin 2 → Bool),
      let X (L : Ici (1 : ℝ)) (top : NativeUVC3TopDilation) (M r : ℕ) :=
        let hL := zero_lt_one.trans_le L.property
        letI : Fact (0 < L.val) := ⟨hL⟩
        nativeUVC3TopSmoothed L w hL (hpos w.property) top M r χ
      ∃ (U : Ici (1 : ℝ) → ℕ → VectorMeasure (ℝ × ℝ) ℂ)
        (V : ℕ → VectorMeasure (ℝ × ℝ) ℂ),
        (∀ L top M r, (ENNReal.ofReal γ)^r * VectorMeasure.etvDist (X L top M r) (U L r) ≤
          A * (3/4 : ℝ≥0∞)^M) ∧
        (∀ L r, (ENNReal.ofReal γ)^r * (U L r).variation univ ≤ A) ∧
        (∀ r, Tendsto (fun L => VectorMeasure.etvDist (U L r) (V r)) atTop (𝓝 0)) ∧
        ∀ r, Tendsto (fun M => VectorMeasure.etvDist (nativeUVC3TopPlaneSmoothed t w M r χ) (V r))
          atTop (𝓝 0) := by
  intro K hpos
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ,hκ,γ,hγ,A,hA,H⟩ := nativeUVC3TopSmoothedSeries_limit_on_compact
    K isCompact_Icc hpos ε hε hsmall
  refine ⟨γ, hγ, A, hA, ?_⟩
  intro w t χ X
  have hw : 0 < (w : ℝ) := hpos w.property
  let Side := Ici (1 : ℝ)
  have hChoose (L : Side) :=
    let hL := zero_lt_one.trans_le L.property
    letI : Fact (0 < L.val) := ⟨hL⟩
    H w w.property L.val hL L.property χ
  choose U hU using hChoose
  let G := ENNReal.ofReal γ
  let θ : ℝ≥0∞ := 3/4
  have hG : G ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hG' : G ≠ ⊤ := ENNReal.ofReal_ne_top
  have hθ : θ < 1 := by norm_num [θ, ENNReal.div_lt_iff]
  have hwgt (x : ℝ × ℝ) : 1 ≤ ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖) := by
    unfold referenceUV_edgeWeight
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
      (Real.one_le_exp (by positivity))
  have hUV (L : Side) (top : NativeUVC3TopDilation) (M r : ℕ) :
      G^r * VectorMeasure.etvDist (X L top M r) (U L r) ≤ A*θ^M := by
    rw [VectorMeasure.etvDist_comm]
    refine (mul_le_mul' le_rfl ?_).trans ((ENNReal.le_tsum r).trans (hU L top M))
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono hwgt
  have hmass (L : Side) (r : ℕ) : G^r * (U L r).variation univ ≤ A := by
    let hL := zero_lt_one.trans_le L.property
    let periodPositive : Fact (0 < L.val) := ⟨hL⟩
    obtain ⟨_,_,_,_,_,_, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
    have h := hUV L ⟨1, by norm_num⟩ 0 r
    rw [show X L ⟨1, by norm_num⟩ 0 r = 0 from smoothed_unit_empty w L hL hw
      (hPot L hL L.property).continuous r χ, VectorMeasure.etvDist_comm] at h
    simpa only [VectorMeasure.etvDist, sub_zero, pow_zero, mul_one] using h
  have hPlane (r : ℕ) : ∃ V : VectorMeasure (ℝ × ℝ) ℂ,
      Tendsto (fun L : Side => VectorMeasure.etvDist (U L r) V) atTop (𝓝 0) ∧
      Tendsto (fun M => VectorMeasure.etvDist (nativeUVC3TopPlaneSmoothed t w M r χ) V) atTop (𝓝 0) := by
    let P (M : ℕ) := nativeUVC3TopPlaneSmoothed t w M r χ
    have hper (M : ℕ) (η : ℝ≥0∞) (hη : 0 < η) :
        ∀ᶠ L : Side in atTop, ∀ _ : Unit, VectorMeasure.etvDist (P M) (X L t M r) ≤ η := by
      obtain ⟨L₀,hL₀⟩ := nativeUVC3TopSmoothed_volume_on_interval hw le_rfl t M r χ η hη
      let lower : Side := ⟨max 1 L₀, le_max_left _ _⟩
      filter_upwards [eventually_ge_atTop lower] with L hL _
      let hp := zero_lt_one.trans_le L.property
      let periodPositive : Fact (0 < L.val) := ⟨hp⟩
      rw [VectorMeasure.etvDist_comm]
      exact (hL₀ L hp ((le_max_right _ _).trans hL) w ⟨le_rfl,le_rfl⟩).le
    have hcut (_ : Unit) (L : Side) (M : ℕ) :
        VectorMeasure.etvDist (X L t M r) (U L r) ≤ ((G^r)⁻¹*A)*θ^M := by
      have h := mul_le_mul' (le_refl ((G^r)⁻¹)) (hUV L t M r)
      rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hG) (ENNReal.pow_ne_top hG'), one_mul] at h
      exact h.trans_eq (by ac_rfl)
    have hB := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero r hG)) hA
    obtain ⟨V,hP,hV⟩ := uniform_volume_limit_of_geometric (l := (atTop : Filter Side))
      (fun _ : Unit => fun L M => X L t M r) (fun _ L => U L r) (fun _ => P)
      ((G^r)⁻¹*A) θ hB hθ hcut hper
    refine ⟨V (), ENNReal.tendsto_nhds_zero.mpr (fun η hη => (hV η hη).mono fun _ h => h ()), ?_⟩
    have hA' : (2 * ((G^r)⁻¹*A)) * (1-θ)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hB)
        (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hθ).ne')
    have he := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hA')
    rw [mul_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) (hP ())
  choose V hV hP using hPlane
  exact ⟨U, V, hUV, hmass, hV, hP⟩

end TiltedIsing.Impl.Reference
