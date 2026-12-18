-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.TestFourier
public import TiltedIsing.Impl.Height.CurlCovarianceAlgebra
import Mathlib.Tactic

/-!
# The homogeneous part of the edge spectral density

Limiting-direction argument of `thm:height-spectral-density` (the proof of Theorem 5.54 [`thm:height-spectral-density`]): a real matrix function that is homogeneous of degree zero and approximates, up to
`K ‖p‖^ε`, an almost everywhere positive semidefinite and curl-free matrix function is itself
positive semidefinite and curl-free in every direction (continuity of the angular multipliers plus
an almost-everywhere inequality on an open set). The homogeneous part is then determined by
`curlCovarianceAlgebra` (`lem:curl-covariance-algebra`).
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace TiltedIsing.Impl.Height

noncomputable section

local notation "Plane" => HeightTestPlane

/-- A continuous inequality that holds almost everywhere on an open set holds everywhere there. -/
theorem le_of_ae_le_of_continuousOn {U : Set Plane} (hU : IsOpen U) {f g : Plane → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ᵐ p ∂(volume.restrict U), f p ≤ g p) : ∀ p ∈ U, f p ≤ g p := by
  have h1 : (fun p => max (f p) (g p)) =ᵐ[volume.restrict U] g := by
    filter_upwards [h] with p hp using max_eq_right hp
  intro p hp
  have := Measure.eqOn_open_of_ae_eq h1 hU (continuous_max.comp_continuousOn (hf.prodMk hg)) hg hp
  exact le_of_max_le_left this.le

private theorem isOpen_ball_sub_zero (r : ℝ) : IsOpen (ball (0 : Plane) r \ {0}) :=
  isOpen_ball.sdiff isClosed_singleton

private theorem continuous_norm_rpow {ε : ℝ} (hε : 0 ≤ ε) : Continuous fun p : Plane => ‖p‖ ^ ε :=
  (Real.continuous_rpow_const hε).comp continuous_norm

/-- Limiting-direction lemma, lower bound. -/
theorem nonneg_of_ae_lower_bound {m : Plane → ℝ} (hcont : ContinuousOn m {p | p ≠ 0})
    (hhom : ∀ (p : Plane) (t : ℝ), p ≠ 0 → 0 < t → m (t • p) = m p)
    {r K ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hae : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), -(K * ‖p‖ ^ ε) ≤ m p) :
    ∀ p : Plane, p ≠ 0 → 0 ≤ m p := by
  set U : Set Plane := ball (0 : Plane) r \ {0} with hUdef
  have hU : IsOpen U := isOpen_ball_sub_zero r
  have hUsub : U ⊆ {p | p ≠ 0} := fun p hp => hp.2
  have hae' : ∀ᵐ p ∂(volume.restrict U), -(K * ‖p‖ ^ ε) ≤ m p :=
    ae_restrict_of_ae_restrict_of_subset (fun p hp => hp.1) hae
  have hmain := le_of_ae_le_of_continuousOn hU
    (f := fun p => -(K * ‖p‖ ^ ε)) (g := m)
    (continuous_norm_rpow hε.le |>.const_mul K |>.neg).continuousOn (hcont.mono hUsub) hae'
  intro p hp
  have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), -(K * (t * ‖p‖) ^ ε) ≤ m p := by
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (r / ‖p‖) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [this] with t ht
    have htp : t • p ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
        have := ht.2
        rw [lt_div_iff₀ hnp] at this
        exact this
      · simp only [mem_singleton_iff, smul_eq_zero, not_or]
        exact ⟨ht.1.ne', hp⟩
    have h1 := hmain _ htp
    rw [hhom p t hp ht.1, norm_smul, Real.norm_of_nonneg ht.1.le] at h1
    exact h1
  have hlim : Tendsto (fun t : ℝ => -(K * (t * ‖p‖) ^ ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => -(K * (t * ‖p‖) ^ ε) :=
      (((Real.continuous_rpow_const hε.le).comp (continuous_id.mul continuous_const)).const_mul K).neg
    have := hc.tendsto 0
    simp only [zero_mul, Real.zero_rpow hε.ne', mul_zero, neg_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  exact le_of_tendsto hlim hev

/-- Limiting-direction lemma, vanishing of a degree-one homogeneous function. -/
theorem eq_zero_of_ae_upper_bound {F : Plane → ℝ} (hcont : ContinuousOn F {p | p ≠ 0})
    (hhom : ∀ (p : Plane) (t : ℝ), p ≠ 0 → 0 < t → F (t • p) = t * F p)
    {r K ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hae : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), |F p| ≤ K * ‖p‖ ^ (1 + ε)) :
    ∀ p : Plane, p ≠ 0 → F p = 0 := by
  set U : Set Plane := ball (0 : Plane) r \ {0} with hUdef
  have hU : IsOpen U := isOpen_ball_sub_zero r
  have hUsub : U ⊆ {p | p ≠ 0} := fun p hp => hp.2
  have hae' : ∀ᵐ p ∂(volume.restrict U), |F p| ≤ K * ‖p‖ ^ (1 + ε) :=
    ae_restrict_of_ae_restrict_of_subset (fun p hp => hp.1) hae
  have hg : ContinuousOn (fun p : Plane => K * ‖p‖ ^ (1 + ε)) U :=
    ((continuous_norm_rpow (by linarith)).const_mul K).continuousOn
  have hup := le_of_ae_le_of_continuousOn hU (f := fun p => F p) (g := fun p => K * ‖p‖ ^ (1 + ε))
    (hcont.mono hUsub) hg (by filter_upwards [hae'] with p hp using (le_abs_self _).trans hp)
  have hlo := le_of_ae_le_of_continuousOn hU (f := fun p => -F p) (g := fun p => K * ‖p‖ ^ (1 + ε))
    (hcont.mono hUsub).neg hg (by filter_upwards [hae'] with p hp using (neg_le_abs _).trans hp)
  intro p hp
  have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |F p| ≤ K * t ^ ε * ‖p‖ ^ (1 + ε) := by
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (r / ‖p‖) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [this] with t ht
    have htp : t • p ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
        have := ht.2
        rw [lt_div_iff₀ hnp] at this
        exact this
      · simp only [mem_singleton_iff, smul_eq_zero, not_or]
        exact ⟨ht.1.ne', hp⟩
    have h1 := hup _ htp
    have h2 := hlo _ htp
    rw [hhom p t hp ht.1, norm_smul, Real.norm_of_nonneg ht.1.le] at h1 h2
    have h3 : t * |F p| ≤ K * (t * ‖p‖) ^ (1 + ε) := by
      rw [← abs_of_pos ht.1, ← abs_mul]
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [abs_of_pos ht.1] <;> linarith
    rw [Real.mul_rpow ht.1.le hnp.le, Real.rpow_add ht.1, Real.rpow_one] at h3
    have h4 : t * |F p| ≤ t * (K * t ^ ε * ‖p‖ ^ (1 + ε)) := by linarith [h3]
    exact le_of_mul_le_mul_left h4 ht.1
  have hlim : Tendsto (fun t : ℝ => K * t ^ ε * ‖p‖ ^ (1 + ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => K * t ^ ε * ‖p‖ ^ (1 + ε) :=
      (((Real.continuous_rpow_const hε.le)).const_mul K).mul continuous_const
    have := hc.tendsto 0
    simp only [Real.zero_rpow hε.ne', mul_zero, zero_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have : |F p| ≤ 0 := ge_of_tendsto hlim hev
  exact abs_nonpos_iff.1 this

private theorem norm_add_six_le (a b c d e f : ℂ) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  calc ‖a + b + c + d + e + f‖ ≤ ‖a + b + c + d + e‖ + ‖f‖ := norm_add_le _ _
    _ ≤ ‖a + b + c + d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a + b + c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _

private theorem rpow_aux {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ρ * ρ ^ ε ≤ ρ ^ (1 + ε) ∧ ρ ^ 2 ≤ ρ ^ (1 + ε) ∧ ρ ^ 2 * ρ ^ ε ≤ ρ ^ (1 + ε) := by
  have h1 : ρ * ρ ^ ε = ρ ^ (1 + ε) := by rw [Real.rpow_add hρ0, Real.rpow_one]
  have h2 : ρ ^ 2 ≤ ρ ^ (1 + ε) := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (show 1 + ε ≤ (2 : ℝ) by linarith)
    simpa [Real.rpow_two] using this
  have h3 : ρ ^ 2 * ρ ^ ε ≤ ρ ^ (1 + ε) := by
    have hε' : ρ ^ ε ≤ 1 := Real.rpow_le_one hρ0.le hρ1 hε.le
    calc ρ ^ 2 * ρ ^ ε ≤ ρ ^ 2 * 1 := by gcongr
      _ ≤ ρ ^ (1 + ε) := by simpa using h2
  exact ⟨h1.le, h2, h3⟩

/-- Abstract limiting-direction step: a homogeneous real matrix function that approximates, up to
`K ‖p‖^ε`, an almost-everywhere positive semidefinite matrix function with an almost-everywhere
curl identity is itself positive semidefinite and curl free everywhere. -/
theorem homogeneous_psd_curl {m : Plane → Fin 2 → Fin 2 → ℝ} {Sig : Plane → Fin 2 → Fin 2 → ℂ}
    {R : Plane → Fin 2 → ℂ} {r K ε M : ℝ}
    (hcont : ∀ i j, ContinuousOn (fun p => m p i j) {p | p ≠ 0})
    (hhom : ∀ (p : Plane) (t : ℝ), p ≠ 0 → 0 < t → ∀ i j, m (t • p) i j = m p i j)
    (hM : ∀ p i j, |m p i j| ≤ M) (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hK : 0 ≤ K)
    (hclose : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j,
      ‖Sig p i j - (m p i j : ℂ)‖ ≤ K * ‖p‖ ^ ε)
    (hpsd : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ u : Fin 2 → ℂ,
      0 ≤ ∑ i, ∑ j, conj (u i) * Sig p i j * u j)
    (hR : ∀ p : Plane, ‖p‖ ≤ 1 → ∀ i, ‖R p i‖ ≤ ‖p‖ ^ 2)
    (hcurl : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ j,
      (Complex.I * (p 1 : ℂ) + R p 1) * Sig p 0 j = (Complex.I * (p 0 : ℂ) + R p 0) * Sig p 1 j) :
    (∀ p : Plane, p ≠ 0 → ∀ x : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, x i * x j * m p i j) ∧
    (∀ p : Plane, p ≠ 0 → ∀ j, p 1 * m p 0 j = p 0 * m p 1 j) := by
  have hne : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), p ≠ 0 := by
    refine ae_restrict_of_ae ?_
    have : (volume : Measure Plane) {0} = 0 := measure_singleton 0
    have h2 : ∀ᵐ p ∂(volume : Measure Plane), p ∉ ({0} : Set Plane) :=
      (measure_eq_zero_iff_ae_notMem.1 this)
    exact h2.mono fun p hp => by simpa using hp
  constructor
  · intro p0 hp0 x
    set c : ℝ := K * (|x 0| + |x 1|) ^ 2 with hc
    have hcnn : 0 ≤ c := by positivity
    have hQ := nonneg_of_ae_lower_bound (r := r) (K := c) (ε := ε)
      (m := fun p => ∑ i, ∑ j, x i * x j * m p i j)
      (by
        refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
        exact continuousOn_const.mul (hcont i j))
      (fun p t hp ht => by simp only [hhom p t hp ht])
      hr hε ?_
    · exact hQ p0 hp0
    · filter_upwards [hclose, hpsd, hne] with p hcl hps hp0'
      have h1 := hps (fun i => (x i : ℂ))
      have h2 := (Complex.nonneg_iff.1 h1).1
      simp only [Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.conj_ofReal,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul] at h2
      simp only [Fin.sum_univ_two]
      have hd : ∀ i j, |(Sig p i j).re - m p i j| ≤ K * ‖p‖ ^ ε := fun i j => by
        have := hcl i j
        have h3 : |(Sig p i j).re - m p i j| ≤ ‖Sig p i j - (m p i j : ℂ)‖ := by
          have := Complex.abs_re_le_norm (Sig p i j - (m p i j : ℂ))
          simpa using this
        exact h3.trans this
      set ρ := K * ‖p‖ ^ ε with hρ
      have hρ0 : 0 ≤ ρ := by positivity
      have e : ∀ i j, x i * x j * m p i j ≥ x i * x j * (Sig p i j).re - |x i| * |x j| * ρ := by
        intro i j
        have h4 := abs_le.1 (hd i j)
        have h5 : |x i * x j| = |x i| * |x j| := abs_mul _ _
        have h6 : |x i * x j * ((Sig p i j).re - m p i j)| ≤ |x i| * |x j| * ρ := by
          rw [abs_mul, h5]
          exact mul_le_mul_of_nonneg_left (hd i j) (by positivity)
        have h7 := (abs_le.1 h6).2
        nlinarith [h7]
      have := e 0 0; have := e 0 1; have := e 1 0; have := e 1 1
      have hexp : c * ‖p‖ ^ ε = (|x 0| + |x 1|) ^ 2 * ρ := by rw [hc, hρ]; ring
      rw [hexp]
      nlinarith [h2, e 0 0, e 0 1, e 1 0, e 1 1, abs_nonneg (x 0), abs_nonneg (x 1)]
  · intro p0 hp0 j
    have hF := eq_zero_of_ae_upper_bound (r := r) (K := 4 * K + 2 * M) (ε := ε)
      (F := fun p => p 1 * m p 0 j - p 0 * m p 1 j)
      (by
        refine ContinuousOn.sub ?_ ?_
        · exact (by fun_prop : Continuous fun p : Plane => p 1).continuousOn.mul (hcont 0 j)
        · exact (by fun_prop : Continuous fun p : Plane => p 0).continuousOn.mul (hcont 1 j))
      (fun p t hp ht => by
        simp only [PiLp.smul_apply, smul_eq_mul, hhom p t hp ht]
        ring)
      hr hε ?_
    · have := hF p0 hp0
      linarith
    · filter_upwards [hclose, hcurl, hne, ae_restrict_mem (measurableSet_ball (x := (0 : Plane)) (ε := r))]
        with p hcl hc hp0' hmem
      have hρ0 : 0 < ‖p‖ := norm_pos_iff.2 hp0'
      have hpr : ‖p‖ < r := by simpa using hmem
      have hρ1 : ‖p‖ ≤ 1 := (hpr.trans_le hr1).le
      set ρ := ‖p‖ with hρ
      obtain ⟨a1, a2, a3⟩ := rpow_aux hρ0 hρ1 hε hε1
      have hpi : ∀ i, |p i| ≤ ρ := fun i => by
        have := PiLp.norm_apply_le p i
        simpa using this
      set E0 : ℂ := Sig p 0 j - (m p 0 j : ℂ) with hE0
      set E1 : ℂ := Sig p 1 j - (m p 1 j : ℂ) with hE1
      have hE0n : ‖E0‖ ≤ K * ρ ^ ε := hcl 0 j
      have hE1n : ‖E1‖ ≤ K * ρ ^ ε := hcl 1 j
      have hR0 := hR p hρ1 0
      have hR1 := hR p hρ1 1
      have key : Complex.I * ((p 1 * m p 0 j - p 0 * m p 1 j : ℝ) : ℂ) =
          (-Complex.I * (p 1 : ℂ) * E0) + (-(R p 1 * (m p 0 j : ℂ))) + (-(R p 1 * E0)) +
          (Complex.I * (p 0 : ℂ) * E1) + (R p 0 * (m p 1 j : ℂ)) + (R p 0 * E1) := by
        have h := hc j
        simp only [hE0, hE1]
        push_cast
        linear_combination h
      have hnorm := norm_add_six_le (-Complex.I * (p 1 : ℂ) * E0) (-(R p 1 * (m p 0 j : ℂ)))
        (-(R p 1 * E0)) (Complex.I * (p 0 : ℂ) * E1) (R p 0 * (m p 1 j : ℂ)) (R p 0 * E1)
      rw [← key, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
      simp only [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] at hnorm
      have hm0 := hM p 0 j
      have hm1 := hM p 1 j
      have hKρ : 0 ≤ K * ρ ^ ε := by positivity
      have t1 : |p 1| * ‖E0‖ ≤ ρ * (K * ρ ^ ε) :=
        mul_le_mul (hpi 1) hE0n (norm_nonneg _) hρ0.le
      have t4 : |p 0| * ‖E1‖ ≤ ρ * (K * ρ ^ ε) :=
        mul_le_mul (hpi 0) hE1n (norm_nonneg _) hρ0.le
      have t2 : ‖R p 1‖ * |m p 0 j| ≤ ρ ^ 2 * M :=
        mul_le_mul hR1 hm0 (abs_nonneg _) (by positivity)
      have t5 : ‖R p 0‖ * |m p 1 j| ≤ ρ ^ 2 * M :=
        mul_le_mul hR0 hm1 (abs_nonneg _) (by positivity)
      have t3 : ‖R p 1‖ * ‖E0‖ ≤ ρ ^ 2 * (K * ρ ^ ε) :=
        mul_le_mul hR1 hE0n (norm_nonneg _) (by positivity)
      have t6 : ‖R p 0‖ * ‖E1‖ ≤ ρ ^ 2 * (K * ρ ^ ε) :=
        mul_le_mul hR0 hE1n (norm_nonneg _) (by positivity)
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hm0
      have hfin : |p 1 * m p 0 j - p 0 * m p 1 j| ≤ (4 * K + 2 * M) * ρ ^ (1 + ε) := by
        have e1 : ρ * (K * ρ ^ ε) ≤ K * ρ ^ (1 + ε) := by
          calc ρ * (K * ρ ^ ε) = K * (ρ * ρ ^ ε) := by ring
            _ ≤ K * ρ ^ (1 + ε) := mul_le_mul_of_nonneg_left a1 hK
        have e3 : ρ ^ 2 * (K * ρ ^ ε) ≤ K * ρ ^ (1 + ε) := by
          calc ρ ^ 2 * (K * ρ ^ ε) = K * (ρ ^ 2 * ρ ^ ε) := by ring
            _ ≤ K * ρ ^ (1 + ε) := mul_le_mul_of_nonneg_left a3 hK
        have e2 : ρ ^ 2 * M ≤ M * ρ ^ (1 + ε) := by
          calc ρ ^ 2 * M = M * ρ ^ 2 := by ring
            _ ≤ M * ρ ^ (1 + ε) := mul_le_mul_of_nonneg_left a2 hM0
        linarith
      exact hfin

/-- The complex linear form `L(p) = (A_D p)_1 + i (A_D p)_2` of the dispersion matrix. -/
def heightComplexForm (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) : ℂ := ⟨AD p 0, AD p 1⟩

/-- The complex form as a real linear map on coordinate vectors. -/
def heightComplexFormLin (AD : Plane ≃ₗ[ℝ] Plane) : (Fin 2 → ℝ) →ₗ[ℝ] ℂ where
  toFun x := heightComplexForm AD (WithLp.toLp 2 x)
  map_add' x y := by
    apply Complex.ext <;> simp [heightComplexForm]
  map_smul' c x := by
    apply Complex.ext <;> simp [heightComplexForm]

theorem heightComplexFormLin_apply (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) :
    heightComplexFormLin AD ((EuclideanSpace.equiv (Fin 2) ℝ) p) = heightComplexForm AD p := rfl

theorem heightComplexForm_smul (AD : Plane ≃ₗ[ℝ] Plane) (t : ℝ) (p : Plane) :
    heightComplexForm AD (t • p) = (t : ℂ) * heightComplexForm AD p := by
  apply Complex.ext <;> simp [heightComplexForm]

theorem heightComplexForm_ne_zero (AD : Plane ≃ₗ[ℝ] Plane) {p : Plane} (hp : p ≠ 0) :
    heightComplexForm AD p ≠ 0 := by
  intro h
  apply hp
  have h0 : AD p 0 = 0 := by simpa [heightComplexForm] using congrArg Complex.re h
  have h1 : AD p 1 = 0 := by simpa [heightComplexForm] using congrArg Complex.im h
  have : AD p = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  exact (AD.map_eq_zero_iff).1 this

theorem continuous_heightComplexForm (AD : Plane ≃ₗ[ℝ] Plane) :
    Continuous (heightComplexForm AD) := by
  have h0 : Continuous fun p : Plane => AD p 0 := by
    have := (LinearMap.continuous_of_finiteDimensional AD.toLinearMap)
    exact (by fun_prop : Continuous fun q : Plane => q 0).comp this
  have h1 : Continuous fun p : Plane => AD p 1 := by
    have := (LinearMap.continuous_of_finiteDimensional AD.toLinearMap)
    exact (by fun_prop : Continuous fun q : Plane => q 1).comp this
  exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)

theorem norm_sq_heightComplexForm (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) :
    ‖heightComplexForm AD p‖ ^ 2 = ‖AD p‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
  simp [heightComplexForm, Fin.sum_univ_two, sq]

theorem realInvertible_heightComplexFormLin (AD : Plane ≃ₗ[ℝ] Plane) :
    RealInvertibleComplexForm (heightComplexFormLin AD) := by
  constructor
  · intro x y hxy
    have h : heightComplexForm AD (WithLp.toLp 2 x) = heightComplexForm AD (WithLp.toLp 2 y) := hxy
    have h0 : AD (WithLp.toLp 2 x) 0 = AD (WithLp.toLp 2 y) 0 := by
      simpa [heightComplexForm] using congrArg Complex.re h
    have h1 : AD (WithLp.toLp 2 x) 1 = AD (WithLp.toLp 2 y) 1 := by
      simpa [heightComplexForm] using congrArg Complex.im h
    have : AD (WithLp.toLp 2 x) = AD (WithLp.toLp 2 y) := by
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
    simpa using AD.injective this
  · intro z
    refine ⟨(AD.symm (WithLp.toLp 2 ![z.re, z.im])).ofLp, ?_⟩
    apply Complex.ext <;> simp [heightComplexFormLin, heightComplexForm]

/-- The homogeneous matrix entry `C_ij + u_i u_j conj L/L + conj(u_i u_j) L/conj L`. -/
def homogeneousEntry (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℂ) (AD : Plane ≃ₗ[ℝ] Plane)
    (p : Plane) (i j : Fin 2) : ℝ :=
  C i j + (u i * u j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
    conj (u i) * conj (u j) * (heightComplexForm AD p / conj (heightComplexForm AD p))).re

theorem homogeneousEntry_smul (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℂ)
    (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) (t : ℝ) (ht : 0 < t) (i j : Fin 2) :
    homogeneousEntry C u AD (t • p) i j = homogeneousEntry C u AD p i j := by
  unfold homogeneousEntry
  rw [heightComplexForm_smul]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Complex.conj_ofReal, map_mul]
  congr 3 <;> field_simp

theorem homogeneousEntry_bound (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℂ)
    (AD : Plane ≃ₗ[ℝ] Plane) {p : Plane} (hp : p ≠ 0) (i j : Fin 2) :
    |homogeneousEntry C u AD p i j| ≤ |C i j| + 2 * (‖u i‖ * ‖u j‖) := by
  have hL := heightComplexForm_ne_zero AD hp
  have hL' : conj (heightComplexForm AD p) ≠ 0 := by simpa using hL
  unfold homogeneousEntry
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _ |>.trans_eq' rfl)
  have hq : ‖conj (heightComplexForm AD p) / heightComplexForm AD p‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hL)]
  have hq' : ‖heightComplexForm AD p / conj (heightComplexForm AD p)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hL)]
  calc |(u i * u j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (u i) * conj (u j) * (heightComplexForm AD p / conj (heightComplexForm AD p))).re|
      ≤ ‖u i * u j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (u i) * conj (u j) * (heightComplexForm AD p / conj (heightComplexForm AD p))‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖u i * u j * (conj (heightComplexForm AD p) / heightComplexForm AD p)‖ +
        ‖conj (u i) * conj (u j) * (heightComplexForm AD p / conj (heightComplexForm AD p))‖ :=
        norm_add_le _ _
    _ = 2 * (‖u i‖ * ‖u j‖) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hq, hq']
        ring

theorem continuousOn_homogeneousEntry (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℂ)
    (AD : Plane ≃ₗ[ℝ] Plane) (i j : Fin 2) :
    ContinuousOn (fun p => homogeneousEntry C u AD p i j) {p | p ≠ 0} := by
  unfold homogeneousEntry
  have hc := continuous_heightComplexForm AD
  refine continuousOn_const.add (Complex.continuous_re.comp_continuousOn ?_)
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.div (Complex.continuous_conj.comp hc).continuousOn
      hc.continuousOn fun p hp => heightComplexForm_ne_zero AD hp)
  · refine continuousOn_const.mul (ContinuousOn.div hc.continuousOn
      (Complex.continuous_conj.comp hc).continuousOn fun p hp => by
        simpa using heightComplexForm_ne_zero AD hp)

theorem curlCovarianceS₀_apply (AD : Plane ≃ₗ[ℝ] Plane) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (u : Fin 2 → ℂ) (p : Plane) (hp : p ≠ 0) (i j : Fin 2) :
    curlCovarianceS₀ (heightComplexFormLin AD) C u ⟨p, hp⟩ i j = homogeneousEntry C u AD p i j := by
  simp only [curlCovarianceS₀, homogeneousEntry, Matrix.add_apply, Matrix.of_apply,
    heightComplexFormLin_apply, Complex.star_def]

/-- Curl determines the homogeneous covariance, on the height momentum plane. -/
theorem homogeneous_eq_of_psd_curl (AD : Plane ≃ₗ[ℝ] Plane) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hC : Matrix.transpose C = C) (u : Fin 2 → ℂ) (hu : u ≠ 0)
    (hpsd : ∀ p : Plane, p ≠ 0 → ∀ x : Fin 2 → ℝ,
      0 ≤ ∑ i, ∑ j, x i * x j * homogeneousEntry C u AD p i j)
    (hcurl : ∀ p : Plane, p ≠ 0 → ∀ j, p 1 * homogeneousEntry C u AD p 0 j =
      p 0 * homogeneousEntry C u AD p 1 j) :
    ∃ a : ℝ, 0 < a ∧ ∀ p : Plane, p ≠ 0 → ∀ i j,
      homogeneousEntry C u AD p i j = a * p i * p j / ‖AD p‖ ^ 2 := by
  have hCij : ∀ i j, C i j = C j i := fun i j => by
    have := congrFun (congrFun hC i) j
    simpa [Matrix.transpose_apply] using this.symm
  have hsym : ∀ p i j, homogeneousEntry C u AD p i j = homogeneousEntry C u AD p j i := by
    intro p i j
    simp only [homogeneousEntry, hCij i j, mul_comm (u i) (u j), mul_comm (conj (u i)) (conj (u j))]
  obtain ⟨a, ha, hEq⟩ := curlCovarianceAlgebra (heightComplexFormLin AD)
    (realInvertible_heightComplexFormLin AD) C hC u hu
    (fun p hp => by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, curlCovarianceS₀_apply]
        exact (hsym p j i)
      · have := hpsd p hp x
        simp only [dotProduct, Matrix.mulVec, star_trivial, curlCovarianceS₀_apply, Fin.sum_univ_two] at this ⊢
        nlinarith [this])
    (fun p hp j => by
      simp only [curlCovarianceS₀_apply]
      exact hcurl p hp j)
  refine ⟨a, ha, fun p hp i j => ?_⟩
  have := congrFun (congrFun (hEq p hp) i) j
  rw [curlCovarianceS₀_apply] at this
  rw [this]
  simp only [curlCovarianceTarget, Matrix.of_apply, curlCovarianceQ, heightComplexFormLin_apply,
    norm_sq_heightComplexForm]

end

end TiltedIsing.Impl.Height
