-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightEdgeSpectralDensity
public import TiltedIsing.Impl.Height.HeightSpectralCurl
public import TiltedIsing.Impl.Height.HeightSpectralHomogeneous
import Mathlib.Tactic

/-!
# The height spectral density: matrix level

Assembly of `thm:height-spectral-density` (Theorem 5.54 [`thm:height-spectral-density`]) at the level of
the `2 × 2` spectral matrix of the height increments. The one analytic input of the theorem is the
conclusion of `lem:low-momentum-density-comparison` (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]), recorded as the named
proposition `EdgeSpectralExpansion`; it is not proved here.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate ComplexOrder

namespace TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
noncomputable section

local notation "Plane" => HeightTestPlane

/-- A positive semidefinite `2 × 2` complex matrix is Hermitian. -/
theorem hermitian_of_psd {M : Fin 2 → Fin 2 → ℂ}
    (hpsd : ∀ u : Fin 2 → ℂ, 0 ≤ ∑ i, ∑ j, conj (u i) * M i j * u j) :
    (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ 0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re ∧ M 1 0 = conj (M 0 1) := by
  have h0 := Complex.nonneg_iff.1 (hpsd ![1, 0])
  have h1 := Complex.nonneg_iff.1 (hpsd ![0, 1])
  have h2 := Complex.nonneg_iff.1 (hpsd ![1, 1])
  have h3 := Complex.nonneg_iff.1 (hpsd ![1, Complex.I])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero,
    one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, Complex.conj_I] at h0 h1 h2 h3
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im] at h2 h3
  refine ⟨h0.2.symm, h1.2.symm, h0.1, h1.1, ?_⟩
  apply Complex.ext
  · simp only [Complex.conj_re]
    nlinarith [h3.2, h2.2, h0.2, h1.2]
  · simp only [Complex.conj_im]
    nlinarith [h3.2, h2.2, h0.2, h1.2]

/-- A positive semidefinite matrix with the curl relations is rank one along `d`. -/
theorem rank_one_of_psd_curl {M : Fin 2 → Fin 2 → ℂ} {d : Fin 2 → ℂ}
    (hd : ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 ≠ 0)
    (hpsd : ∀ u : Fin 2 → ℂ, 0 ≤ ∑ i, ∑ j, conj (u i) * M i j * u j)
    (hcurl : ∀ j, d 1 * M 0 j = d 0 * M 1 j) (i j : Fin 2) :
    M i j = d i * conj (d j) * (((M 0 0 + M 1 1).re / (‖d 0‖ ^ 2 + ‖d 1‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨ha, he, -, -, hc⟩ := hermitian_of_psd hpsd
  have haa : conj (M 0 0) = M 0 0 := Complex.conj_eq_iff_im.2 ha
  have hee : conj (M 1 1) = M 1 1 := Complex.conj_eq_iff_im.2 he
  have h1 := hcurl 0
  have h2 := hcurl 1
  have h1c := congrArg conj h1
  have h2c := congrArg conj h2
  simp only [map_mul, haa, hee] at h1c h2c
  rw [hc] at h1
  rw [hc, Complex.conj_conj] at h1c
  have hsum : (((M 0 0 + M 1 1).re : ℝ) : ℂ) = M 0 0 + M 1 1 := by
    apply Complex.ext
    · simp
    · simp [ha, he]
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.sq_norm, Complex.mul_conj]
  have hD : ((‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 : ℝ) : ℂ) = d 0 * conj (d 0) + d 1 * conj (d 1) := by
    rw [Complex.ofReal_add, hnorm, hnorm]
  have hDne : ((‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have key : M 0 0 * (d 1 * conj (d 1)) = M 1 1 * (d 0 * conj (d 0)) := by
    have h2c' : conj (d 1) * conj (M 0 1) = conj (d 0) * M 1 1 := by simpa using h2c
    linear_combination (conj (d 1)) * h1 + (d 0) * h2c'
  have hb1 : M 0 1 * (d 0 * conj (d 0)) = d 0 * conj (d 1) * M 0 0 := by
    linear_combination (-(d 0)) * h1c
  have hb2 : M 0 1 * (d 1 * conj (d 1)) = d 0 * conj (d 1) * M 1 1 := by
    linear_combination (conj (d 1)) * h2
  have hres : M i j * ((‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 : ℝ) : ℂ) = d i * conj (d j) * (M 0 0 + M 1 1) := by
    rw [hD]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      linear_combination key
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      linear_combination hb1 + hb2
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      rw [hc]
      have := congrArg conj (show M 0 1 * (d 0 * conj (d 0) + d 1 * conj (d 1)) =
        d 0 * conj (d 1) * (M 0 0 + M 1 1) by linear_combination hb1 + hb2)
      simp only [map_mul, map_add, haa, hee, Complex.conj_conj] at this
      linear_combination this
    · simp only [Fin.mk_one, Fin.isValue]
      linear_combination (-1 : ℂ) * key
  rw [Complex.ofReal_div, hsum, ← mul_div_assoc, eq_div_iff hDne]
  exact hres

theorem heightDiff_eq_exp (p : Plane) (i : Fin 2) :
    heightDiff p i = Complex.exp (Complex.I * (p i : ℂ)) - 1 := by
  unfold heightDiff heightTestPhase heightTestAngle heightStep
  fin_cases i <;> simp

theorem norm_sq_heightDiff (p : Plane) (i : Fin 2) :
    ‖heightDiff p i‖ ^ 2 = 2 - 2 * Real.cos (p i) := by
  rw [heightDiff_eq_exp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.exp_re,
    Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add,
    Real.exp_zero, add_zero]
  nlinarith [Real.sin_sq_add_cos_sq (p i)]

theorem heightDiffSq_lower (p : Plane) (hp : p ∈ heightSpectralSquare) :
    4 / Real.pi ^ 2 * ‖p‖ ^ 2 ≤ ‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2 := by
  have hpi := Real.pi_pos
  have h : ∀ i, 4 / Real.pi ^ 2 * (p i) ^ 2 ≤ ‖heightDiff p i‖ ^ 2 := fun i => by
    rw [norm_sq_heightDiff]
    have := Real.cos_le_one_sub_mul_cos_sq (hp i)
    have h2 : 2 / Real.pi ^ 2 * (p i) ^ 2 * 2 = 4 / Real.pi ^ 2 * (p i) ^ 2 := by ring
    linarith
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [h 0, h 1]

theorem heightDiffSq_upper (p : Plane) (hp : ‖p‖ ≤ 1) :
    |‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2 - ‖p‖ ^ 2| ≤ ‖p‖ ^ 4 := by
  have hpi : ∀ i, |p i| ≤ 1 := fun i => (by
    have := PiLp.norm_apply_le p i
    simpa using this.trans hp)
  have h : ∀ i, |‖heightDiff p i‖ ^ 2 - (p i) ^ 2| ≤ (p i) ^ 4 := fun i => by
    rw [norm_sq_heightDiff]
    have hb := Real.cos_bound (hpi i)
    have h4 : |p i| ^ 4 = (p i) ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    rw [h4] at hb
    have := abs_le.1 hb
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [pow_nonneg (sq_nonneg (p i)) 2]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have e : ‖p‖ ^ 4 = ((p 0) ^ 2 + (p 1) ^ 2) ^ 2 := by
    rw [show ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq_abs]
  rw [e]
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))]

/-- The linear dispersion is bounded below. -/
theorem exists_norm_le_mul_norm (AD : Plane ≃ₗ[ℝ] Plane) : ∃ N : ℝ, 0 < N ∧ ∀ p, ‖p‖ ≤ N * ‖AD p‖ := by
  let T : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap AD.symm.toLinearMap
  refine ⟨‖T‖ + 1, by positivity, fun p => ?_⟩
  have h1 : p = T (AD p) := by simp [T]
  calc ‖p‖ = ‖T (AD p)‖ := by rw [← h1]
    _ ≤ ‖T‖ * ‖AD p‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * ‖AD p‖ := by nlinarith [norm_nonneg (AD p), norm_nonneg T]

theorem norm_exp_I_sub_one_le {θ : ℝ} (h : |θ| ≤ 1) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * |θ| := by
  have hn : ‖Complex.I * (θ : ℂ)‖ = |θ| := by simp
  have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (θ : ℂ)) (by rw [hn]; exact h)
  rw [hn] at this
  calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
      = ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ)‖ := by
        congr 1; ring
    _ ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ |θ| ^ 2 + |θ| := by rw [hn]; exact add_le_add this le_rfl
    _ ≤ 2 * |θ| := by nlinarith [abs_nonneg θ]

theorem anchor_diff_small (i j : Fin 2) :
    |((heightAnchor i - heightAnchor j).1 : ℝ)| ≤ 1 ∧ (heightAnchor i - heightAnchor j).2 = 0 := by
  fin_cases i <;> fin_cases j <;> simp [heightAnchor]

theorem norm_phase_anchor_sub_one_le (p : Plane) (hp : ‖p‖ ≤ 1) (i j : Fin 2) :
    ‖heightTestPhase p (heightAnchor i - heightAnchor j) - 1‖ ≤ 2 * ‖p‖ := by
  obtain ⟨h1, h2⟩ := anchor_diff_small i j
  have hθ : heightTestAngle p (heightAnchor i - heightAnchor j) =
      p 0 * ((heightAnchor i - heightAnchor j).1 : ℝ) := by
    simp [heightTestAngle, h2]
  have hp0 : |p 0| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p 0
  have hθb : |heightTestAngle p (heightAnchor i - heightAnchor j)| ≤ ‖p‖ := by
    rw [hθ, abs_mul]
    calc |p 0| * |((heightAnchor i - heightAnchor j).1 : ℝ)| ≤ ‖p‖ * 1 :=
          mul_le_mul hp0 h1 (abs_nonneg _) (norm_nonneg _)
      _ = ‖p‖ := mul_one _
  unfold heightTestPhase
  calc _ ≤ 2 * |heightTestAngle p (heightAnchor i - heightAnchor j)| :=
        norm_exp_I_sub_one_le (hθb.trans hp)
    _ ≤ 2 * ‖p‖ := by linarith

theorem ofReal_homogeneousEntry (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℂ)
    (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) (i j : Fin 2) :
    (homogeneousEntry C u AD p i j : ℂ) = (C i j : ℂ) +
      u i * u j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
      conj (u i) * conj (u j) * (heightComplexForm AD p / conj (heightComplexForm AD p)) := by
  unfold homogeneousEntry
  set z := u i * u j * (conj (heightComplexForm AD p) / heightComplexForm AD p) with hz
  have hw : conj (u i) * conj (u j) * (heightComplexForm AD p / conj (heightComplexForm AD p)) =
      conj z := by
    simp only [hz, map_mul, map_div₀, Complex.conj_conj]
  rw [hw, Complex.ofReal_add]
  have : (((z + conj z).re : ℝ) : ℂ) = z + conj z := by
    apply Complex.ext <;> simp
  rw [this]; ring

theorem ae_ne_zero_ball (r : ℝ) :
    ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), p ≠ 0 := by
  refine ae_restrict_of_ae ?_
  have h2 : ∀ᵐ p ∂(volume : Measure Plane), p ∉ ({0} : Set Plane) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  exact h2.mono fun p hp => by simpa using hp

/-- The expansion of the edge density transfers to the increment block with anchor phases. -/
theorem sig_close {S : Plane → Fin 3 → Fin 3 → ℂ} (AD : Plane ≃ₗ[ℝ] Plane)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ) {ε r K : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hK : 0 ≤ K)
    (hS : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      ‖S p i j - ((C i j : ℂ) + v i * v j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (v i) * conj (v j) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
          K * ‖p‖ ^ ε) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) (min r 1))), ∀ i j : Fin 2,
      ‖heightTestPhase p (heightAnchor i - heightAnchor j) * S p i.castSucc j.castSucc -
        (homogeneousEntry (Matrix.of fun a b : Fin 2 => C a.castSucc b.castSucc)
          (fun a : Fin 2 => v a.castSucc) AD p i j : ℂ)‖ ≤ K' * ‖p‖ ^ (min ε 1) := by
  set C₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b : Fin 2 => C a.castSucc b.castSucc with hC₂
  set u : Fin 2 → ℂ := fun a : Fin 2 => v a.castSucc with hu
  set Mu : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, (|C₂ i j| + 2 * (‖u i‖ * ‖u j‖)) with hMu
  have hMu0 : 0 ≤ Mu := by positivity
  have hMu_ge : ∀ i j, |C₂ i j| + 2 * (‖u i‖ * ‖u j‖) ≤ Mu := fun i j =>
    (Finset.single_le_sum (f := fun j => |C₂ i j| + 2 * (‖u i‖ * ‖u j‖)) (fun j _ => by positivity)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j : Fin 2, (|C₂ i j| + 2 * (‖u i‖ * ‖u j‖)))
        (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i))
  refine ⟨2 * Mu + K, by positivity, ?_⟩
  have hS' : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) (min r 1))), ∀ i j : Fin 3,
      ‖S p i j - ((C i j : ℂ) + v i * v j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (v i) * conj (v j) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
          K * ‖p‖ ^ ε :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left _ _)) hS
  filter_upwards [hS', ae_ne_zero_ball (min r 1),
    ae_restrict_mem (measurableSet_ball (x := (0 : Plane)) (ε := min r 1))] with p hp hne hmem
  intro i j
  have hρ0 : 0 < ‖p‖ := norm_pos_iff.2 hne
  have hρ1 : ‖p‖ < 1 := by
    have := mem_ball_zero_iff.1 hmem
    exact this.trans_le (min_le_right _ _)
  set ρ := ‖p‖ with hρ
  have hE := hp i.castSucc j.castSucc
  have hmain := ofReal_homogeneousEntry C₂ u AD p i j
  have hCe : (C₂ i j : ℂ) = (C i.castSucc j.castSucc : ℂ) := by simp [hC₂]
  rw [hCe] at hmain
  set mC : ℂ := (homogeneousEntry C₂ u AD p i j : ℂ) with hmC
  set E : ℂ := S p i.castSucc j.castSucc - mC with hEdef
  have hEn : ‖E‖ ≤ K * ρ ^ ε := by
    rw [hEdef, hmain]; simpa [hu] using hE
  have hϕ := norm_phase_anchor_sub_one_le p hρ1.le i j
  have hϕn := norm_heightTestPhase p (heightAnchor i - heightAnchor j)
  set ϕ := heightTestPhase p (heightAnchor i - heightAnchor j) with hϕdef
  have hmn : ‖mC‖ ≤ Mu := by
    rw [hmC, Complex.norm_real, Real.norm_eq_abs]
    exact (homogeneousEntry_bound C₂ u AD hne i j).trans (hMu_ge i j)
  have hid : ϕ * S p i.castSucc j.castSucc - mC = (ϕ - 1) * mC + ϕ * E := by
    simp only [hEdef]; ring
  rw [hid]
  have hε' : min ε 1 ≤ ε := min_le_left _ _
  have hε1 : min ε 1 ≤ 1 := min_le_right _ _
  have hε'pos : 0 < min ε 1 := lt_min hε one_pos
  have r1 : ρ ≤ ρ ^ (min ε 1) := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hε1
    simpa using this
  have r2 : ρ ^ ε ≤ ρ ^ (min ε 1) := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hε'
  calc ‖(ϕ - 1) * mC + ϕ * E‖ ≤ ‖(ϕ - 1) * mC‖ + ‖ϕ * E‖ := norm_add_le _ _
    _ ≤ 2 * ρ * Mu + K * ρ ^ ε := by
        rw [norm_mul, norm_mul, hϕn, one_mul]
        exact add_le_add (mul_le_mul hϕ hmn (norm_nonneg _) (by positivity)) hEn
    _ ≤ (2 * Mu + K) * ρ ^ (min ε 1) := by
        nlinarith [mul_le_mul_of_nonneg_left r1 hMu0, mul_le_mul_of_nonneg_left r2 hK]

local instance haarMeasureSpaceDensity : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance haarProbabilityDensity : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The two-by-two increment spectral matrix with anchor phases. -/
def incrementSpectralMatrix (F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ) (p : Plane)
    (i j : Fin 2) : ℂ :=
  heightTestPhase p (heightAnchor i - heightAnchor j) *
    F i.castSucc j.castSucc (momentumTorusPoint p)

theorem sig_psd {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) :
    ∀ᵐ p ∂(volume.restrict heightSpectralSquare), ∀ u : Fin 2 → ℂ,
      0 ≤ ∑ i, ∑ j, conj (u i) * incrementSpectralMatrix F p i j * u j := by
  filter_upwards [hF.psd_all_square B] with p hp u
  let w : Fin 3 → ℂ := ![u 0 * conj (heightTestPhase p (heightAnchor 0)),
    u 1 * conj (heightTestPhase p (heightAnchor 1)), 0]
  have hw0 : w 0 = u 0 * conj (heightTestPhase p (heightAnchor 0)) := rfl
  have hw1 : w 1 = u 1 * conj (heightTestPhase p (heightAnchor 1)) := rfl
  have hw2 : w 2 = 0 := rfl
  have h := hp w
  simp only [Fin.sum_univ_three, hw0, hw1, hw2, map_zero, zero_mul, mul_zero, add_zero] at h
  simp only [Fin.sum_univ_two, incrementSpectralMatrix, heightTestPhase_sub]
  convert h using 1
  simp only [map_mul, Complex.conj_conj]
  rw [show (Fin.castSucc (0 : Fin 2)) = (0 : Fin 3) from rfl,
    show (Fin.castSucc (1 : Fin 2)) = (1 : Fin 3) from rfl]
  ring

theorem sig_curl (μ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hFL : ∀ r s, MemLp (F r s) 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hFm : ∀ r s, Measurable (F r s))
    (hcov : ∀ (x y : ℤ × ℤ) (i j : Fin 2),
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ y j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) =
      ∫ p in heightSpectralSquare, heightTestPhase p (x - y) * incrementSpectralMatrix F p i j) :
    ∀ᵐ p ∂(volume.restrict heightSpectralSquare), ∀ j : Fin 2,
      heightDiff p 1 * incrementSpectralMatrix F p 0 j =
        heightDiff p 0 * incrementSpectralMatrix F p 1 j := by
  let G : Fin 2 → Fin 2 → UnitAddTorus (Fin 2) → ℂ := fun i j t =>
    torusPhase (heightAnchor i - heightAnchor j) t * F i.castSucc j.castSucc t
  have hGL : ∀ i j, MemLp (G i j) 2 (volume : Measure (UnitAddTorus (Fin 2))) := fun i j => by
    refine MemLp.of_le_mul (c := 1) (hFL i.castSucc j.castSucc)
      ((continuous_torusPhase _).aestronglyMeasurable.mul (hFm _ _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_torusPhase_le _ t) (norm_nonneg _)
  have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hcovT : ∀ (x : ℤ × ℤ) (i j : Fin 2), ∫ t, torusPhase x t * G i j t =
      (((∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ 0 j h
        ∂(μ : Measure (ℤ × ℤ → ℤ))) : ℝ) : ℂ) := by
    intro x i j
    have h1 := hcov x 0 i j
    have h2 := integral_square_phase_comp (torusIdx x) (F := G i j)
      ((continuous_torusPhase _).aestronglyMeasurable.mul (hFm i.castSucc j.castSucc).aestronglyMeasurable)
    have hx : ((torusIdx x) 0, (torusIdx x) 1) = x := rfl
    rw [hx] at h2
    have h3 : (∫ p in heightSpectralSquare, heightTestPhase p x * G i j (momentumTorusPoint p)) =
        ∫ p in heightSpectralSquare, heightTestPhase p (x - 0) * incrementSpectralMatrix F p i j := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [G, incrementSpectralMatrix, torusPhase_momentum, sub_zero]
    rw [h3, ← h1] at h2
    have h4 := mul_left_cancel₀ hpi h2
    exact h4.symm

  have hcurlT : ∀ j, ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))),
      torusDiff 1 t * G 0 j t = torusDiff 0 t * G 1 j t :=
    fun j => curl_ae_of_torusCovariance μ hpin hinc hGL hcovT j
  have hall : ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))), ∀ j : Fin 2,
      torusDiff 1 t * G 0 j t = torusDiff 0 t * G 1 j t := by
    rw [ae_all_iff]; exact hcurlT
  filter_upwards [ae_square_of_ae_torus hall] with p hp j
  have := hp j
  simp only [G, torusDiff_momentum, torusPhase_momentum] at this
  simpa [incrementSpectralMatrix, mul_assoc] using this

theorem scalar_bound {a N c₁ ρ D Q tr E : ℝ} (ha : 0 < a) (hN : 0 < N) (hc₁ : 0 < c₁)
    (hρ : 0 < ρ) (hD : c₁ * ρ ^ 2 ≤ D) (hD' : |D - ρ ^ 2| ≤ ρ ^ 4) (hQ : ρ ^ 2 / N ^ 2 ≤ Q)
    (hE : |tr - a * ρ ^ 2 / Q| ≤ E) :
    |tr / D - a / Q| ≤ (E + a * N ^ 2 * ρ ^ 2) / (c₁ * ρ ^ 2) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hid : tr / D - a / Q = ((tr - a * ρ ^ 2 / Q) + a * (ρ ^ 2 - D) / Q) / D := by
    field_simp
    ring
  have h1 : |a * (ρ ^ 2 - D) / Q| ≤ a * N ^ 2 * ρ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos hQ0, abs_sub_comm]
    rw [div_le_iff₀ hQ0]
    have h2 : a * |D - ρ ^ 2| ≤ a * ρ ^ 4 := mul_le_mul_of_nonneg_left hD' ha.le
    have h3 : a * N ^ 2 * ρ ^ 2 * (ρ ^ 2 / N ^ 2) = a * ρ ^ 4 := by field_simp
    calc a * |D - ρ ^ 2| ≤ a * ρ ^ 4 := h2
      _ = a * N ^ 2 * ρ ^ 2 * (ρ ^ 2 / N ^ 2) := h3.symm
      _ ≤ a * N ^ 2 * ρ ^ 2 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  rw [hid, abs_div, abs_of_pos hD0]
  have h4 : |(tr - a * ρ ^ 2 / Q) + a * (ρ ^ 2 - D) / Q| ≤ E + a * N ^ 2 * ρ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add hE h1)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  calc |(tr - a * ρ ^ 2 / Q) + a * (ρ ^ 2 - D) / Q| / D ≤ (E + a * N ^ 2 * ρ ^ 2) / D :=
        div_le_div_of_nonneg_right h4 hD0.le
    _ ≤ (E + a * N ^ 2 * ρ ^ 2) / (c₁ * ρ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD

theorem homogeneousEntry_bound_all (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℂ)
    (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) (i j : Fin 2) :
    |homogeneousEntry C u AD p i j| ≤ |C i j| + 2 * (‖u i‖ * ‖u j‖) := by
  by_cases hp : p = 0
  · subst hp
    have h0 : heightComplexForm AD 0 = 0 := by
      apply Complex.ext <;> simp [heightComplexForm]
    unfold homogeneousEntry
    rw [h0]
    simp only [map_zero, div_zero, mul_zero, add_zero, Complex.zero_re]
    nlinarith [abs_nonneg (C i j), norm_nonneg (u i), norm_nonneg (u j),
      mul_nonneg (norm_nonneg (u i)) (norm_nonneg (u j))]
  · exact homogeneousEntry_bound C u AD hp i j

theorem exists_entry_bound (C : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, |C i j| + 2 * (‖u i‖ * ‖u j‖) ≤ M := by
  refine ⟨∑ i : Fin 2, ∑ j : Fin 2, (|C i j| + 2 * (‖u i‖ * ‖u j‖)), by positivity, fun i j => ?_⟩
  exact (Finset.single_le_sum (f := fun j => |C i j| + 2 * (‖u i‖ * ‖u j‖)) (fun j _ => by positivity)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j : Fin 2, (|C i j| + 2 * (‖u i‖ * ‖u j‖)))
        (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i))

theorem ball_subset_square {r : ℝ} (hr : r ≤ 1) : ball (0 : Plane) r ⊆ heightSpectralSquare := by
  intro p hp i
  have h1 := mem_ball_zero_iff.1 hp
  have h2 : |p i| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p i
  have := Real.pi_gt_three
  linarith

/-- The conclusion of `lem:low-momentum-density-comparison` for the edge spectral density
`S`: for some real symmetric `C`, a complex vector `v` with nonzero components and `ε > 0`,
`S(p) = C + v vᵀ conj L(p)/L(p) + conj v conj vᵀ L(p)/conj L(p) + O(|p|^ε)` as `p → 0`,
where `L = heightComplexForm AD`. -/
def EdgeSpectralExpansion (S : Plane → Fin 3 → Fin 3 → ℂ) (AD : Plane ≃ₗ[ℝ] Plane) : Prop :=
  ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ) (ε r K : ℝ),
    Matrix.transpose C = C ∧ (∀ i, v i ≠ 0) ∧ 0 < ε ∧ 0 < r ∧ r ≤ Real.pi ∧ 0 ≤ K ∧
    ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      ‖S p i j - ((C i j : ℂ) + v i * v j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (v i) * conj (v j) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
          K * ‖p‖ ^ ε

theorem sig_homogeneous {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (μ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1)
    (hcov : ∀ (x y : ℤ × ℤ) (i j : Fin 2),
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ y j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) =
      ∫ p in heightSpectralSquare, heightTestPhase p (x - y) * incrementSpectralMatrix F p i j)
    (AD : Plane ≃ₗ[ℝ] Plane)
    (hexp : EdgeSpectralExpansion (fun p r s => F r s (momentumTorusPoint p)) AD) :
    ∃ (a K' ε' r' : ℝ), 0 < a ∧ 0 ≤ K' ∧ 0 < ε' ∧ ε' ≤ 1 ∧ 0 < r' ∧ r' ≤ 1 ∧
      ∃ m : Plane → Fin 2 → Fin 2 → ℝ,
        (∀ p : Plane, p ≠ 0 → ∀ i j, m p i j = a * p i * p j / ‖AD p‖ ^ 2) ∧
        ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r')), ∀ i j : Fin 2,
          ‖incrementSpectralMatrix F p i j - (m p i j : ℂ)‖ ≤ K' * ‖p‖ ^ ε' := by
  obtain ⟨C, v, ε, r, K, hC, hv, hε, hr, hrπ, hK, hS⟩ := hexp
  set C₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b : Fin 2 => C a.castSucc b.castSucc with hC₂
  set u : Fin 2 → ℂ := fun a : Fin 2 => v a.castSucc with hu
  have hu0 : u ≠ 0 := fun h => hv 0 (by simpa [hu] using congrFun h 0)
  have hC₂T : Matrix.transpose C₂ = C₂ := by
    ext i j
    have := congrFun (congrFun hC i.castSucc) j.castSucc
    simpa [hC₂, Matrix.transpose_apply] using this
  obtain ⟨K', hK', hclose⟩ := sig_close AD C v hε hr hK hS
  obtain ⟨M, hM0, hM⟩ := exists_entry_bound C₂ u
  set r' : ℝ := min r 1 with hr'
  set ε' : ℝ := min ε 1 with hε'
  have hr'0 : 0 < r' := lt_min hr one_pos
  have hr'1 : r' ≤ 1 := min_le_right _ _
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hsub : ball (0 : Plane) r' ⊆ heightSpectralSquare := ball_subset_square hr'1
  have hpsd : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r')), ∀ w : Fin 2 → ℂ,
      0 ≤ ∑ i, ∑ j, conj (w i) * incrementSpectralMatrix F p i j * w j :=
    ae_restrict_of_ae_restrict_of_subset hsub (sig_psd B hF)
  have hcurlSq := sig_curl μ hpin hinc hF.memLp hF.measurable hcov
  have hcurl : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r')), ∀ j : Fin 2,
      (Complex.I * (p 1 : ℂ) + (heightDiff p 1 - Complex.I * (p 1 : ℂ))) *
          incrementSpectralMatrix F p 0 j =
        (Complex.I * (p 0 : ℂ) + (heightDiff p 0 - Complex.I * (p 0 : ℂ))) *
          incrementSpectralMatrix F p 1 j := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hcurlSq] with p hp j
    have := hp j
    simpa using this
  have hR : ∀ p : Plane, ‖p‖ ≤ 1 → ∀ i, ‖heightDiff p i - Complex.I * (p i : ℂ)‖ ≤ ‖p‖ ^ 2 := by
    intro p hp i
    have hpi : |p i| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p i
    have hn : ‖Complex.I * (p i : ℂ)‖ = |p i| := by simp
    have := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (p i : ℂ))
      (by rw [hn]; exact hpi.trans hp)
    rw [hn, ← heightDiff_eq_exp] at this
    calc ‖heightDiff p i - Complex.I * (p i : ℂ)‖ ≤ |p i| ^ 2 := this
      _ ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpi 2
  have hmain := homogeneous_psd_curl (m := fun p i j => homogeneousEntry C₂ u AD p i j)
    (Sig := fun p i j => incrementSpectralMatrix F p i j)
    (R := fun p i => heightDiff p i - Complex.I * (p i : ℂ)) (r := r') (K := K') (ε := ε') (M := M)
    (fun i j => continuousOn_homogeneousEntry C₂ u AD i j)
    (fun p t hp ht i j => homogeneousEntry_smul C₂ u AD p t ht i j)
    (fun p i j => (homogeneousEntry_bound_all C₂ u AD p i j).trans (hM i j))
    hr'0 hr'1 hε'0 hε'1 hK' hclose hpsd hR hcurl
  obtain ⟨a, ha, hEq⟩ := homogeneous_eq_of_psd_curl AD C₂ hC₂T u hu0 hmain.1 hmain.2
  exact ⟨a, K', ε', r', ha, hK', hε'0, hε'1, hr'0, hr'1,
    fun p i j => homogeneousEntry C₂ u AD p i j, fun p hp i j => hEq p hp i j, hclose⟩

end

end TiltedIsing.Impl.Height
