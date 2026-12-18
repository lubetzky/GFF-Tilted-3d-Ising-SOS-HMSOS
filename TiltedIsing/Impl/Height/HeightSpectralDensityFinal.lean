-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightSpectralDensityTheorem
public import TiltedIsing.Impl.Height.HeightSpectralIdentity
import Mathlib.Tactic

/-!
# The height spectral density: scalar level

The scalar density `s = Re tr Σ / |d|²` of `thm:height-spectral-density` (the proof of Theorem 5.54 [`thm:height-spectral-density`]), its nonnegativity, the asymptotics `s = a_*/Q + O(|p|^{-2+ε})`, integrability away
from zero, and the final conditional theorem
`centeredHeightScalarSpectralDensity_of_edgeExpansion`: from the covariance identity of the height
increments and the named expansion `EdgeSpectralExpansion` (the conclusion of
`lem:low-momentum-density-comparison`) the five fields of `CenteredHeightScalarSpectralDensity`
follow. The expansion is the only input that is not proved here.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate ComplexOrder

namespace TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
noncomputable section

local notation "Plane" => HeightTestPlane

local instance haarMeasureSpaceFinal : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance haarProbabilityFinal : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

instance isFiniteMeasure_restrict_heightSpectralSquare :
    IsFiniteMeasure (volume.restrict heightSpectralSquare) := by
  constructor
  have h := congrArg (fun m => m (Set.univ : Set (UnitAddTorus (Fin 2))))
    (map_momentumTorusPoint_restrict_square)
  simp only [Measure.map_apply measurable_momentumTorusPoint MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
  rw [h]
  exact ENNReal.ofReal_lt_top

theorem ae_ne_zero_square : ∀ᵐ p ∂(volume.restrict heightSpectralSquare), p ≠ 0 := by
  refine ae_restrict_of_ae ?_
  have h2 : ∀ᵐ p ∂(volume : Measure Plane), p ∉ ({0} : Set Plane) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
  exact h2.mono fun p hp => by simpa using hp

theorem CenteredHeightScalarSpectralIdentity.congr_ae {μ : ProbabilityMeasure (ℤ × ℤ → ℤ)}
    {d₁ d₂ : Plane → ℝ} (h : CenteredHeightScalarSpectralIdentity μ d₁)
    (hd : d₁ =ᵐ[volume.restrict heightSpectralSquare] d₂) :
    CenteredHeightScalarSpectralIdentity μ d₂ := by
  intro A w hw
  obtain ⟨h1, h2, h3⟩ := h A w hw
  have hcongr : (fun p => ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * d₁ p) =ᵐ[volume.restrict heightSpectralSquare]
      (fun p => ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * d₂ p) := by
    filter_upwards [hd] with p hp; rw [hp]
  refine ⟨h1, h2.congr_fun_ae hcongr, ?_⟩
  rw [← integral_congr_ae hcongr]
  exact h3

/-- The scalar spectral density `s = Re tr Σ / |d|²`. -/
def spectralScalar (F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ) (p : Plane) : ℝ :=
  ((incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re) /
    (‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2)

theorem heightDiffSq_pos {p : Plane} (hp : p ∈ heightSpectralSquare) (hne : p ≠ 0) :
    0 < ‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2 := by
  have := heightDiffSq_lower p hp
  have h0 : 0 < ‖p‖ := norm_pos_iff.2 hne
  have : 0 < 4 / Real.pi ^ 2 * ‖p‖ ^ 2 := by positivity
  linarith [heightDiffSq_lower p hp]

theorem measurable_incrementSpectralMatrix {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hFm : ∀ r s, Measurable (F r s)) (i j : Fin 2) :
    Measurable fun p => incrementSpectralMatrix F p i j :=
  (measurable_heightTestPhase _).mul ((hFm _ _).comp measurable_momentumTorusPoint)

theorem measurable_spectralScalar {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hFm : ∀ r s, Measurable (F r s)) : Measurable (spectralScalar F) := by
  unfold spectralScalar
  refine Measurable.div (Complex.measurable_re.comp ((measurable_incrementSpectralMatrix hFm 0 0).add
    (measurable_incrementSpectralMatrix hFm 1 1))) ?_
  exact ((measurable_heightDiff 0).norm.pow_const 2).add ((measurable_heightDiff 1).norm.pow_const 2)

/-- Almost everywhere on the square the increment matrix is rank one along `d`, with the
nonnegative scalar `max s 0`. -/
theorem sig_rank_one {ν : StationaryErgodicLozengeLaw}
    (B : CoefficientRgBulkSourceResponseData ν)
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (hcurl : ∀ᵐ p ∂(volume.restrict heightSpectralSquare), ∀ j : Fin 2,
      heightDiff p 1 * incrementSpectralMatrix F p 0 j =
        heightDiff p 0 * incrementSpectralMatrix F p 1 j) :
    ∀ᵐ p ∂(volume.restrict heightSpectralSquare), 0 ≤ spectralScalar F p ∧ ∀ i j : Fin 2,
      incrementSpectralMatrix F p i j =
        heightDiff p i * conj (heightDiff p j) * ((max (spectralScalar F p) 0 : ℝ) : ℂ) := by
  filter_upwards [sig_psd B hF, hcurl, ae_ne_zero_square,
    ae_restrict_mem measurableSet_heightSpectralSquare] with p hpsd hc hne hmem
  have hD := heightDiffSq_pos hmem hne
  obtain ⟨-, -, h00, h11, -⟩ := hermitian_of_psd (hpsd)
  have hnn : 0 ≤ spectralScalar F p := by
    unfold spectralScalar
    refine div_nonneg ?_ hD.le
    simpa using add_nonneg h00 h11
  refine ⟨hnn, fun i j => ?_⟩
  have := rank_one_of_psd_curl (M := fun i j => incrementSpectralMatrix F p i j)
    (d := fun i => heightDiff p i) (by simpa using hD.ne') hpsd (fun j => hc j) i j
  rw [max_eq_left hnn]
  simpa [spectralScalar] using this

theorem incrementSpectralMatrix_diag (F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ) (p : Plane)
    (i : Fin 2) :
    incrementSpectralMatrix F p i i = F i.castSucc i.castSucc (momentumTorusPoint p) := by
  simp [incrementSpectralMatrix, heightTestPhase_zero]

theorem integrableOn_sig_diag {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hFL : ∀ r s, MemLp (F r s) 2 (volume : Measure (UnitAddTorus (Fin 2)))) (i : Fin 2) :
    IntegrableOn (fun p => ‖incrementSpectralMatrix F p i i‖) heightSpectralSquare := by
  have := (memLp_comp_momentumTorusPoint (hFL i.castSucc i.castSucc)).integrable (by norm_num)
  simp_rw [incrementSpectralMatrix_diag]
  exact this.norm

theorem spectralWeight {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) :
    HeightSpectralWeight (fun p => max (spectralScalar F p) 0) := by
  refine ⟨(measurable_spectralScalar hF.measurable).max measurable_const, fun p _ => le_max_right _ _, ?_⟩
  have hg : IntegrableOn (fun p => ‖incrementSpectralMatrix F p 0 0‖ + ‖incrementSpectralMatrix F p 1 1‖)
      heightSpectralSquare := (integrableOn_sig_diag hF.memLp 0).add (integrableOn_sig_diag hF.memLp 1)
  refine Integrable.mono' hg ?_ ?_
  · have h1 := (measurable_spectralScalar hF.measurable).max (measurable_const (a := (0 : ℝ)))
    exact (((measurable_heightDiff 0).norm.pow_const 2).mul h1 |>.add
      (((measurable_heightDiff 1).norm.pow_const 2).mul h1)).aestronglyMeasurable
  · filter_upwards [ae_ne_zero_square, ae_restrict_mem measurableSet_heightSpectralSquare] with p hne hmem
    have hD := heightDiffSq_pos hmem hne
    set D := ‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2 with hDdef
    have hsum : ‖heightDiff p 0‖ ^ 2 * max (spectralScalar F p) 0 +
        ‖heightDiff p 1‖ ^ 2 * max (spectralScalar F p) 0 = D * max (spectralScalar F p) 0 := by
      rw [hDdef]; ring
    rw [hsum]
    have h0 : 0 ≤ D * max (spectralScalar F p) 0 := mul_nonneg hD.le (le_max_right _ _)
    rw [Real.norm_of_nonneg h0]
    have hmax : D * max (spectralScalar F p) 0 =
        max ((incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re) 0 := by
      unfold spectralScalar
      rw [← hDdef]
      rcases le_total ((incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re) 0 with h | h
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hD.le), max_eq_right h]; simp
      · rw [max_eq_left (div_nonneg h hD.le), max_eq_left h]; field_simp
    rw [hmax]
    refine max_le ?_ (by positivity)
    calc (incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re
        ≤ ‖incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1‖ := Complex.re_le_norm _
      _ ≤ ‖incrementSpectralMatrix F p 0 0‖ + ‖incrementSpectralMatrix F p 1 1‖ := norm_add_le _ _

theorem spectralScalar_asymptotic {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (AD : Plane ≃ₗ[ℝ] Plane) {a K' ε' r' : ℝ} (ha : 0 < a) (hK' : 0 ≤ K') (hε' : 0 < ε')
    (hε1 : ε' ≤ 1) (hr' : 0 < r') (hr1 : r' ≤ 1) {m : Plane → Fin 2 → Fin 2 → ℝ}
    (hm : ∀ p : Plane, p ≠ 0 → ∀ i j, m p i j = a * p i * p j / ‖AD p‖ ^ 2)
    (hclose : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r')), ∀ i j : Fin 2,
      ‖incrementSpectralMatrix F p i j - (m p i j : ℂ)‖ ≤ K' * ‖p‖ ^ ε') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r')), 0 < ‖p‖ →
      |max (spectralScalar F p) 0 - a / ‖AD p‖ ^ 2| ≤ C * ‖p‖ ^ (-2 + ε') := by
  obtain ⟨N, hN, hNle⟩ := exists_norm_le_mul_norm AD
  have hpi := Real.pi_pos
  set c₁ : ℝ := 4 / Real.pi ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨(2 * K' + a * N ^ 2) / c₁, by positivity, ?_⟩
  filter_upwards [hclose, ae_restrict_mem (measurableSet_ball (x := (0 : Plane)) (ε := r'))]
    with p hcl hmem hρ0
  have hsq : p ∈ heightSpectralSquare := ball_subset_square hr1 hmem
  have hne : p ≠ 0 := norm_pos_iff.1 hρ0
  have hρ1 : ‖p‖ < 1 := (mem_ball_zero_iff.1 hmem).trans_le hr1
  set ρ := ‖p‖ with hρ
  set Q := ‖AD p‖ ^ 2 with hQ
  have hQ0 : 0 < Q := by
    have : 0 < ‖AD p‖ := norm_pos_iff.2 (by simpa using hne)
    positivity
  have hρsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq_abs]
  set tr := (incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re with htr
  have hmsum : m p 0 0 + m p 1 1 = a * ρ ^ 2 / Q := by
    rw [hm p hne, hm p hne, hρ, hρsq]; ring
  have hE : |tr - a * ρ ^ 2 / Q| ≤ 2 * K' * ρ ^ ε' := by
    rw [← hmsum, htr]
    have h1 : (incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re - (m p 0 0 + m p 1 1) =
        ((incrementSpectralMatrix F p 0 0 - (m p 0 0 : ℂ)) +
          (incrementSpectralMatrix F p 1 1 - (m p 1 1 : ℂ))).re := by
      simp; ring
    rw [h1]
    calc |((incrementSpectralMatrix F p 0 0 - (m p 0 0 : ℂ)) +
          (incrementSpectralMatrix F p 1 1 - (m p 1 1 : ℂ))).re|
        ≤ ‖(incrementSpectralMatrix F p 0 0 - (m p 0 0 : ℂ)) +
          (incrementSpectralMatrix F p 1 1 - (m p 1 1 : ℂ))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖incrementSpectralMatrix F p 0 0 - (m p 0 0 : ℂ)‖ +
          ‖incrementSpectralMatrix F p 1 1 - (m p 1 1 : ℂ)‖ := norm_add_le _ _
      _ ≤ K' * ρ ^ ε' + K' * ρ ^ ε' := add_le_add (hcl 0 0) (hcl 1 1)
      _ = 2 * K' * ρ ^ ε' := by ring
  have hD := heightDiffSq_lower p hsq
  have hD' := heightDiffSq_upper p hρ1.le
  have hQlow : ρ ^ 2 / N ^ 2 ≤ Q := by
    rw [div_le_iff₀ (by positivity)]
    have := hNle p
    have h2 : ρ ^ 2 ≤ (N * ‖AD p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    calc ρ ^ 2 ≤ (N * ‖AD p‖) ^ 2 := h2
      _ = Q * N ^ 2 := by rw [hQ]; ring
  have hsb := scalar_bound (a := a) (N := N) (c₁ := c₁) (ρ := ρ)
    (D := ‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2) (Q := Q) (tr := tr) (E := 2 * K' * ρ ^ ε')
    ha hN hc₁0 hρ0 hD hD' hQlow hE
  have hs0 : spectralScalar F p = tr / (‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2) := rfl
  have hmaxle : |max (spectralScalar F p) 0 - a / Q| ≤ |spectralScalar F p - a / Q| := by
    have haQ : 0 ≤ a / Q := by positivity
    have := abs_max_sub_max_le_abs (spectralScalar F p) (a / Q) 0
    rwa [max_eq_left haQ] at this
  refine hmaxle.trans ?_
  rw [hs0]
  refine hsb.trans ?_
  have hρε : ρ ^ (2 : ℕ) ≤ ρ ^ ε' := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le (show ε' ≤ (2 : ℝ) by linarith)
    simpa [Real.rpow_two] using this
  have hexp : ρ ^ (-2 + ε') = ρ ^ ε' / ρ ^ 2 := by
    rw [add_comm, Real.rpow_add hρ0, Real.rpow_neg hρ0.le, Real.rpow_two]; ring
  rw [hexp]
  have hnum : 2 * K' * ρ ^ ε' + a * N ^ 2 * ρ ^ 2 ≤ (2 * K' + a * N ^ 2) * ρ ^ ε' := by
    nlinarith [mul_le_mul_of_nonneg_left hρε (by positivity : 0 ≤ a * N ^ 2)]
  calc (2 * K' * ρ ^ ε' + a * N ^ 2 * ρ ^ 2) / (c₁ * ρ ^ 2)
      ≤ ((2 * K' + a * N ^ 2) * ρ ^ ε') / (c₁ * ρ ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (2 * K' + a * N ^ 2) / c₁ * (ρ ^ ε' / ρ ^ 2) := by field_simp

/-- The height spectral density theorem, conditional on the low-momentum expansion of the edge
spectral density (`EdgeSpectralExpansion`, the conclusion of `lem:low-momentum-density-comparison`). -/
theorem centeredHeightScalarSpectralDensity_of_edgeExpansion
    {ν : StationaryErgodicLozengeLaw} (B : CoefficientRgBulkSourceResponseData ν)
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
    ∃ (density : Plane → ℝ) (a : ℝ), CenteredHeightScalarSpectralDensity μ density a AD := by
  classical
  obtain ⟨a, K', ε', r', ha, hK', hε', hε1, hr', hr1, m, hm, hclose⟩ :=
    sig_homogeneous B hF μ hpin hinc hcov AD hexp
  obtain ⟨C, hC0, hasymp⟩ := spectralScalar_asymptotic AD ha hK' hε' hε1 hr' hr1 hm hclose
  set s₁ : Plane → ℝ := fun p => max (spectralScalar F p) 0 with hs₁
  have hcurl := sig_curl μ hpin hinc hF.memLp hF.measurable hcov
  have hrank := sig_rank_one B hF hcurl
  have hw : HeightSpectralWeight s₁ := spectralWeight hF
  have hcov₁ : ∀ (x y : ℤ × ℤ) (i j : Fin 2),
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ y j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) =
      ∫ p in heightSpectralSquare, heightTestPhase p (x - y) *
        (heightDiff p i * conj (heightDiff p j) * (s₁ p : ℂ)) := by
    intro x y i j
    rw [hcov x y i j]
    refine integral_congr_ae ?_
    filter_upwards [hrank] with p hp
    rw [(hp.2 i j)]
  have hid := centeredHeightScalarSpectralIdentity_of_incrementCovariance μ hpin hinc hw hcov₁
  have hgood : ∀ᵐ p ∂(volume.restrict heightSpectralSquare), (p ∈ ball (0 : Plane) r' → 0 < ‖p‖ →
      |s₁ p - a / ‖AD p‖ ^ 2| ≤ C * ‖p‖ ^ (-2 + ε')) := by
    refine ae_restrict_of_ae ?_
    have := (ae_restrict_iff' (measurableSet_ball (x := (0 : Plane)) (ε := r'))).1 hasymp
    exact this.mono fun p hp hm h0 => hp hm h0
  let density : Plane → ℝ := fun p =>
    if (p ∈ ball (0 : Plane) r' → 0 < ‖p‖ → |s₁ p - a / ‖AD p‖ ^ 2| ≤ C * ‖p‖ ^ (-2 + ε')) then
      s₁ p else a / ‖AD p‖ ^ 2
  have hdens : density =ᵐ[volume.restrict heightSpectralSquare] s₁ := by
    filter_upwards [hgood] with p hp
    exact if_pos hp
  have hdens_nonneg : ∀ p, 0 ≤ density p := fun p => by
    simp only [density]
    split_ifs
    · exact le_max_right _ _
    · positivity
  refine ⟨density, a, ?_⟩
  refine ⟨ha, fun p _ => hdens_nonneg p, ?_, ?_, hid.congr_ae hdens.symm⟩
  · intro r hr
    have hmeas : MeasurableSet (heightSpectralSquare \ ball (0 : Plane) r) :=
      measurableSet_heightSpectralSquare.diff measurableSet_ball
    have hpi := Real.pi_pos
    set c₁ : ℝ := 4 / Real.pi ^ 2 with hc₁
    have hc₁0 : 0 < c₁ := by positivity
    have hg0 : IntegrableOn (fun p => (‖incrementSpectralMatrix F p 0 0‖ +
        ‖incrementSpectralMatrix F p 1 1‖) / (c₁ * r ^ 2)) heightSpectralSquare :=
      ((integrableOn_sig_diag hF.memLp 0).add (integrableOn_sig_diag hF.memLp 1)).div_const _
    have hg : IntegrableOn (fun p => (‖incrementSpectralMatrix F p 0 0‖ +
        ‖incrementSpectralMatrix F p 1 1‖) / (c₁ * r ^ 2)) (heightSpectralSquare \ ball (0 : Plane) r) :=
      hg0.mono_set Set.sdiff_subset
    have h1 : IntegrableOn s₁ (heightSpectralSquare \ ball (0 : Plane) r) := by
      refine Integrable.mono' hg hw.measurable.aestronglyMeasurable ?_
      refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun p hp => ?_)
      have hsq := hp.1
      have hr' : r ≤ ‖p‖ := by simpa using hp.2
      have hne : p ≠ 0 := norm_pos_iff.1 (hr.trans_le hr')
      have hDlow : c₁ * r ^ 2 ≤ ‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' 2) hc₁0.le).trans
          (heightDiffSq_lower p hsq)
      have hD := heightDiffSq_pos hsq hne
      set T := ‖incrementSpectralMatrix F p 0 0‖ + ‖incrementSpectralMatrix F p 1 1‖ with hT
      have hT0 : 0 ≤ T := by positivity
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (by positivity)
      unfold spectralScalar
      calc (incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re /
            (‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2)
          ≤ T / (‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ hD.le
            calc (incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1).re
                ≤ ‖incrementSpectralMatrix F p 0 0 + incrementSpectralMatrix F p 1 1‖ :=
                  Complex.re_le_norm _
              _ ≤ T := norm_add_le _ _
        _ ≤ T / (c₁ * r ^ 2) := div_le_div_of_nonneg_left hT0 (by positivity) hDlow
    exact h1.congr_fun_ae (ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hdens.symm)
  · refine ⟨ε', r', C, hε', hr', hC0, fun p hp h0 hlt => ?_⟩
    simp only [density]
    split_ifs with hg
    · exact hg (mem_ball_zero_iff.2 hlt) h0
    · simp only [sub_self, abs_zero]
      positivity

end

end TiltedIsing.Impl.Height
