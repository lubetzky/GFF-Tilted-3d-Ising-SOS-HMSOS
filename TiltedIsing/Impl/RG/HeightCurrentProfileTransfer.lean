-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentSummationByParts
public import TiltedIsing.Impl.RG.JointConvergenceCards
public import TiltedIsing.Impl.RG.AllOrderReferencePoissonSummation
public import TiltedIsing.Impl.Probability.JointGaussianCumulantConvergence

import Mathlib.Tactic
open Filter MeasureTheory ProbabilityTheory Matrix
open TiltedIsing.Impl.Probability
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open scoped ProbabilityTheory Topology RealInnerProductSpace SchwartzMap FourierTransform

/-! # Annular momentum estimates for the height-current transfer

The first geometric part of the cell-Poisson step in the proof of Theorem 5.58 [`thm:dimer-height-gff`]. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The nonzero reciprocal-lattice translate of a momentum on the scale-`k` torus. -/
noncomputable def packet10ReciprocalMomentum (k : ℕ+) (p : Plane) (m : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun i => ((k : ℕ) : ℝ) *
    (p i + 2 * Real.pi * (m i : ℝ)))

/-- Every nonzero reciprocal translate of a fixed compact momentum annulus leaves the annulus
once the scale exceeds its radius. This is the no-alias clause in step (i). -/
theorem packet10_annularNoReciprocalAlias {R : ℝ} (k : ℕ+) (p : Plane)
    (m : Fin 2 → ℤ) (hp : ∀ i, |p i| ≤ Real.pi)
    (hk : R < Real.pi * ((k : ℕ) : ℝ)) (hm : m ≠ 0) :
    R < ‖packet10ReciprocalMomentum k p m‖ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, m i ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  have hpi : |p i| ≤ Real.pi := by
    exact hp i
  have hmi : 1 ≤ |(m i : ℝ)| := by
    have hmi' : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
    exact_mod_cast hmi'
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have htranslate : Real.pi ≤ |p i + 2 * Real.pi * (m i : ℝ)| := by
    rcases le_total 0 (m i : ℝ) with hpos | hneg
    · have hmi' : 1 ≤ (m i : ℝ) := by
        have : |(m i : ℝ)| = (m i : ℝ) := abs_of_nonneg hpos
        simpa [this] using hmi
      have hpLower : -Real.pi ≤ p i := (abs_le.mp hpi).1
      have hLower : Real.pi ≤ p i + 2 * Real.pi * (m i : ℝ) := by nlinarith
      rw [abs_of_nonneg (le_trans (le_of_lt hpiPos) hLower)]
      exact hLower
    · have hmi' : (m i : ℝ) ≤ -1 := by
        have : |(m i : ℝ)| = -((m i : ℝ)) := abs_of_nonpos hneg
        rw [this] at hmi
        linarith
      have hpUpper : p i ≤ Real.pi := (abs_le.mp hpi).2
      have hUpper : p i + 2 * Real.pi * (m i : ℝ) ≤ -Real.pi := by nlinarith
      rw [abs_of_nonpos (le_trans hUpper (neg_nonpos.mpr (le_of_lt hpiPos)))]
      linarith
  have hcoord : Real.pi * ((k : ℕ) : ℝ) ≤
      |((packet10ReciprocalMomentum k p m) i)| := by
    rw [packet10ReciprocalMomentum, PiLp.toLp_apply, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((k : ℕ) : ℝ))]
    calc
      Real.pi * ((k : ℕ) : ℝ) = ((k : ℕ) : ℝ) * Real.pi := by ring
      _ ≤ ((k : ℕ) : ℝ) * |p i + 2 * Real.pi * (m i : ℝ)| :=
        mul_le_mul_of_nonneg_left htranslate (by positivity)
  have hnorm := PiLp.norm_apply_le (packet10ReciprocalMomentum k p m) i
  have hnorm' : |((packet10ReciprocalMomentum k p m) i)| ≤
      ‖packet10ReciprocalMomentum k p m‖ := by
    simpa only [Real.norm_eq_abs] using hnorm
  exact lt_of_lt_of_le hk (hcoord.trans hnorm')

/-- A point in the radius-`R` annulus cannot equal a nonzero reciprocal translate at a
sufficiently large scale. -/
theorem packet10_annularSupport_disjoint_reciprocalTranslate {R : ℝ} (k : ℕ+)
    (p : Plane) (m : Fin 2 → ℤ) (hp : ∀ i, |p i| ≤ Real.pi)
    (hk : R < Real.pi * ((k : ℕ) : ℝ)) (hm : m ≠ 0)
    {q : Plane} (hq : ‖q‖ ≤ R) :
    q ≠ packet10ReciprocalMomentum k p m := by
  intro heq
  rw [heq] at hq
  exact (not_lt_of_ge hq) (packet10_annularNoReciprocalAlias k p m hp hk hm)

/-- The scaled two-dimensional Poisson identity used before averaging over the unit cell.
It is the project lattice Poisson theorem applied to the shifted, rescaled spectral Schwartz
function. The support restriction is exactly the no-alias condition. -/
@[expose] noncomputable def packet10ScaledAnnularProfile (k : ℕ+) (p : Plane)
    (f : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  let scale := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane)
    (Units.mk0 (2 * Real.pi * ((k : ℕ) : ℝ)) (by positivity))
  (f.compCLMOfContinuousLinearEquiv ℂ scale).compSubConstCLM ℂ
    (-((2 * Real.pi)⁻¹ • p))

theorem packet10_scaledAnnularPoissonAt {R : ℝ} (k : ℕ+) (p : Plane)
    (hp : ∀ i, |p i| ≤ Real.pi) (hk : R < Real.pi * ((k : ℕ) : ℝ))
    (f : 𝓢(Plane, ℂ))
    (hsupport : Function.support f ⊆ Metric.closedBall 0 R) :
    Summable (fun z : Fin 2 → ℤ =>
      𝓕 (packet10ScaledAnnularProfile k p f)
        (TiltedIsing.Impl.RG.referenceLatticePoint z)) ∧
    (∑' z : Fin 2 → ℤ,
      𝓕 (packet10ScaledAnnularProfile k p f)
        (TiltedIsing.Impl.RG.referenceLatticePoint z)) =
      f (((k : ℕ) : ℝ) • p) := by
  let c : ℝ := 2 * Real.pi * ((k : ℕ) : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  let a : Plane := (2 * Real.pi)⁻¹ • p
  let U : Plane ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane)
      (Units.mk0 c hc.ne')
  have hU (x : Plane) : U x = c • x := by
    change ((Units.mk0 c hc.ne' : ℝˣ) • x) = c • x
    rw [Units.smul_def]
    rfl
  let g : 𝓢(Plane, ℂ) :=
    (f.compCLMOfContinuousLinearEquiv ℂ U).compSubConstCLM ℂ (-a)
  have hprofile : g = packet10ScaledAnnularProfile k p f := by rfl
  have hsmall : R / c < 1 / 2 := by
    apply (div_lt_iff₀ hc).2
    dsimp [c]
    nlinarith [hk]
  have ha : ∀ i : Fin 2, |a i| ≤ (1 / 2 : ℝ) := by
    intro i
    have hpi := hp i
    dsimp [a]
    rw [abs_mul]
    have hscale : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
    rw [hscale]
    calc
      (2 * Real.pi)⁻¹ * |p i| = |p i| / (2 * Real.pi) := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ Real.pi / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hpi (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hgSupport : ∀ x : Fin 2 → ℝ, (∃ i, 1 ≤ |x i|) →
      g (WithLp.toLp 2 x) = 0 := by
    intro x ⟨i, hi⟩
    by_contra hg0
    have hneq : f (U (WithLp.toLp 2 x + a)) ≠ 0 := by
      simpa [g, packet10ScaledAnnularProfile, a, U, c,
        SchwartzMap.compSubConstCLM_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply] using hg0
    have hmem : U (WithLp.toLp 2 x + a) ∈ Function.support f :=
      Function.mem_support.mpr hneq
    have hball : ‖U (WithLp.toLp 2 x + a)‖ ≤ R := by
      simpa [Metric.mem_closedBall] using hsupport hmem
    have hy : ‖WithLp.toLp 2 (fun j => x j + a j)‖ ≤ R / c := by
      have hnorm : ‖U (WithLp.toLp 2 (fun j => x j + a j))‖ =
          c * ‖WithLp.toLp 2 (fun j => x j + a j)‖ := by
        rw [hU, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      have heq : WithLp.toLp 2 x + a = WithLp.toLp 2 (fun j => x j + a j) := by
        ext j
        simp [a]
      rw [heq, hnorm] at hball
      exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hball)
    have hxsmall : ∀ j : Fin 2, |x j| < 1 := by
      intro j
      have hcoord : |x j + a j| ≤ R / c := by
        have hcoord' := PiLp.norm_apply_le
          (WithLp.toLp 2 (fun l => x l + a l) : Plane) j
        have : |x j + a j| ≤
            ‖WithLp.toLp 2 (fun l => x l + a l)‖ := by
          simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using hcoord'
        exact this.trans hy
      have htriangle : |x j| ≤ |x j + a j| + |a j| := by
        calc
          |x j| = |(x j + a j) - a j| := by congr 1; ring
          _ ≤ |x j + a j| + |a j| := abs_sub _ _
      linarith [ha j]
    exact (not_lt_of_ge hi) (hxsmall i)
  have hpoisson := TiltedIsing.Impl.RG.referenceSampling_poisson g hgSupport
  have hinv : (∫ x : Plane, 𝓕 g x) = g 0 := by
    have heq : (𝓕⁻ (𝓕 g : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ)) = g := by simp
    have h := congrArg (fun q : 𝓢(Plane, ℂ) => q 0) heq
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
    simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul] using h
  have hcenter : U a = ((k : ℕ) : ℝ) • p := by
    rw [hU]
    ext i
    simp only [a, PiLp.smul_apply]
    dsimp [c]
    field_simp [Real.pi_ne_zero]
  have hg0 : g 0 = f (((k : ℕ) : ℝ) • p) := by
    simp only [g, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    change f (U (0 - -a)) = f (((k : ℕ) : ℝ) • p)
    exact congrArg f (by simpa using hcenter)
  refine ⟨?_, ?_⟩
  · simpa [hprofile] using hpoisson.1
  calc
    ∑' z : Fin 2 → ℤ, 𝓕 g (TiltedIsing.Impl.RG.referenceLatticePoint z) =
        ∫ x : Plane, 𝓕 g x := hpoisson.2
    _ = g 0 := hinv
    _ = f (((k : ℕ) : ℝ) • p) := hg0

/-- A fixed annulus has no nonzero reciprocal aliases at every sufficiently large scale. -/
theorem packet10_annularNoAlias_eventually {R : ℝ} (hR : 0 ≤ R) :
    ∃ k₀ : ℕ+, ∀ k : ℕ+, k₀ ≤ k → R < Real.pi * ((k : ℕ) : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (R / Real.pi)
  have hnonneg : 0 ≤ R / Real.pi := div_nonneg hR (le_of_lt Real.pi_pos)
  have hnreal : R / Real.pi < (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt hnonneg hnreal
  let k₀ : ℕ+ := ⟨n, by exact_mod_cast hnpos⟩
  refine ⟨k₀, ?_⟩
  intro k hk
  have hcast : ((k₀ : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk
  have hbase : R < Real.pi * ((k₀ : ℕ) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hnreal Real.pi_pos
    have hcancel : Real.pi * (R / Real.pi) = R := by
      field_simp [Real.pi_ne_zero]
    dsimp [k₀]
    nlinarith
  exact lt_of_lt_of_le hbase (mul_le_mul_of_nonneg_left hcast (le_of_lt Real.pi_pos))

/-- Step (v), method of cumulants for a finite real vector. The covariance is only required
to be positive semidefinite, so singular and degenerate Gaussian limits are included. -/
theorem packet10_jointGaussian_of_projectedCumulants
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hX : ∀ n, AEMeasurable (X n) (P n))
    (hLp : ∀ t n (k : ℕ), MemLp (fun x => ⟪X n x, t⟫) k (P n))
    (hmean : ∀ t, Tendsto (fun n => ∫ x, ⟪X n x, t⟫ ∂P n) atTop (𝓝 0))
    (hvar : ∀ t, Tendsto (fun n => Var[fun x => ⟪X n x, t⟫; P n]) atTop
      (𝓝 (t ⬝ᵥ S *ᵥ t)))
    (hc : ∀ t k, 3 ≤ k →
      Tendsto (fun n => realCumulant (P n) (fun x => ⟪X n x, t⟫) k) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id P (multivariateGaussian 0 S) :=
  TiltedIsing.Impl.Probability.tendstoInDistribution_multivariateGaussian_of_cumulants
    P X S hS hX hLp hmean hvar hc

/-- Step (vi)'s covariance input, specialized to a difference of two zero-integral Schwartz tests.
The statement supplies both square integrability at each scale and convergence of its second moment. -/
theorem packet10_covarianceCard_testDifference
    (ν : StationaryErgodicLozengeLaw) (AD : Plane ≃ₗ[ℝ] Plane)
    (hcov : Packet10HeightCovarianceAt ν AD) (F G : SchwartzMap Plane ℝ)
    (hF : (∫ u, F u) = 0) (hG : (∫ u, G u) = 0) :
    ∃ aStar : ℝ, ∃ Ld : Plane ≃ₗ[ℝ] Plane,
      HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν) aStar AD Ld ∧
      (∀ k : ℕ+, Integrable (fun h =>
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
          (⇑(F - G : 𝓢(Plane, ℝ))) h ^ 2)
        (hmsosDiagonalHeightLaw ν : Measure _)) ∧
      Tendsto (fun k : ℕ+ => Complex.ofReal (∫ h,
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
          (⇑(F - G : 𝓢(Plane, ℝ))) h ^ 2
          ∂(hmsosDiagonalHeightLaw ν : Measure _))) atTop
        (𝓝 (diagonalHeightFourierCovariance aStar AD
          (⇑(F - G : 𝓢(Plane, ℝ))) (⇑(F - G : 𝓢(Plane, ℝ))))) := by
  rcases hcov with ⟨aStar, Ld, hparameters, hlogVariance, htested, hsecond⟩
  have hzero : (∫ u, (F - G : 𝓢(Plane, ℝ)) u) = 0 := by
    change (∫ u : Plane, F u - G u) = 0
    rw [integral_sub F.integrable G.integrable, hF, hG]
    ring
  have h := htested (F - G) (F - G) hzero hzero
  refine ⟨aStar, Ld, hparameters, ?_, ?_⟩
  · intro k
    simpa only [pow_two] using h.1 k
  · simpa only [pow_two] using h.2

end TiltedIsing.Impl.RG.Weak51

end
