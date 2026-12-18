-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentApproximation
public import TiltedIsing.Impl.RG.HeightCurrentJoint
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit

/-! # Gaussian scaling limit from the same-law covariance and cumulants -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology ProbabilityTheory
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The finite-dimensional Gaussian scaling limit supplied on the
same law, with the amplitude and inverse-transpose normalization. -/
theorem packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants
    (ν : StationaryErgodicLozengeLaw) (AD : Plane ≃ₗ[ℝ] Plane)
    (hP8 : Packet10HeightCovarianceAt ν AD) (hP9 : Packet10AnnularEdgeSourceCumulantAt ν) :
    ∃ aStar : ℝ, ∃ Ld : Plane ≃ₗ[ℝ] Plane,
      HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν) aStar AD Ld ∧
      TiltedIsing.HasGFFScalingLimit (hmsosDiagonalHeightLaw ν)
        (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld := by
  have hP8copy := hP8
  obtain ⟨aStar, Ld, hparams, _, _, _⟩ := hP8copy
  let σ := Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)
  refine ⟨aStar, Ld, hparams, ?_⟩
  intro m f hf
  let F (j : Fin m) : 𝓢(Plane, ℝ) := (hf j).2.1.toSchwartzMap (hf j).1
  have hF (j : Fin m) : (∫ u, F j u) = 0 := (hf j).2.2
  let S : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => TiltedIsing.gffCovariance σ Ld (f i) (f j)
  apply packet10_jointHeightGaussian_of_scalarLimits ν F S
  · intro i j
    exact hparams.2.2 ⟨f i, (hf i).1, (hf i).2.1⟩ ⟨f j, (hf j).1, (hf j).2.1⟩
      (hf i).2.2 (hf j).2.2
  · intro t ht
    let G : 𝓢(Plane, ℝ) := ∑ i, t i • F i
    have hG : (∫ u, G u) = 0 := by
      simp only [G, sum_apply, smul_apply, smul_eq_mul]
      rw [integral_finsetSum _ (fun i _ => (F i).integrable.const_mul (t i))]
      simp only [integral_const_mul, hF, mul_zero, Finset.sum_const_zero]
    exact packet10_schwartzHeightGaussian_of_packets8_and9 ν AD hP8 hP9 G hG _ ht

/-- Finite families with spectra in a common fixed annulus have the joint Gaussian limit. The covariance obtained from the tested second moments is positive semidefinite. -/
theorem packet10_jointAnnularHeightGaussian_of_packets8_and9
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : StationaryErgodicLozengeLaw) (AD : Plane ≃ₗ[ℝ] Plane)
    (hP8 : Packet10HeightCovarianceAt ν AD) (hP9 : Packet10AnnularEdgeSourceCumulantAt ν)
    (F : ι → 𝓢(Plane, ℝ)) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R)
    (hs : ∀ i, tsupport (logKernelFourierTransform (F i)) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) :
    ∃ aStar Ld, HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν) aStar AD Ld ∧
      let S : Matrix ι ι ℝ :=
        Matrix.of fun i j => (diagonalHeightFourierCovariance aStar AD (F i) (F j)).re
      S.PosSemidef ∧
        TendstoInDistribution (fun (k : ℕ+) (h : Packet10Site → ℤ) =>
          (WithLp.toLp 2 (fun j => TiltedIsing.testPairing
            (hmsosDiagonalHeightLaw ν : Measure _) k (F j) h) : EuclideanSpace ℝ ι))
          atTop id (fun _ => (hmsosDiagonalHeightLaw ν : Measure _)) (multivariateGaussian 0 S) := by
  obtain ⟨aStar, Ld, hparams, _, htested, _⟩ := hP8
  let S : Matrix ι ι ℝ :=
    Matrix.of fun i j => (diagonalHeightFourierCovariance aStar AD (F i) (F j)).re
  refine ⟨aStar, Ld, hparams, packet10_jointHeightGaussian_of_scalarLimits ν F S ?_ ?_⟩
  · have hF (i : ι) : (∫ p, F i p) = 0 := by
      have hz : logKernelFourierTransform (F i) 0 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => by
          have h := (hs i hz).1
          simpa [norm_zero, not_le.mpr hε] using h)
      rw [logKernelFourierTransform_zero] at hz
      exact Complex.ofReal_eq_zero.mp hz
    intro i j
    obtain ⟨hI, hT⟩ := htested (F i) (F j) (hF i) (hF j)
    refine ⟨hI, ?_⟩
    simpa only [S, Matrix.of_apply, Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hT
  · intro t ht
    let G : 𝓢(Plane, ℝ) := ∑ i, t i • F i
    let K : Set Plane := {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}
    have hK : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
    have hG : tsupport (logKernelFourierTransform G) ⊆ K := by
      apply closure_minimal _ hK
      intro q hq
      by_contra hn
      have hz (i : ι) : logKernelFourierTransform (F i) q = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hh => hn (hs i hh))
      have he : logKernelFourierTransform G q = ∑ i, (t i : ℂ) *
          logKernelFourierTransform (F i) q := by
        unfold logKernelFourierTransform
        simp only [G, sum_apply, smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
          Finset.mul_sum]
        have hi (i : ι) : Integrable (fun p : Plane =>
            Complex.exp (-((inner ℝ q p : ℝ) : ℂ) * Complex.I) * ((t i : ℂ) * (F i p : ℂ))) := by
          apply ((F i).integrable.norm.const_mul ‖t i‖).mono
          · have hc : Continuous (fun p : Plane =>
                Complex.exp (-((inner ℝ q p : ℝ) : ℂ) * Complex.I) * ((t i : ℂ) * (F i p : ℂ))) := by
              have hinner : Continuous (fun p : Plane => ((inner ℝ q p : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
              have hf : Continuous (fun p : Plane => (F i p : ℂ)) :=
                Complex.continuous_ofReal.comp (F i).continuous
              fun_prop
            exact hc.aestronglyMeasurable
          · filter_upwards with p
            simp [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.norm_real, Real.norm_eq_abs]
        rw [integral_finsetSum _ (fun i _ => hi i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p => by ring)
      exact hq (by simp [he, hz])
    exact packet10_annularHeightGaussian_of_secondMoment_and_P9 ν hP9 G hε hR hG _ ht

end TiltedIsing.Impl.RG.Weak51
