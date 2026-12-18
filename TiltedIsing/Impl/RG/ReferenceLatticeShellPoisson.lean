-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTorusImage
public import TiltedIsing.Impl.RG.ReferenceUVPoissonScale
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public section
open MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
namespace TiltedIsing.Impl.RG

/-- A sampled arbitrary admissible shell profile is a compactly supported Schwartz function. -/
theorem referenceLattice_shell_profileSchwartz (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        referenceLatticeShellProfilePropagator χ h chirality ((2 * Real.pi / L) • (q 0, q 1)) *
          Complex.exp (-Complex.I * (momentumPairing ((2 * Real.pi / L) • (q 0, q 1)) x : ℝ))) ∧
      (∀ q : Fin 2 → ℝ, (∃ i, R < |q i|) → f (WithLp.toLp 2 q) = 0) := by
  let r : ℝ := 2 * Real.pi / L
  let s : ℝ := (2 : ℝ) ^ (-h)
  let R : ℝ := 2 / (s * r)
  have hr : 0 < r := div_pos (by positivity) hL
  have hs : 0 < s := by dsimp [s]; positivity
  let P : ReferenceSamplingPlane →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.proj (R := ℝ) 0).prod (ContinuousLinearMap.proj (R := ℝ) 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let f₀ : ReferenceSamplingPlane → ℂ := fun q =>
    referenceLatticeShellProfilePropagator χ h chirality (r • P q) *
      Complex.exp (-Complex.I * (momentumPairing (r • P q) x : ℝ))
  have h₀ : ContDiff ℝ ∞ f₀ := by
    unfold f₀
    apply ContDiff.mul
    · simp_rw [referenceLatticeShellProfilePropagator_rescale χ h chirality]
      exact contDiff_const.mul ((referenceLatticeShellProfilePropagator_zero_contDiff χ chirality).comp
        (by fun_prop))
    · simp_rw [← momentumPairingCLM_apply]
      have hswap (q : ReferenceSamplingPlane) :
          (momentumPairingCLM (r • P q)) x = momentumPairingCLM x (r • P q) := by
        simp [momentumPairingCLM_apply, momentumPairing, mul_comm]
      have hcast : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
          ((momentumPairingCLM (r • P q)) x : ℂ)) := by
        simp_rw [hswap]
        have hmap : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane => r • P q) := by
          fun_prop
        have hp : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
            momentumPairingCLM x (r • P q)) := (momentumPairingCLM x).contDiff.comp hmap
        change ContDiff ℝ ∞ (Complex.ofRealCLM ∘
          fun q : ReferenceSamplingPlane => momentumPairingCLM x (r • P q))
        exact Complex.ofRealCLM.contDiff.comp hp
      exact Complex.contDiff_exp.comp (contDiff_const.mul hcast)
  have hzero (q : Fin 2 → ℝ) (hq : ∃ i, R < |q i|) : f₀ (WithLp.toLp 2 q) = 0 := by
    have hP : P (WithLp.toLp 2 q) = (q 0, q 1) := rfl
    have hcoord : ∀ i : Fin 2, |q i| ≤ momentumNorm (q 0, q 1) := by
      intro i
      rw [← Real.sqrt_sq_eq_abs (q i)]
      apply Real.sqrt_le_sqrt
      fin_cases i
      · change (q 0)^2 ≤ (q 0)^2 + (q 1)^2
        nlinarith
      · change (q 1)^2 ≤ (q 0)^2 + (q 1)^2
        nlinarith
    obtain ⟨i, hi⟩ := hq
    have hnorm : 2 ≤ momentumNorm ((s * r) • (q 0, q 1)) := by
      change 2 ≤ momentumNorm ((s * r) * q 0, (s * r) * q 1)
      rw [momentumNorm_scale (q 0, q 1) _ (mul_pos hs hr)]
      exact ((div_le_iff₀ (mul_pos hs hr)).mp (hi.le.trans (hcoord i))).trans_eq
        (mul_comm _ _)
    unfold f₀
    rw [referenceLatticeShellProfilePropagator_rescale χ h chirality, hP, ← Complex.ofReal_zpow]
    change (s : ℂ) * referenceLatticeShellProfilePropagator χ 0 chirality (s • r • (q 0, q 1)) *
      Complex.exp _ = _
    rw [smul_smul, referenceLatticeShellProfilePropagator,
      referenceLatticeShellProfileCutoff_zero_above χ _ hnorm]
    simp
  have hc : HasCompactSupport f₀ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) :
        IsCompact ((WithLp.toLp 2) '' Set.Icc (fun _ : Fin 2 => -R) (fun _ => R)))
    intro q hq
    refine ⟨q.ofLp, ?_, rfl⟩
    constructor <;> intro i
    · by_contra h
      have hlt : q.ofLp i < -R := lt_of_not_ge h
      exact hq (hzero _ ⟨i, (by linarith : R < -q.ofLp i).trans_le (neg_le_abs _)⟩)
    · by_contra h
      exact hq (hzero _ ⟨i, (lt_of_not_ge h).trans_le (le_abs_self _)⟩)
  exact ⟨hc.toSchwartzMap h₀, R, fun _ => rfl, hzero⟩

/-- An invertible period matrix acts as a continuous linear equivalence on the plane. -/
noncomputable def referenceLatticeMatrixContinuousLinearEquiv
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (show (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) from
    { toFun := referenceLatticeMatrixApply B
      invFun := referenceLatticeMatrixApply B⁻¹
      left_inv := by
        intro q
        rw [referenceLatticeMatrixApply_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
          referenceLatticeMatrixApply_one]
      right_inv := by
        intro q
        rw [referenceLatticeMatrixApply_mul, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
          referenceLatticeMatrixApply_one]
      map_add' := by
        intro q r
        ext <;> simp [referenceLatticeMatrixApply] <;> ring
      map_smul' := by
        intro c q
        exact referenceLatticeMatrixApply_smul B c q }).toContinuousLinearEquiv

/-- The plane equivalence evaluates as the matrix action. -/
theorem referenceLatticeMatrixContinuousLinearEquiv_apply
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (q : ℝ × ℝ) :
    referenceLatticeMatrixContinuousLinearEquiv B hB q = referenceLatticeMatrixApply B q := rfl

/-- Integration after an invertible matrix change of plane coordinates. -/
theorem referenceLatticeMatrixApply_integral (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (g : (ℝ × ℝ) → ℂ) :
    (∫ q : ℝ × ℝ, g (referenceLatticeMatrixApply B q)) =
      |B.det⁻¹| • ∫ q : ℝ × ℝ, g q := by
  let e := referenceLatticeMatrixContinuousLinearEquiv B hB
  have hm : Measure.map (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) volume =
      ENNReal.ofReal |B.det⁻¹| • volume := by
    change Measure.map (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) (volume.prod volume) = _
    rw [← (measurePreserving_finTwoArrow (volume : Measure ℝ)).map_eq]
    have hmB : Measurable (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) := e.continuous.measurable
    rw [Measure.map_map hmB MeasurableEquiv.finTwoArrow.measurable]
    have heq : (fun q : ℝ × ℝ => referenceLatticeMatrixApply B q) ∘ MeasurableEquiv.finTwoArrow =
        MeasurableEquiv.finTwoArrow ∘ Matrix.toLin' B := by
      funext q
      ext <;> simp [referenceLatticeMatrixApply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq, ← Measure.map_map MeasurableEquiv.finTwoArrow.measurable (Matrix.toLin' B).continuous_of_finiteDimensional.measurable]
    rw [← volume_pi, Real.map_matrix_volume_pi_eq_smul_volume_pi hB]
    rw [Measure.map_smul _ MeasurableEquiv.finTwoArrow.measurable.aemeasurable, volume_pi, (measurePreserving_finTwoArrow (volume : Measure ℝ)).map_eq, Measure.volume_eq_prod]
  have hi := e.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  change (∫ q, g q ∂Measure.map (fun q => referenceLatticeMatrixApply B q) volume) = _ at hi
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hi
  exact hi.symm

/-- Fourier coefficient of a phase-shifted multiplier sampled on a matrix lattice. -/
theorem referenceLattice_sampled_fourier_apply (m : (ℝ × ℝ) → ℂ) (L : ℝ) (hL : 0 < L) (x : ℝ × ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hf : ∀ q : Fin 2 → ℝ,
      f (WithLp.toLp 2 q) =
        m ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
          Complex.exp (-Complex.I * (momentumPairing
            ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) x : ℝ)))
    (n : Fin 2 → ℤ) :
    𝓕 f (referenceLatticePoint n) =
      ((|B.det⁻¹| : ℝ) : ℂ) * (L : ℂ) ^ 2 * shellInverseFourierInterpolation m
        (-(x + L • referenceLatticeMatrixApply (B⁻¹).transpose ((n 0 : ℝ), (n 1 : ℝ)))) := by
  let r : ℝ := 2 * Real.pi / L
  let v : ℝ × ℝ := ((n 0 : ℝ), (n 1 : ℝ))
  let y : ℝ × ℝ := -(x + L • referenceLatticeMatrixApply (B⁻¹).transpose v)
  let G : (ℝ × ℝ) → ℂ := fun q => m q * Complex.exp (Complex.I * (momentumPairing q y : ℝ))
  have hr : 0 < r := div_pos (by positivity) hL
  have htransform : 𝓕 f (referenceLatticePoint n) =
      ∫ q : ℝ × ℝ, G (r • referenceLatticeMatrixApply B q) ∂(volume.prod volume) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding _]
    rw [← (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding (fun q : ℝ × ℝ => G (r • referenceLatticeMatrixApply B q))]
    apply integral_congr_ae
    filter_upwards with q
    simp only [hf, referenceLatticePoint, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, smul_eq_mul, G, y, r,
      PiLp.toLp_apply, MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.piFinTwo_apply]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hp := referenceLatticeMatrixApply_dual_pairing B hB v (q 0, q 1)
    dsimp [v] at hp
    have hp' := congrArg (fun t : ℝ => (t : ℂ)) hp
    push_cast at hp'
    dsimp [v]
    field_simp
    linear_combination (L : ℂ) * hp'
  rw [htransform]
  rw [← Measure.volume_eq_prod]
  have hmat : (∫ q : ℝ × ℝ, G (r • referenceLatticeMatrixApply B q)) =
      |B.det⁻¹| • ∫ q : ℝ × ℝ, G (r • q) :=
    referenceLatticeMatrixApply_integral B hB (fun z => G (r • z))
  rw [hmat]
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le)]
  unfold shellInverseFourierInterpolation
  change _ = _ * _ * ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) • ∫ q : ℝ × ℝ, G q ∂(volume.prod volume))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim]
  have hcoef : (r ^ 2)⁻¹ = L ^ 2 * ((2 * Real.pi) ^ 2)⁻¹ := by
    dsimp [r]; field_simp
  rw [hcoef, mul_smul]
  simp only [Complex.real_smul, Complex.ofReal_pow, ← Measure.volume_eq_prod]
  ring

/-- Matrix action transported to the Euclidean sampling plane. -/
noncomputable def referenceLatticeSamplingMatrixEquiv
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  let e : ReferenceSamplingPlane ≃L[ℝ] (ℝ × ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
      (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  e.trans ((referenceLatticeMatrixContinuousLinearEquiv B hB).trans e.symm)

/-- Its coordinates are those of the original matrix action. -/
theorem referenceLatticeSamplingMatrixEquiv_apply
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (q : Fin 2 → ℝ) :
    ((referenceLatticeSamplingMatrixEquiv B hB (WithLp.toLp 2 q)).ofLp 0,
      (referenceLatticeSamplingMatrixEquiv B hB (WithLp.toLp 2 q)).ofLp 1) =
      referenceLatticeMatrixApply B (q 0, q 1) := by
  simp [referenceLatticeSamplingMatrixEquiv, referenceLatticeMatrixContinuousLinearEquiv_apply,
    LinearEquiv.finTwoArrow]

/-- An invertible change of sampling coordinates preserves the compactly supported
Schwartz test, with the transformed symbol and phase. -/
theorem referenceLattice_shell_profileSchwartz_linear
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) (E : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • ((E (WithLp.toLp 2 q)).ofLp 0, (E (WithLp.toLp 2 q)).ofLp 1)) *
        Complex.exp (-Complex.I * (momentumPairing
          ((2 * Real.pi / L) • ((E (WithLp.toLp 2 q)).ofLp 0, (E (WithLp.toLp 2 q)).ofLp 1)) x : ℝ))) ∧
      (∀ q : Fin 2 → ℝ, (∃ i, R < |q i|) → f (WithLp.toLp 2 q) = 0) := by
  obtain ⟨g, R, hg, hz⟩ := referenceLattice_shell_profileSchwartz χ L hL h chirality x
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) :
        IsCompact ((WithLp.toLp 2) '' Set.Icc (fun _ : Fin 2 => -R) (fun _ => R)))
    intro q hq
    refine ⟨q.ofLp, ?_, rfl⟩
    constructor <;> intro i
    · by_contra h
      have hlt : q.ofLp i < -R := lt_of_not_ge h
      exact hq (hz _ ⟨i, (by linarith : R < -q.ofLp i).trans_le (neg_le_abs _)⟩)
    · by_contra h
      exact hq (hz _ ⟨i, (lt_of_not_ge h).trans_le (le_abs_self _)⟩)
  have hc' : HasCompactSupport (fun q => g (E q)) := hc.comp_homeomorph E.toHomeomorph
  let f : 𝓢(ReferenceSamplingPlane, ℂ) := hc'.toSchwartzMap ((g.smooth (⊤ : ℕ∞)).comp E.contDiff)
  obtain ⟨R', hR'⟩ := hc'.isCompact.isBounded.subset_closedBall 0
  refine ⟨f, R', ?_, ?_⟩
  · intro q
    exact hg (E (WithLp.toLp 2 q)).ofLp
  · intro q ⟨i, hi⟩
    by_contra hn
    have hmem : WithLp.toLp 2 q ∈ Function.support (fun q => g (E q)) := hn
    have hball := hR' (subset_closure hmem)
    have hnrm : ‖WithLp.toLp 2 q‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hcoord : |q i| ≤ ‖WithLp.toLp 2 q‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 q) i
    linarith

/-- The shell test sampled on an arbitrary invertible matrix lattice is Schwartz
and supported in a bounded coordinate box. -/
theorem referenceLattice_shell_profileSchwartz_matrix
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
        Complex.exp (-Complex.I * (momentumPairing
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) x : ℝ))) ∧
      (∀ q : Fin 2 → ℝ, (∃ i, R < |q i|) → f (WithLp.toLp 2 q) = 0) := by
  obtain ⟨f, R, hf, hz⟩ := referenceLattice_shell_profileSchwartz_linear χ L hL h chirality x
    (referenceLatticeSamplingMatrixEquiv B hB)
  refine ⟨f, R, ?_, hz⟩
  intro q
  simpa only [referenceLatticeSamplingMatrixEquiv_apply] using hf q

/-- Shifted Poisson summation for the shell sampled on an invertible matrix lattice.
The Fourier coefficients on the right can subsequently be converted to physical images. -/
theorem referenceLattice_shell_shifted_poisson_matrix
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (a : Fin 2 → ℝ) :
    ∃ f : 𝓢(ReferenceSamplingPlane, ℂ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) *
        Complex.exp (-Complex.I * (momentumPairing
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (q 0, q 1)) x : ℝ))) ∧
      (∑' z : ℤ × ℤ,
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2)) *
        Complex.exp (-Complex.I * (momentumPairing
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2)) x : ℝ))) =
        ∑' n : Fin 2 → ℤ, 𝓕 f (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  obtain ⟨f, R, hf, hz⟩ := referenceLattice_shell_profileSchwartz_matrix χ L hL h chirality x B hB
  refine ⟨f, hf, ?_⟩
  have hp := referenceUV_shifted_poisson f R hz a
  simpa only [hf, Pi.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] using hp

/-- The half-period Fourier character is the antiperiodic image sign. -/
theorem referenceLattice_half_period_character (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)) =
      referenceDensityTorusImageSign (n 0, n 1) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_add]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) =
      ((n 0 + n 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite,
    referenceDensityTorusImageSign]

/-- Shifted matrix-lattice Poisson formula with explicit physical image coefficients. -/
theorem referenceLattice_shell_shifted_poisson_images (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (a : Fin 2 → ℝ) :
      (∑' z : ℤ × ℤ,
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2)) *
        Complex.exp (-Complex.I * (momentumPairing
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2)) x : ℝ))) =
        ∑' n : Fin 2 → ℤ,
          (((|B.det⁻¹| : ℝ) : ℂ) * (L : ℂ) ^ 2 * shellInverseFourierInterpolation
            (referenceLatticeShellProfilePropagator χ h chirality)
              (-(x + L • referenceLatticeMatrixApply (B⁻¹).transpose ((n 0 : ℝ), (n 1 : ℝ))))) *
          UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  obtain ⟨f, hf, hp⟩ := referenceLattice_shell_shifted_poisson_matrix χ L hL h chirality x B hB a
  rw [hp]
  apply tsum_congr
  intro n
  rw [referenceLattice_sampled_fourier_apply _ L hL x B hB f hf n]

/-- Antiperiodic matrix-lattice Poisson formula, indexed by integer pairs. -/
theorem referenceLattice_shell_half_shift_poisson_images (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
      (∑' z : ℤ × ℤ,
        referenceLatticeShellProfilePropagator χ h chirality
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B ((1 / 2 : ℝ) + z.1, (1 / 2 : ℝ) + z.2)) *
        Complex.exp (-Complex.I * (momentumPairing
          ((2 * Real.pi / L) • referenceLatticeMatrixApply B ((1 / 2 : ℝ) + z.1, (1 / 2 : ℝ) + z.2)) x : ℝ))) =
        ∑' n : ℤ × ℤ,
          (((|B.det⁻¹| : ℝ) : ℂ) * (L : ℂ) ^ 2 * shellInverseFourierInterpolation
            (referenceLatticeShellProfilePropagator χ h chirality)
              (-(x + L • referenceLatticeMatrixApply (B⁻¹).transpose ((n.1 : ℝ), (n.2 : ℝ))))) *
          referenceDensityTorusImageSign n := by
  have hp := referenceLattice_shell_shifted_poisson_images χ L hL h chirality x B hB (fun _ => 1 / 2)
  simp_rw [referenceLattice_half_period_character] at hp
  let e := finTwoArrowEquiv ℤ
  refine hp.trans ?_
  simpa [e, finTwoArrowEquiv] using e.tsum_eq (fun n : ℤ × ℤ =>
    (((|B.det⁻¹| : ℝ) : ℂ) * (L : ℂ) ^ 2 * shellInverseFourierInterpolation
      (referenceLatticeShellProfilePropagator χ h chirality)
        (-(x + L • referenceLatticeMatrixApply (B⁻¹).transpose ((n.1 : ℝ), (n.2 : ℝ))))) *
      referenceDensityTorusImageSign n)

/-- Poisson summation identifies the finite retained shell sum with the
antiperiodic image series on the period lattice. -/
theorem referenceLattice_shell_finite_poisson (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) (x : ℝ × ℝ) :
    (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
        Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ))) =
      (referenceLatticeVolume B : ℂ) * referenceLatticeTorusShellImageKernel χ B h chirality x := by
  classical
  have hd : ((B⁻¹).transpose).det ≠ 0 := by
    simp [Matrix.det_transpose, Matrix.det_nonsing_inv, hB]
  have hp := referenceLattice_shell_half_shift_poisson_images χ 1 (by norm_num) h chirality x
    (B⁻¹).transpose hd
  have hinv : (((B⁻¹).transpose)⁻¹).transpose = B := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]
  have hdet : |((B⁻¹).transpose).det⁻¹| = referenceLatticeVolume B := by
    simp [Matrix.det_transpose, Matrix.det_nonsing_inv, referenceLatticeVolume, hB]
  rw [hinv, hdet] at hp
  simp only [div_one, one_smul, one_pow, mul_one] at hp
  have hl : (∑' k : ℤ × ℤ,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
        Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ))) =
      ∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) := by
    apply tsum_eq_sum
    intro k hk
    rw [referenceLatticeShellPropagator_zero_off_retained χ B N h hh chirality k (by simpa using hk), zero_mul]
  have hl' : (∑' k : ℤ × ℤ,
      referenceLatticeShellProfilePropagator χ h chirality
        ((2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose
          ((1 / 2 : ℝ) + k.1, (1 / 2 : ℝ) + k.2)) *
      Complex.exp (-Complex.I * (momentumPairing
        ((2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose
          ((1 / 2 : ℝ) + k.1, (1 / 2 : ℝ) + k.2)) x : ℝ))) =
      ∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
          Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) := by
    convert hl using 1 <;> congr 2 <;> funext k <;>
      simp [referenceLatticeModeMomentum, referenceDensityModeCoordinate, add_comm,
        referenceLatticeShellProfilePropagator, referenceLatticeShellPropagator,
        referenceLatticeShellProfileCutoff, referenceLatticeShellCutoff, referenceLatticeScaleCutoff]
  rw [hl'] at hp
  rw [hp, referenceLatticeTorusShellImageKernel, ← tsum_mul_left]
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro n
  have he : e n = -n := by ext <;> simp [e]
  rw [he]
  have hs : referenceDensityTorusImageSign (-n) = referenceDensityTorusImageSign n :=
    referenceDensityTorusImageSign_neg n
  rw [hs]
  have harg : -(x + referenceLatticeMatrixApply B (((-n).1 : ℝ), ((-n).2 : ℝ))) =
      -x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)) := by
    ext <;> simp [referenceLatticeMatrixApply] <;> ring
  rw [harg]
  push_cast
  ring

/-- Dividing the retained shell sum by the torus volume gives its image kernel. -/
theorem referenceLattice_shell_finite_poisson_normalized (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) (x : ℝ × ℝ) :
    (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k *
        Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ))) /
        (referenceLatticeVolume B : ℂ) =
      referenceLatticeTorusShellImageKernel χ B h chirality x := by
  rw [referenceLattice_shell_finite_poisson χ B hB N h hh chirality x]
  have hv : (referenceLatticeVolume B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  exact mul_div_cancel_left₀ _ hv

/-- The shell image kernel is odd on every period lattice. -/
theorem referenceLatticeTorusShellImageKernel_neg
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    referenceLatticeTorusShellImageKernel χ B h chirality (-x) =
      -referenceLatticeTorusShellImageKernel χ B h chirality x := by
  rw [referenceLatticeTorusShellImageKernel_eq_neg_unreflected]
  simp only [referenceLatticeTorusShellImageKernel, neg_neg]

/-- Every shell image kernel vanishes at coincident points. -/
theorem referenceLatticeTorusShellImageKernel_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (chirality : Bool) :
    referenceLatticeTorusShellImageKernel χ B h chirality 0 = 0 := by
  have hz := referenceLatticeTorusShellImageKernel_neg χ B h chirality 0
  simp only [neg_zero] at hz
  linear_combination (1 / 2 : ℂ) * hz

/-- The finite shell sum vanishes at coincident points on a general lattice. -/
theorem referenceLattice_shell_finite_sum_zero (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) :
    (∑ k ∈ (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset,
      referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k) = 0 := by
  have hz := referenceLattice_shell_finite_poisson χ B hB N h hh chirality 0
  simpa [referenceLatticeTorusShellImageKernel_zero, momentumPairing] using hz

/-- A common bound on inverse matrix entries gives a common lower bound on
lattice displacements, suitable for compact families of shapes. -/
theorem referenceLatticeMatrixApply_coercive_of_inverse_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (E : ℝ) (hE : 0 ≤ E) (hbound : referenceLatticeEntrySum B⁻¹ ≤ E)
    (u : ℝ × ℝ) :
    momentumNorm u ≤ (Real.sqrt 2 * E * Real.sqrt 2) *
      momentumNorm (referenceLatticeMatrixApply B u) := by
  let v := referenceLatticeMatrixApply B u
  have hinv : referenceLatticeMatrixApply B⁻¹ v = u := by
    rw [show v = referenceLatticeMatrixApply B u from rfl,
      referenceLatticeMatrixApply_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      referenceLatticeMatrixApply_one]
  have hcoord := referenceLatticeMatrixApply_abs_le B⁻¹ v
  rw [hinv] at hcoord
  have hnorm : ‖u‖ ≤ E * momentumNorm v := by
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]
      exact hcoord.1.trans (mul_le_mul_of_nonneg_right hbound (momentumNorm_nonneg v))
    · rw [Real.norm_eq_abs]
      exact hcoord.2.trans (mul_le_mul_of_nonneg_right hbound (momentumNorm_nonneg v))
  calc
    momentumNorm u ≤ Real.sqrt 2 * ‖u‖ := momentumNorm_le_sqrt_two_mul_productNorm u
    _ ≤ Real.sqrt 2 * (E * momentumNorm v) :=
      mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (E * (Real.sqrt 2 * ‖v‖)) := by
      gcongr
      exact momentumNorm_le_sqrt_two_mul_productNorm v
    _ = (Real.sqrt 2 * E * Real.sqrt 2) * ‖v‖ := by ring
    _ ≤ (Real.sqrt 2 * E * Real.sqrt 2) * momentumNorm v :=
      mul_le_mul_of_nonneg_left (momentumProductNorm_le v) (by positivity)

/-- On a compact family of invertible period matrices, inverse entries admit a
single finite bound. -/
theorem referenceLattice_inverseEntrySum_bounded_on_compact
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ E : ℝ, 0 < E ∧ ∀ B ∈ K, referenceLatticeEntrySum B⁻¹ ≤ E := by
  have hc : ContinuousOn (fun B : Matrix (Fin 2) (Fin 2) ℝ =>
      referenceLatticeEntrySum B⁻¹) K := by
    intro B hB
    have hi : ContinuousAt (fun A : Matrix (Fin 2) (Fin 2) ℝ => A⁻¹) B := by
      apply continuousAt_matrix_inv
      simpa using (NormedRing.inverse_continuousAt (Units.mk0 B.det (hdet B hB)))
    have hs : Continuous (referenceLatticeEntrySum : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
      unfold referenceLatticeEntrySum
      fun_prop
    exact (hs.continuousAt.comp hi).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro B hB
  exact (hM ⟨B, hB, rfl⟩).trans (le_max_left _ _)

/-- Compact invertible shape families have a uniform positive lattice
coercivity constant. -/
theorem referenceLattice_compact_uniform_coercivity
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ B ∈ K, ∀ u : ℝ × ℝ,
      a * momentumNorm u ≤ momentumNorm (referenceLatticeMatrixApply B u) := by
  obtain ⟨E, hE, hbound⟩ := referenceLattice_inverseEntrySum_bounded_on_compact K hK hdet
  let C : ℝ := Real.sqrt 2 * E * Real.sqrt 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro B hB u
  have h := referenceLatticeMatrixApply_coercive_of_inverse_bound B (hdet B hB)
    E hE.le (hbound B hB) u
  exact (inv_mul_le_iff₀ hC).2 (by simpa [C, mul_comm] using h)

/-- The coercivity constant of a compact shape family scales linearly with
positive lattice dilation. -/
theorem referenceLattice_compact_dilated_coercivity
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ u : ℝ × ℝ,
      (t * a) * momentumNorm u ≤
        momentumNorm (referenceLatticeMatrixApply (t • B) u) := by
  obtain ⟨a, ha, hbound⟩ := referenceLattice_compact_uniform_coercivity K hK hdet
  refine ⟨a, ha, ?_⟩
  intro B hB t ht u
  have hmat : referenceLatticeMatrixApply (t • B) u =
      t • referenceLatticeMatrixApply B u := by
    ext <;> simp [referenceLatticeMatrixApply] <;> ring
  rw [hmat]
  change (t * a) * momentumNorm u ≤ momentumNorm
    (t * (referenceLatticeMatrixApply B u).1, t * (referenceLatticeMatrixApply B u).2)
  rw [momentumNorm_scale _ _ ht]
  nlinarith [hbound B hB u]

/-- A compact family of period matrices has a common summable majorant for
its shell image series at any fixed scale and position. -/
theorem referenceLattice_compact_shell_image_majorant
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    ∃ f : ℤ × ℤ → ℝ, Summable f ∧ ∀ B ∈ K, ∀ n : ℤ × ℤ,
      ‖referenceDensityTorusImageSign n * shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator χ h chirality)
          (x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)))‖ ≤ f n := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_uniform_coercivity K hK hdet
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  let D : ℝ := C * s * Real.exp (c * Real.sqrt (s * momentumNorm x))
  refine ⟨fun n => D * Real.exp (-c * Real.sqrt
    (s * a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))), ?_, ?_⟩
  · obtain ⟨K₀, hK₀, hsum⟩ := infrared_exp_sqrt_lattice_sum c (s * a) hc (mul_pos hs ha)
    exact (hsum (s * a) (mul_pos hs ha) le_rfl).1.mul_left D
  · intro B hB n
    let v := referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ))
    have hv : momentumNorm v ≤ momentumNorm (x + v) + momentumNorm x := by
      have hid : v = (x + v) - x := by abel
      have he (q : ℝ × ℝ) : momentumNorm q = ‖(⟨q.1, q.2⟩ : ℂ)‖ := by
        simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]
      conv_lhs => rw [hid]
      rw [he ((x + v) - x), he (x + v), he x]
      have heq : (⟨((x + v) - x).1, ((x + v) - x).2⟩ : ℂ) =
          (⟨(x + v).1, (x + v).2⟩ : ℂ) - (⟨x.1, x.2⟩ : ℂ) := rfl
      rw [heq]
      exact norm_sub_le (⟨(x + v).1, (x + v).2⟩ : ℂ) (⟨x.1, x.2⟩ : ℂ)
    have harg : s * a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤
        s * momentumNorm (x + v) + s * momentumNorm x := by
      nlinarith [hcoerce B hB ((n.1 : ℝ), (n.2 : ℝ))]
    have hsqrt : Real.sqrt (s * a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))) ≤
        Real.sqrt (s * momentumNorm (x + v)) + Real.sqrt (s * momentumNorm x) := by
      calc
        _ ≤ Real.sqrt (s * momentumNorm (x + v) + s * momentumNorm x) := Real.sqrt_le_sqrt harg
        _ ≤ _ := by
          have h1 := Real.sq_sqrt (mul_nonneg hs.le (momentumNorm_nonneg (x + v)))
          have h2 := Real.sq_sqrt (mul_nonneg hs.le (momentumNorm_nonneg x))
          have h3 := Real.sq_sqrt (add_nonneg
            (mul_nonneg hs.le (momentumNorm_nonneg (x + v)))
            (mul_nonneg hs.le (momentumNorm_nonneg x)))
          nlinarith [Real.sqrt_nonneg (s * momentumNorm (x + v)),
            Real.sqrt_nonneg (s * momentumNorm x),
            Real.sqrt_nonneg (s * momentumNorm (x + v) + s * momentumNorm x)]
    have he : Real.exp (-c * Real.sqrt (s * momentumNorm (x + v))) ≤
        Real.exp (c * Real.sqrt (s * momentumNorm x)) *
          Real.exp (-c * Real.sqrt (s * a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsign : ‖referenceDensityTorusImageSign n‖ = 1 := by
      by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
    rw [norm_mul, hsign, one_mul]
    calc
      _ ≤ C * s * Real.exp (-c * Real.sqrt (s * momentumNorm (x + v))) := by
        simpa [s, v] using hdec h chirality (x + v)
      _ ≤ C * s * (Real.exp (c * Real.sqrt (s * momentumNorm x)) *
          Real.exp (-c * Real.sqrt (s * a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ))))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp [D]; ring

end TiltedIsing.Impl.RG
