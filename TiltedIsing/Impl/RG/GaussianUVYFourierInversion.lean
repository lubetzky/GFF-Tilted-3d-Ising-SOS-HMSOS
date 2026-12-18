-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYTransferSupport
public import TiltedIsing.Impl.RG.GaussianUVInputRepair
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarMass
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Fourier inversion of the quadratic on the native cell -/

public section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

private theorem phase_unique (T : ℝ) (hT : 0 < T)
    {μ ν : VectorMeasure (ReferenceUVSquareTorus T) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ n : ℤ × ℤ,
      (∫ᵛ x, referenceUV_densityPhase T n x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        ∫ᵛ x, referenceUV_densityPhase T n x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :
    μ = ν := by
  let e := AddCircle.homeomorphAddCircle T (1 : ℝ) hT.ne' one_ne_zero
  let Q : ReferenceUVSquareTorus T ≃ₜ UnitAddTorus (Fin 2) :=
    (e.prodCongr e).trans (Homeomorph.piFinTwo fun _ => UnitAddCircle).symm
  refine referenceUV_liftKernel_ext_of_twistedFourierTests Q Q.continuous.measurable Q.symm
    Q.symm.continuous.measurable (.of_forall Q.symm_apply_apply) (.of_forall Q.symm_apply_apply)
    (fun _ => 1) measurable_const (fun _ => norm_one) ?_
  intro p
  have hc (j : ℤ) (z : AddCircle T) : fourier j (e z) = fourier j z := by
    refine Quotient.inductionOn z fun y => ?_
    change fourier j (e (y : AddCircle T)) = _
    rw [show e (y : AddCircle T) = ((y * (T⁻¹ * 1) : ℝ) : UnitAddCircle) from
      AddCircle.homeomorphAddCircle_apply_mk T (1 : ℝ) hT.ne' one_ne_zero y,
      fourier_coe_apply, fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hchar (x : ReferenceUVSquareTorus T) :
      mFourier p (Q x) = referenceUV_densityPhase T (-p 0, -p 1) x := by
    change (∏ i : Fin 2, fourier (p i) (Q x i)) = _
    rw [Fin.prod_univ_two]
    change fourier (p 0) (e x.1) * fourier (p 1) (e x.2) = _
    simp only [hc, referenceUV_densityPhase, neg_neg]
  simpa only [mul_one, hchar] using h (-p 0, -p 1)

private theorem phase_pairing (T : ℝ) [Fact (0 < T)]
    {f : ReferenceUVSquareTorus T → ℂ} (hf : Integrable f) (p : ℤ × ℤ) :
    (∫ᵛ x, referenceUV_densityPhase T p x
        ∂[ContinuousLinearMap.mul ℝ ℂ; volume.withDensityᵥ f]) =
      ∫ x, referenceUV_densityPhase T p x * f x := by
  apply referenceUV_pair_withDensityᵥ _ _ hf _ (continuous_densityPhase T p).measurable 1
  intro x
  simp [referenceUV_densityPhase, fourier_apply]

/-- All character readouts identify the kernel on the native centered cell.
The native coordinate is the second position minus the first. -/
theorem packet8UVYkernel_ae_nativeCell_of_characterReadouts
    (D : AdaptedInfraredCutoffData) (r : ℕ) {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (N : ℤ) (a b : ℤˣ) (A : ℂ)
    (f : ReferenceUVSquareTorus (s * L) → ℂ) (hf : Measurable f)
    (hfint : letI : Fact (0 < s * L) := ⟨mul_pos hs hL⟩; Integrable f)
    (hCoefficient :
      letI : Fact (0 < s * L) := ⟨mul_pos hs hL⟩
      ∀ n : ℤ × ℤ, packet8UVYcoeff D r L N a b n =
        A * ∫ x, referenceUV_densityPhase (s * L) (-n) x * f x) :
    ∀ᵐ y ∂volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (s * L / 2)),
      packet8UVYkernel D r L N a b ((-s⁻¹) • y) =
        A * (s : ℂ)^2 * f (referenceUV_toSquareTorus (s * L) y) := by
  classical
  let T := s * L
  have hT : 0 < T := mul_pos hs hL
  letI : Fact (0 < T) := ⟨hT⟩
  let C := packet8UVYcoeff D r L N a b
  let g := fun x : ReferenceUVSquareTorus T =>
    ((L : ℂ)^2)⁻¹ * ∑ n ∈ packet8UVBox L N, C n * referenceUV_densityPhase T n x
  let F := fun x => A * (s : ℂ)^2 * f x
  have hg : Continuous g := continuous_const.mul
    (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_densityPhase T n))
  have hF : Measurable F := measurable_const.mul hf
  have hi (h : ReferenceUVSquareTorus T → ℂ) (hh : Continuous h) : Integrable h :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  letI := referenceUV_torusContinuousDensity_finiteVariation T g hg
  have hFi : Integrable F := hfint.const_mul _
  letI : IsFiniteMeasure (volume.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hFi]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using hasFiniteIntegral_iff_enorm.mp hFi.2⟩
  have hEq : (volume.withDensityᵥ g) = volume.withDensityᵥ F := by
    apply phase_unique T hT
    intro p
    rw [phase_pairing T (hi g hg), phase_pairing T hFi]
    have hG : (∫ x, referenceUV_densityPhase T p x * g x) = (s : ℂ)^2 * C (-p) := by
      have he (x : ReferenceUVSquareTorus T) :
          referenceUV_densityPhase T p x * g x =
            ((L : ℂ)^2)⁻¹ * ∑ n ∈ packet8UVBox L N,
              referenceUV_densityPhase T p x * (C n * referenceUV_densityPhase T n x) := by
        rw [← Finset.mul_sum]
        exact mul_left_comm _ _ _
      simp_rw [he]
      rw [integral_const_mul, integral_finsetSum]
      · have term (n : ℤ × ℤ) :
            (∫ x, referenceUV_densityPhase T p x * (C n * referenceUV_densityPhase T n x)) =
              if n = -p then C n * (T : ℂ)^2 else 0 := by
          simp_rw [mul_left_comm (referenceUV_densityPhase T p _) (C _), densityPhase_indexAdd]
          rw [integral_const_mul, referenceUV_densityPhase_integral]
          by_cases hn : n = -p
          · subst n; simp
          · have hn' : p + n ≠ 0 := by simpa [add_eq_zero_iff_neg_eq, eq_comm] using hn
            simp [hn, hn']
        rw [Finset.sum_congr rfl (fun n _ => term n), Finset.sum_ite_eq']
        by_cases hp : -p ∈ packet8UVBox L N
        · simp only [hp, ite_true, T, Complex.ofReal_mul]
          have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
          field_simp [hLc]
        · have hzero : C (-p) = 0 := packet8UVYcoeff_zero_of_notMem_box D r hL N a b hp
          simp [hp, hzero]
      · intro n _
        exact hi _ ((continuous_densityPhase T p).mul
          (continuous_const.mul (continuous_densityPhase T n)))
    rw [hG]
    have hC := hCoefficient (-p)
    simp only [neg_neg] at hC
    rw [show C (-p) = A * ∫ x, referenceUV_densityPhase T p x * f x from hC]
    simp_rw [F, mul_left_comm (referenceUV_densityPhase T p _), integral_const_mul]
    ring
  have hAE := (hi g hg).ae_eq_of_withDensityᵥ_eq hFi hEq
  have hlift := referenceUV_squareCellLift_preserving T
  change ∀ᵐ y ∂_, packet8UVYkernel D r L N a b ((-s⁻¹) • y) =
    F (referenceUV_toSquareTorus T y)
  rw [← hlift.map_eq]
  have hMeas : Measurable (fun y => packet8UVYkernel D r L N a b ((-s⁻¹) • y)) := by
    unfold packet8UVYkernel
    fun_prop
  apply (ae_map_iff hlift.measurable.aemeasurable
    (measurableSet_eq_fun hMeas
      (hF.comp (referenceUV_toSquareTorus_continuous T).measurable))).2
  filter_upwards [hAE] with x hx
  simp only [Function.comp_apply, referenceUV_squareCellLift_quotient, ← hx]
  have hphase (n : ℤ × ℤ) :
      Complex.exp (Complex.I * ((2 * Real.pi / L *
        ((n.1 : ℝ) * (((-s⁻¹) • referenceUV_squareCellLift T x : ℝ × ℝ).1) +
          (n.2 : ℝ) * (((-s⁻¹) • referenceUV_squareCellLift T x : ℝ × ℝ).2)) : ℝ) : ℂ)) =
        referenceUV_densityPhase T n x := by
    conv_rhs => rw [← referenceUV_squareCellLift_quotient T x,
      referenceUV_densityPhase_toSquareTorus, referenceDensityTorusDifferencePhase]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    dsimp [T]
    push_cast
    field_simp
    <;> ring
  simp only [packet8UVYkernel, hphase, g, C]

/-- Apply the character bridge to a finite native density lifted to the centered cell. -/
theorem packet8UVYkernel_ae_nativeCell_of_liftedCharacterReadouts
    (D : AdaptedInfraredCutoffData) (r : ℕ) {L : ℝ} (hL : 0 < L) (N : ℤ) (a b : ℤˣ)
    (f : ReferenceUVSquareTorus (packet8UVTorusSize D L) → ℂ) (hf : Measurable f)
    (hfint :
      letI : Fact (0 < packet8UVTorusSize D L) := ⟨mul_pos
        (div_pos D.shell.dStar.property (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) hL⟩
      Integrable f)
    (μ : VectorMeasure (ℝ × ℝ) ℂ)
    (hDensity :
      let s := packet8UVLengthUnit D
      let hs : 0 < s := div_pos D.shell.dStar.property
        (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
      let T := packet8UVTorusSize D L
      letI : Fact (0 < T) := ⟨mul_pos hs hL⟩
      μ = (volume.withDensityᵥ f).map (referenceUV_squareCellLift T))
    (hCoefficient : ∀ n : ℤ × ℤ, packet8UVYcoeff D r L N a b n =
      2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ) *
        (∫ᵛ y, referenceUV_densityPhase (packet8UVTorusSize D L) (-n)
          (referenceUV_toSquareTorus (packet8UVTorusSize D L) y)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) :
    let s := packet8UVLengthUnit D
    let T := s * L
    ∀ᵐ y ∂volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (T / 2)),
      packet8UVYkernel D r L N a b ((-s⁻¹) • y) =
        (2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ)) * (s : ℂ)^2 *
          f (referenceUV_toSquareTorus T y) := by
  dsimp only
  let s := packet8UVLengthUnit D
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let T := packet8UVTorusSize D L
  letI : Fact (0 < packet8UVTorusSize D L) := ⟨mul_pos hs hL⟩
  refine packet8UVYkernel_ae_nativeCell_of_characterReadouts D r hL hs N a b _ f hf hfint ?_
  intro n
  let test := fun y => referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T y)
  have htest : Measurable test := (continuous_densityPhase T (-n)).measurable.comp
    (referenceUV_toSquareTorus_continuous T).measurable
  have hbound (y : ℝ × ℝ) : ‖test y‖ ≤ 1 := by
    simp [test, referenceUV_densityPhase, fourier_apply]
  have hPair := referenceUV_pair_projectedDensity volume f hfint
    (referenceUV_squareCellLift T) (referenceUV_squareCellLift_measurable T) test htest 1 hbound
  simp only [test, referenceUV_squareCellLift_quotient] at hPair
  have hμ : μ = (volume.withDensityᵥ f).map (referenceUV_squareCellLift T) := hDensity
  rw [hCoefficient, hμ]
  congr 1

