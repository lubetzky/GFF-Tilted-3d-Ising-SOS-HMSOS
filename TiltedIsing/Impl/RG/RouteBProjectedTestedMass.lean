-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierFactors
import all TiltedIsing.Impl.RG.CoefficientRgSampledExteriorAdaptedPropagation

/-! # Recover absolute coefficient mass from the adapted tests -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- A supported plane wave with both momentum coordinates nonzero has
constant positive magnitude at every field site and for every jet.
Its tested summability therefore supplies the unweighted coefficient mass. -/
theorem RouteBTestedEq.positionMass_of_planeWave
    {R : ℝ} {S : Set ℂ} {n : ℕ} {K L : SourceRGRawKernel}
    (h : RouteBTestedEq R S n K L) (q : ℂ) (hR : ‖q‖ ≤ R) (hq : q ∈ S)
    (hRe : q.re ≠ 0) (hIm : q.im ≠ 0) (a : Fin n → JetLeg) :
    Summable (fun x => ‖K n a x‖) ∧ Summable (fun x => ‖L n a x‖) := by
  let φ : JetLowFamily R n := fun _ b => JetLowFunction.planeWave R b q hR
  have hφ (i : Fin n) (b : Fin 4) : ∀ᵐ k ∂(φ i b).spectralMeasure, k ∈ S := by
    change ∀ᵐ k ∂Measure.dirac q, k ∈ S
    rw [ae_dirac_eq]
    exact hq
  let w (i : Fin n) := ‖jetLegMultiplier (a i).1 (a i).2 (q.re, q.im)‖
  have hw (i : Fin n) : 0 < w i := by
    apply norm_pos_iff.mpr
    unfold jetLegMultiplier
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hSign : jetLabelSign (a i).1 ≠ 0 := by
      unfold jetLabelSign
      split <;> norm_num
    have hCoord : jetMomentumCoordinate (q.re, q.im) j ≠ 0 := by
      unfold jetMomentumCoordinate
      split <;> assumption
    exact pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hSign hCoord)))
  have hprod : (∏ i, w i) ≠ 0 :=
    (Finset.prod_pos (fun i _ => hw i)).ne'
  have hValue (i : Fin n) (x : ℤ × ℤ) :
      ‖φ.jetValue i (a i) x‖ = w i := by
    simp only [φ, JetLowFamily.jetValue, jetShellPlaneWave_jet, w, norm_mul]
    rw [jetShellPhase, Complex.norm_exp_I_mul_ofReal, one_mul]
  have finish (U : SourceRGRawKernel)
      (hU : Summable (fun x => U n a x * ∏ i, φ.jetValue i (a i) (x i))) :
      Summable (fun x => ‖U n a x‖) := by
    apply (summable_mul_right_iff hprod).mp
    refine hU.norm.congr ?_
    intro x
    simp only [norm_mul, norm_prod, hValue]
  obtain ⟨hK, hL, _⟩ := h φ hφ
  exact ⟨finish K (hK a), finish L (hL a)⟩

/-- At an adapted shell the necessary plane wave can be chosen inside its
positive inner ball. Whole tuples of field labels keep the same mass. -/
theorem RouteBTestedEq.adaptedPositionMass (D : AdaptedInfraredCutoffData) (j n : ℕ)
    {K L : SourceRGRawKernel}
    (h : RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) n K L) :
    Summable (fun y : Fin n → JetLeg × (ℤ × ℤ) => ‖K n (Prod.fst ∘ y) (Prod.snd ∘ y)‖) ∧
    Summable (fun y : Fin n → JetLeg × (ℤ × ℤ) => ‖L n (Prod.fst ∘ y) (Prod.snd ∘ y)‖) := by
  obtain ⟨r, hr, hrR, hBall⟩ := exists_closedBall_subset_jetAdaptedLowRegion D j
  let q : ℂ := ⟨r / 2, r / 2⟩
  have hq : ‖q‖ ≤ r := by
    refine (Complex.norm_le_abs_re_add_abs_im q).trans ?_
    change |r / 2| + |r / 2| ≤ r
    rw [abs_of_nonneg (half_pos hr).le]
    linarith
  have hRadius := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hqπ : ‖q‖ ≤ Real.pi := by linarith only [hq, hrR, hRadius.1, hRadius.2]
  have hqS : q ∈ jetAdaptedLowRegion D j :=
    hBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)
  have hp (a : Fin n → JetLeg) := h.positionMass_of_planeWave q hqπ hqS
    (half_pos hr).ne' (half_pos hr).ne' a
  let E := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => ℤ × ℤ)
  constructor
  · exact ((summable_prod_of_nonneg (f := fun y => ‖K n y.1 y.2‖) (fun _ => norm_nonneg _)).2
      ⟨fun a => (hp a).1, Summable.of_finite⟩).comp_injective E.injective
  · exact ((summable_prod_of_nonneg (f := fun y => ‖L n y.1 y.2‖) (fun _ => norm_nonneg _)).2
      ⟨fun a => (hp a).2, Summable.of_finite⟩).comp_injective E.injective

end TiltedIsing.Impl.RG
