-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKineticVolume
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuadraticMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftWeightedLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCompensation
import TiltedIsing.Impl.Reference.C3QuarticOccupiedMomentTransfer

/-! # Weighted period limit of the incoming kinetic subtraction -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem kineticPair_planarWeight (κ : ℝ) (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    referencePlanar_steinerWeight κ x =
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (x (.inl 0) - x (.inl 1)) 0) := by
  classical
  have hImage : Finset.univ.image x = {x (.inl 0), x (.inl 1)} := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i | i,hi⟩
      · fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr hi.symm
      · exact Fin.elim0 i
    · rintro (h | h)
      · exact ⟨.inl 0, h.symm⟩
      · exact ⟨.inl 1, h.symm⟩
  rw [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, hImage,
    referenceUV_steinerWeight, referenceUV_steinerLength_pair, Finset.coe_insert,
    Finset.coe_singleton, Metric.diam_pair, referenceUV_steinerEdgeWeight, dist_zero_right, dist_eq_norm]

private theorem kineticPair_fourthMoment_le (κ : ℝ) (hκ : 0 < κ)
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    let d := ‖x (.inl 0) - x (.inl 1)‖
    let F : ℝ := 2 * (1 + ((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ))
    (1+d)^4 ≤ F * referenceUV_steinerEdgeWeight κ
      ((2 : ℝ) • (x (.inl 0) - x (.inl 1))) 0 := by
  intro d F
  have hd : 0 ≤ d := norm_nonneg _
  let E := Real.exp (2*κ*Real.sqrt (2*d))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hExp : Real.exp ((κ/2)*Real.sqrt d) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) (by positivity)
  let C : ℝ := ((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : d^2 ≤ C*E := (displacement_pow_le_exp hκ hd 2).trans
    (mul_le_mul_of_nonneg_left hExp hC)
  have hSquare : (1+d)^2 ≤ F*E := calc
    _ ≤ 2*(1+d^2) := by nlinarith [sq_nonneg (d-1)]
    _ ≤ 2*(E+C*E) := mul_le_mul_of_nonneg_left (add_le_add hE hD) (by norm_num)
    _ = _ := by change 2*(E+C*E) = (2*(1+C))*E; ring
  rw [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
  change (1+d)^4 ≤ F * ((1+2*d)^2 * E)
  calc
    _ = (1+d)^2 * (1+d)^2 := by ring
    _ ≤ (1+2*d)^2 * (F*E) := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hSquare (by positivity) (by positivity)
    _ = _ := by ring

private theorem kineticPair_spatialWeight_le (κ : ℝ) (hκ : 0 ≤ κ)
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    referencePlanar_steinerWeight κ x ≤ ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ ((2 : ℝ) • (x (.inl 0) - x (.inl 1))) 0) := by
  rw [kineticPair_planarWeight]
  simp only [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  apply ENNReal.ofReal_le_ofReal
  have h := norm_nonneg (x (.inl 0) - x (.inl 1))
  gcongr <;> linarith

/-- The centered incoming kinetic measure converges in the planar
quadratic displacement weight. The plane measure also has a positive
Steiner reserve, chosen before the period and chirality. -/
theorem nativeCenteredC3KineticCoefficient_auxiliaryWeightedLimit
    (Q : GMT20Parameters) (s : ℝ) (hs : 0 < s) :
    ∃ κ > 0, ∀ (z : ℂ) (v : ℤˣ),
      let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
      let F q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q
      let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation F)).map nativeCenteredKineticPositions
      let U T := nativeCenteredC3KineticCoefficient Q s T 0 z a v
      IsFiniteMeasure ν.variation ∧
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂ν.variation) < ⊤ ∧
      Tendsto (fun T : ℝ => ∫⁻ x, referencePlanar_steinerWeight 0 x
        ∂(U T - ν).variation) atTop (𝓝 0) := by
  obtain ⟨C,κ,hC,hκ,H⟩ := nativeCenteredC3KineticCoefficient_weightedMass Q
  refine ⟨κ,hκ,?_⟩
  intro z v a F ν U
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let d (x : X) := ‖x (.inl 0) - x (.inl 1)‖
  let W (x : X) := referenceUV_steinerEdgeWeight κ
    ((2 : ℝ) • (x (.inl 0) - x (.inl 1))) 0
  have hW : Continuous W := by unfold W referenceUV_steinerEdgeWeight; fun_prop
  have hW₀ (x : X) : 0 ≤ W x := by unfold W referenceUV_steinerEdgeWeight; positivity
  let M := ENNReal.ofReal (2*C*‖z‖)
  have hU : ∀ᶠ T : ℝ in atTop, (∫⁻ x, ENNReal.ofReal (W x) ∂(U T).variation) ≤ M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [pow_zero,div_one,W,U,M,a,mul_assoc,mul_left_comm,mul_comm]
      using H Q rfl s T hs hT 0 z v
  obtain ⟨hν,hDist⟩ := tendsto_nativeCenteredC3KineticCoefficient_variation Q s 0 z a v
  have hD : Tendsto (fun T => VectorMeasure.etvDist (U T) ν) atTop (𝓝 0) := hDist
  have hνW : (∫⁻ x, ENNReal.ofReal (W x) ∂ν.variation) ≤ M := by
    simpa only [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hW₀ _)] using
      (Weak51.FiniteWindow.displacementSq_lintegral_le_of_etvDist U ν (fun x => Real.sqrt (W x))
        (hW.sqrt.measurable) M hD (by
          simpa only [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hW₀ _)] using hU))
  refine ⟨hν,(lintegral_mono (kineticPair_spatialWeight_le κ hκ.le)).trans_lt
    (hνW.trans_lt ENNReal.ofReal_lt_top),?_⟩
  let R := 2*(1+((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ))
  let w (x : X) := (1+d x)^2
  have hw : Measurable w := by unfold w d; fun_prop
  have hMoment : ∀ᶠ T : ℝ in atTop,
      (∫⁻ x, ENNReal.ofReal (w x)^2 ∂(U T - ν).variation) ≤ ENNReal.ofReal R*(M+M) := by
    filter_upwards [hU] with T hTU
    have hb (x : X) : ENNReal.ofReal (w x)^2 ≤ ENNReal.ofReal R * ENNReal.ofReal (W x) := by
      rw [← ENNReal.ofReal_pow (sq_nonneg (1+d x)), ← ENNReal.ofReal_mul (by unfold R; positivity)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [← pow_mul] using kineticPair_fourthMoment_le κ hκ x
    refine (lintegral_mono' VectorMeasure.variation_sub_le hb).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_measure]
    exact mul_le_mul' le_rfl (add_le_add hTU hνW)
  have hLim := packet7C3_weightedVariation_tendsto_of_secondMoment
    (fun T => (U T - ν).variation) w hw (fun _ => sq_nonneg _) _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)) hDist hMoment
  simpa only [kineticPair_planarWeight, referenceUV_steinerEdgeWeight, dist_zero_right,
    mul_zero, zero_mul, Real.exp_zero, mul_one, w, d] using hLim

end TiltedIsing.Impl.Reference.Packet7R1
