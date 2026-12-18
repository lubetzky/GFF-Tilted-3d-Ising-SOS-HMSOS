-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVWeightBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolution
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Weighted convolution on a general period quotient -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- The period weight is submultiplicative for nonnegative rates. -/
theorem referenceLatticePeriodWeight_add_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (x y : ℝ × ℝ) :
    referenceLatticePeriodWeight B κ (x + y) ≤
      referenceLatticePeriodWeight B κ x * referenceLatticePeriodWeight B κ y := by
  unfold referenceLatticePeriodWeight
  apply ENNReal.le_iInf_mul_iInf
    (f := fun n : ℤ × ℤ => ENNReal.ofReal ((1 + ‖-x + referenceLatticePeriodHom B n‖)^2 * Real.exp (2 * κ * Real.sqrt ‖-x + referenceLatticePeriodHom B n‖)))
    (g := fun n : ℤ × ℤ => ENNReal.ofReal ((1 + ‖-y + referenceLatticePeriodHom B n‖)^2 * Real.exp (2 * κ * Real.sqrt ‖-y + referenceLatticePeriodHom B n‖)))
    ⟨0, ENNReal.ofReal_ne_top⟩ ⟨0, ENNReal.ofReal_ne_top⟩
  intro m n
  let a := -x + referenceLatticePeriodHom B m
  let b := -y + referenceLatticePeriodHom B n
  have he : -(x+y) + referenceLatticePeriodHom B (m+n) = a+b := by
    dsimp [a, b]; rw [map_add]; abel
  refine (iInf_le _ (m+n)).trans ?_
  rw [he, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ : 1 + ‖a+b‖ ≤ (1+‖a‖)*(1+‖b‖) := by
    nlinarith [norm_add_le a b, norm_nonneg a, norm_nonneg b,
      mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have h₂ : Real.sqrt ‖a+b‖ ≤ Real.sqrt ‖a‖ + Real.sqrt ‖b‖ := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [norm_add_le a b, Real.sq_sqrt (norm_nonneg a),
      Real.sq_sqrt (norm_nonneg b),
      mul_nonneg (Real.sqrt_nonneg ‖a‖) (Real.sqrt_nonneg ‖b‖)]
  calc
    _ ≤ ((1+‖a‖)*(1+‖b‖))^2 *
        Real.exp (2*κ*(Real.sqrt ‖a‖+Real.sqrt ‖b‖)) := by gcongr
    _ = _ := by
      rw [show 2*κ*(Real.sqrt ‖a‖+Real.sqrt ‖b‖) =
        2*κ*Real.sqrt ‖a‖+2*κ*Real.sqrt ‖b‖ by ring, Real.exp_add]
      ring

/-- The quotient weight is submultiplicative. -/
theorem referenceLatticeQuotientWeight_add_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (x y : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) :
    referenceLatticeQuotientWeight B κ (x+y) ≤
      referenceLatticeQuotientWeight B κ x * referenceLatticeQuotientWeight B κ y := by
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y => exact referenceLatticePeriodWeight_add_le B κ hκ x y

/-- Convolution of complex measures on the period quotient. -/
@[expose] noncomputable def referenceLatticeScalarConvolution
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (μ ν : VectorMeasure ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) ℂ) :
    VectorMeasure ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) ℂ :=
  (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).map (fun z => z.1 + z.2)

/-- Weighted Young inequality for finite complex measures on the quotient. -/
theorem referenceLatticeScalarConvolution_weightedVariation_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν : VectorMeasure ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    (∫⁻ x, referenceLatticeQuotientWeight B κ x ∂(referenceLatticeScalarConvolution B μ ν).variation) ≤
      (∫⁻ x, referenceLatticeQuotientWeight B κ x ∂μ.variation) *
      ∫⁻ y, referenceLatticeQuotientWeight B κ y ∂ν.variation := by
  let σ := μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)
  let A (z : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) ×
      ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B)) := z.1 + z.2
  letI : IsClosed (referenceLatticePeriodSubgroup B : Set (ℝ × ℝ)) :=
    referenceLatticePeriodSubgroup_isClosed B hB
  have hA : Measurable A := measurable_fst.add measurable_snd
  have hw := referenceLatticeQuotientWeight_measurable B κ
  have hσ : σ.variation ≤ μ.variation.prod ν.variation := by
    simpa only [ContinuousLinearMap.opENorm_mul, one_smul] using
      (VectorMeasure.variation_prod_le (μ := μ) (ν := ν) (B := ContinuousLinearMap.mul ℝ ℂ))
  change (∫⁻ x, referenceLatticeQuotientWeight B κ x ∂(σ.map A).variation) ≤ _
  calc
    _ ≤ ∫⁻ x, referenceLatticeQuotientWeight B κ x ∂σ.variation.map A :=
      lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ z, referenceLatticeQuotientWeight B κ (A z) ∂σ.variation := lintegral_map hw hA
    _ ≤ ∫⁻ z, referenceLatticeQuotientWeight B κ z.1 *
        referenceLatticeQuotientWeight B κ z.2 ∂(μ.variation.prod ν.variation) := by
      apply lintegral_mono' hσ
      intro z
      exact referenceLatticeQuotientWeight_add_le B κ hκ z.1 z.2
    _ = _ := lintegral_prod_mul hw.aemeasurable hw.aemeasurable

/-- A weighted shell-pair mass bound in the large-mesh regime, uniform
on compact nonsingular shape families. -/
theorem referenceLatticeTorusShellPair_compact_weighted_mass_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ κ a C : ℝ, 0 < κ ∧ 0 < a ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ h j : ℤ, 0 ≤ h → 1 ≤ (2 : ℝ)^j * (t * a) → ∀ ω ν : Bool,
      (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) h ω x) *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) j ν x)
        ∂referenceLatticePeriodQuotientMeasure (t • B) hB) ≤
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-h)) := by
  obtain ⟨κ, E, hκ, hE, hmass⟩ := referenceLatticeTorusShell_quotient_weighted_mass_bound χ
  obtain ⟨a, D, ha, hD, hpoint⟩ :=
    referenceLattice_compact_dilated_shell_large_mesh_all_positions_bound χ K hK hdet
  refine ⟨κ, a, E*D, hκ, ha, by positivity, ?_⟩
  intro B hBK t ht hB h j hh hj ω ν
  letI : IsClosed (referenceLatticePeriodSubgroup (t • B) : Set (ℝ × ℝ)) :=
    referenceLatticePeriodSubgroup_isClosed (t • B) hB
  have hgp (x) : ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) j ν x) ≤
      ENNReal.ofReal (D * (2 : ℝ)^j) := by
    apply ENNReal.ofReal_le_ofReal
    refine Quotient.inductionOn x ?_
    intro y
    rw [referenceLatticeTorusShellMagnitude_mk]
    exact hpoint B hBK t ht j hj ν y
  calc
    _ ≤ (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) h ω x)
        ∂referenceLatticePeriodQuotientMeasure (t • B) hB) *
        ENNReal.ofReal (D * (2 : ℝ)^j) := by
      rw [← lintegral_mul_const]
      · exact lintegral_mono fun x => mul_le_mul le_rfl (hgp x) (by positivity) (by positivity)
      · exact (referenceLatticeQuotientWeight_measurable (t • B) κ).mul
          (referenceLatticeTorusShellMagnitude_continuous χ (t • B) hB h ω).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (E * (2 : ℝ)^(-h)) * ENNReal.ofReal (D * (2 : ℝ)^j) :=
      mul_le_mul (hmass (t • B) hB h hh ω) le_rfl (by positivity) (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end TiltedIsing.Impl.RG
