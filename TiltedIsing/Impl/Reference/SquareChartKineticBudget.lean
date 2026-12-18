-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartKineticMesh
public import TiltedIsing.Impl.Reference.LabelledNorm
import all TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticJet
import Mathlib.Tactic

/-! # Square-chart kinetic mesh error in the pretrim weight -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

private theorem scaledWrappedDisplacement_pow_le
    (T κ r : ℝ) (n : ℕ) (hn : n ≤ 2) [Fact (0 < T)] [Fact (0 < r*T)]
    (hr : 0 < r) (hκ : 0 ≤ κ) (x : Quad) :
    let d := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    ENNReal.ofReal (‖d‖^n) ≤ ENNReal.ofReal (1 / r^n) *
      referenceUV_torusSteinerWeight (r*T) κ (r • x) := by
  intro d
  let y := x (.inl 1) - x (.inl 0)
  let q := referenceUV_toSquareTorus T y
  let D := r * ‖q‖
  have hD : 0 ≤ D := mul_nonneg hr.le (norm_nonneg _)
  have hd : ‖d‖ = ‖q‖ := referenceUV_squareCellLift_norm T Fact.out _
  have hScale : ‖referenceUV_toSquareTorus (r*T) (r • y)‖ = D := by
    simp only [D, referenceUV_toSquareTorus, Prod.norm_def, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, AddCircle.norm_coe_mul, abs_of_pos hr, mul_max_of_nonneg _ _ hr.le, q]
  have hsub (a b : ℝ × ℝ) :
      referenceUV_toSquareTorus (r*T) a - referenceUV_toSquareTorus (r*T) b =
        referenceUV_toSquareTorus (r*T) (a-b) :=
    Prod.ext (AddCircle.coe_sub (r*T) a.1 b.1).symm (AddCircle.coe_sub (r*T) a.2 b.2).symm
  have hEdge : ENNReal.ofReal ((1+D)^2 * Real.exp (2*κ*Real.sqrt D)) ≤
      referenceUV_torusSteinerWeight (r*T) κ (r • x) := by
    have hDist : dist (referenceUV_toSquareTorus (r*T) (r • x (.inl 1)))
        (referenceUV_toSquareTorus (r*T) (r • x (.inl 0))) = D := by
      rw [dist_eq_norm, hsub, ← smul_sub]
      exact hScale
    rw [← hDist]
    exact edgeWeight_le_torusSteiner (r*T) κ hκ (r • x) (.inl 1) (.inl 0)
  refine le_trans ?_ (mul_le_mul' le_rfl hEdge)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hPoly : D^n ≤ (1+D)^2 * Real.exp (2*κ*Real.sqrt D) :=
    ((pow_le_pow_left₀ hD (by linarith : D ≤ 1+D) n).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+D) hn)).trans
        (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by positivity)))
  calc
    ‖d‖^n = (1 / r^n) * D^n := by
      rw [hd]
      dsimp [D]
      rw [mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hPoly (by positivity)

/-- The first moment of the wrapped relative displacement is paid by
the incoming spatial weight at fixed radius and exponent. -/
theorem nativeSquareWrappedDisplacement_mass_le
    (T κ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hr : 0 < r) (hκ : 0 ≤ κ) (μ : VectorMeasure Quad ℂ) :
    let ν := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    (∫⁻ x, ENNReal.ofReal (‖x (.inl 1) - x (.inl 0)‖) ∂ν.variation) ≤
      ENNReal.ofReal (1 / r) *
        ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
  intro ν
  let wrap := referenceUV_wrapReanchor T (.inl 0 : Fin 2 ⊕ Fin 0)
  have hsep : Measurable (fun x : Quad => ENNReal.ofReal (‖x (.inl 1) - x (.inl 0)‖)) :=
    ((measurable_pi_apply (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 0)).sub
      (measurable_pi_apply (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 0))).norm.ennreal_ofReal
  have hVar : ν.variation ≤ μ.variation.map wrap :=
    referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) μ
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖x (.inl 1) - x (.inl 0)‖) ∂(μ.variation.map wrap) :=
      lintegral_mono' hVar le_rfl
    _ ≤ _ := ?_
  rw [lintegral_map hsep (referenceUV_wrapReanchor_measurable T _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have hp : wrap x (.inl 0) = 0 := by
    change referenceUV_squareCellLift T
      (referenceUV_toSquareTorus T (x (.inl 0) - x (.inl 0))) = 0
    rw [sub_self]
    exact referenceUV_squareCellLift_zero T
  change ENNReal.ofReal (‖wrap x (.inl 1) - wrap x (.inl 0)‖) ≤ _
  rw [hp, sub_zero]
  simpa only [pow_one] using scaledWrappedDisplacement_pow_le T κ r 1 (by decide) hr hκ x

/-- The pretrim spatial weight pays the second moment in the kinetic mesh
error with a factor inverse in the dimensionless period. -/
theorem nativeSquareKineticMesh_error_le_pretrim
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    let sep (x : Quad) := x (.inl 1) - x (.inl 0)
    let ν := (referenceUV_wrappedCoefficientReanchor T (.inl 0) μ).map sep
    ‖twoPointFourierMeshTwo T (μ.map sep) - twoPointFourierFirstMomentTwo ν‖ₑ ≤
      ENNReal.ofReal (3 * Real.pi / (T * r * ρ^2)) *
        ordinaryJetMass T κ ρ (r/2) r (fun _ => []) μ := by
  intro sep ν
  have hT : 0 < T := Fact.out
  let wrap := referenceUV_wrapReanchor T (.inl 0 : Fin 2 ⊕ Fin 0)
  have hsep : Measurable sep := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hwrap : Measurable wrap := referenceUV_wrapReanchor_measurable T _
  have hvar : ν.variation ≤ μ.variation.map (sep ∘ wrap) := by
    refine VectorMeasure.variation_map_le.trans ?_
    rw [← Measure.map_map hsep hwrap]
    exact Measure.map_mono (referenceUV_wrappedCoefficientReanchor_variation_le T _ μ) hsep
  have hmoment :
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂ν.variation) ≤
        ENNReal.ofReal (1 / r^2) *
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂(μ.variation.map (sep ∘ wrap)) :=
        lintegral_mono' hvar le_rfl
      _ ≤ _ := by
        have hf : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal (‖x‖^2)) :=
          (continuous_norm.pow 2).measurable.ennreal_ofReal
        rw [lintegral_map hf (hsep.comp hwrap),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro x
        have hp : wrap x (.inl 0) = 0 := by
          change referenceUV_squareCellLift T
            (referenceUV_toSquareTorus T (x (.inl 0) - x (.inl 0))) = 0
          rw [sub_self]
          exact referenceUV_squareCellLift_zero T
        change ENNReal.ofReal (‖wrap x (.inl 1) - wrap x (.inl 0)‖^2) ≤ _
        rw [hp, sub_zero]
        exact scaledWrappedDisplacement_pow_le T κ r 2 le_rfl hr hκ x
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_nativeSquareKineticMesh_sub_wrappedSlope_le T μ)).trans ?_
  change ENNReal.ofReal ((6 * Real.pi / T) * ∫ x, ‖x‖^2 ∂ν.variation) ≤ _
  rw [ENNReal.ofReal_mul (by positivity)]
  have hIntegral : ENNReal.ofReal (∫ x, ‖x‖^2 ∂ν.variation) ≤
      ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂ν.variation := by
    rw [← Real.enorm_eq_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    calc
      _ ≤ ∫⁻ x, ‖‖x‖^2‖ₑ ∂ν.variation := enorm_integral_le_lintegral_enorm _
      _ = _ := lintegral_congr fun x => Real.enorm_eq_ofReal (sq_nonneg ‖x‖)
  refine (mul_le_mul' le_rfl (hIntegral.trans hmoment)).trans_eq ?_
  unfold ordinaryJetMass
  simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, pow_zero, mul_one,
    Real.sq_sqrt (half_pos hr).le]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  norm_num

/-- The mesh errors are absolutely summable over the whole bare quadratic
family whenever its pretrim mass is finite. -/
theorem nativeSquareKineticMesh_sum_error_le_pretrim
    {I : Type*} (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (μ : I → VectorMeasure Quad ℂ) [∀ i, IsFiniteMeasure (μ i).variation] :
    let sep (x : Quad) := x (.inl 1) - x (.inl 0)
    let ν i := (referenceUV_wrappedCoefficientReanchor T (.inl 0) (μ i)).map sep
    let pre := nativeJetFamilyMass (fun _ : I => 2) T κ ρ (r/2) r (fun _ _ => []) μ
    let err i := twoPointFourierMeshTwo T ((μ i).map sep) - twoPointFourierFirstMomentTwo (ν i)
    pre < ⊤ →
      Summable (fun i => ‖err i‖) ∧
      ‖∑' i, err i‖ₑ ≤ ENNReal.ofReal (3 * Real.pi / (T * r * ρ^2)) * pre := by
  intro sep ν pre err hpre
  have hSum : (∑' i, ‖err i‖ₑ) ≤ ENNReal.ofReal (3 * Real.pi / (T * r * ρ^2)) * pre := by
    unfold pre nativeJetFamilyMass
    simp only [nativeJetMass_zeroSources]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => nativeSquareKineticMesh_error_le_pretrim T κ ρ r hr hκ hρ (μ i)
  exact ⟨tsum_enorm_ne_top_iff_summable_norm.mp
    (hSum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpre)).ne,
    enorm_tsum_le_tsum_enorm.trans hSum⟩

end TiltedIsing.Impl.Reference.Packet7R1
