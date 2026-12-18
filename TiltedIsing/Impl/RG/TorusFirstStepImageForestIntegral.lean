-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageForestClosing
public import TiltedIsing.Impl.RG.TorusFirstStepImageClosingIntegral
import TiltedIsing.Impl.RG.ForestFormulaContinuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # The two closed sums of the interpolated fast determinant integral -/

public section
open MeasureTheory
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Continuous matrix paths give a measurable integrated cofactor. -/
theorem torusFirstStep_integratedCofactor_measurable {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {k : ℕ}
    (μ : Measure X) (M N : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hM : Continuous M) (hN : Continuous N) (i j : Fin (k + 1)) :
    AEStronglyMeasurable (fun x => torusFirstStepIntegratedCofactor (M x) (N x) i j) μ := by
  let A (p : X × ℝ) :=
    (((M p.1) + (p.2 : ℂ) • (N p.1 - M p.1)).submatrix i.succAbove j.succAbove).det
  have hA : Continuous A := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
    have hfst : Continuous (Prod.fst : X × ℝ → X) := continuous_fst
    have hM' := hM.comp hfst
    have hN' := hN.comp hfst
    have hval (a b : Fin (k + 1)) : Continuous fun p : X × ℝ => M p.1 a b :=
      (continuous_apply b).comp ((continuous_apply a).comp hM')
    have hval' (a b : Fin (k + 1)) : Continuous fun p : X × ℝ => N p.1 a b :=
      (continuous_apply b).comp ((continuous_apply a).comp hN')
    exact (hval _ _).add ((Complex.continuous_ofReal.comp continuous_snd).mul
      ((hval' _ _).sub (hval _ _)))
  have h := hA.aestronglyMeasurable.integral_prod_right'
    (μ := μ) (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
  simpa only [torusFirstStepIntegratedCofactor, intervalIntegral.integral_of_le zero_le_one, A]
    using h.const_mul ((-1 : ℂ) ^ (i.val + j.val))

private theorem forestMinor_envelope_summable
    {Γ : AddSubgroup HexCoord} {q : ℕ} (a R : ℝ) (hR : 0 ≤ R)
    (x z : Fin (q + 1) → HexCoord) (f : HexCoord → ℂ)
    (hrow : Summable (fun p => firstIntegrationSpatialWeight a p * ‖f p‖)) :
    let pos (p : (Fin (q + 1) × Fin (q + 1)) × Γ) := x p.1.2 - z p.1.1 + p.2.val
    let A (p : (Fin (q + 1) × Fin (q + 1)) × Γ) :=
      R ^ (2 * q) * (firstIntegrationSpatialWeight a (pos p) * ‖f (pos p)‖)
    let bound : TorusFirstStepMinorImageIndex Γ (q + 1) → ℝ :=
      Sum.elim (fun _ => R ^ (2 * (q + 1))) A
    Summable bound := by
  intro pos A bound
  have hinj (ij : Fin (q + 1) × Fin (q + 1)) :
      Function.Injective (fun γ : Γ => pos (ij, γ)) := by
    intro γ δ h
    apply Subtype.ext
    change (x ij.2 - z ij.1) + γ.val = (x ij.2 - z ij.1) + δ.val at h
    exact add_left_cancel h
  have hA (ij : Fin (q + 1) × Fin (q + 1)) : Summable (fun p : Γ => A (ij, p)) := by
    change Summable (fun p : Γ => R ^ (2 * q) *
      (firstIntegrationSpatialWeight a (pos (ij, p)) * ‖f (pos (ij, p))‖))
    exact (hrow.comp_injective (hinj ij)).mul_left (R ^ (2 * q))
  have hnonneg (p : (Fin (q + 1) × Fin (q + 1)) × Γ) : 0 ≤ A p :=
    mul_nonneg (pow_nonneg hR _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hfin : Summable (fun ij : Fin (q + 1) × Fin (q + 1) => ∑' p : Γ, A (ij, p)) :=
    Summable.of_finite
  have hAs : Summable A := (summable_prod_of_nonneg hnonneg).2 ⟨hA, hfin⟩
  exact Summable.sum bound Summable.of_finite hAs

set_option backward.isDefEq.respectTransparency false in
/-- The two signed closing rules continue to hold after integrating
the actual forest-interpolated planar and torus fast determinants.
The same signed summands and their common weighted absolute envelope
can be used on the interpolation cube, which has volume one. -/
theorem torusFirstStep_forestMinor_commonImage_integral (D : TorusFirstStepCutoff) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (q : ℕ)
      (x z : Fin (q + 1) → HexCoord) {V X : Type} [Fintype V]
      [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
      (G : SimpleGraph V) (_hG : G.IsAcyclic)
      (s : X → Sym2 V → ℝ) (_hs : Continuous s)
      (b w : Fin (q + 1) → V) (μ : Measure X) [IsProbabilityMeasure μ],
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let f := firstIntegrationFastKernel D.cutoff
    let α (t : X) (i j : Fin (q + 1)) : ℂ := forestInterpolation G (s t) (b i) (w j)
    let M (t : X) := Matrix.of (fun i j => f (x j - z i) * α t i j)
    let N (t : X) := Matrix.of (fun i j =>
      torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i) * α t i j)
    let weight : TorusFirstStepMinorImageIndex Γ (q + 1) → ℝ :=
      Sum.elim (fun _ => 1) (fun p => firstIntegrationSpatialWeight a (x p.1.2 - z p.1.1 + p.2.val))
    let signed (t : X) : TorusFirstStepMinorImageIndex Γ (q + 1) → ℂ :=
      Sum.elim (fun _ => (M t).det) (fun p =>
        torusFirstStepIntegratedCofactor (M t) (N t) p.1.1 p.1.2 *
          (if p.2 = 0 then 0 else τ p.2.val * f (x p.1.2 - z p.1.1 + p.2.val) * α t p.1.1 p.1.2))
    let integrated i := ∫ t, signed t i ∂μ
    HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0
      then integrated i else 0) (∫ t, (N t).det ∂μ) ∧
    HasSum (fun i => if torusFirstStepMinorClosing i = 0 then integrated i else 0)
      (∫ t, (M t).det ∂μ) ∧
    Summable (fun i => weight i * ‖integrated i‖) := by
  obtain ⟨a, R, ha, hR, hrow, hf⟩ := torusFirstStep_forestMinor_commonImage D
  refine ⟨a, R, ha, hR, ?_⟩
  intro T y q x z V X _ _ _ _ G hG s hs b w μ _ Γ τ f α M N weight signed integrated
  let I := TorusFirstStepMinorImageIndex Γ (q + 1)
  let pos (p : (Fin (q + 1) × Fin (q + 1)) × Γ) := x p.1.2 - z p.1.1 + p.2.val
  let A (p : (Fin (q + 1) × Fin (q + 1)) × Γ) :=
    R ^ (2 * q) * (firstIntegrationSpatialWeight a (pos p) * ‖f (pos p)‖)
  let bound : I → ℝ := Sum.elim (fun _ => R ^ (2 * (q + 1))) A
  have hbound : Summable bound := forestMinor_envelope_summable (Γ := Γ) a R hR.le x z f hrow
  have hα i j : Continuous (fun t => α t i j) :=
    Complex.continuous_ofReal.comp ((continuous_forestInterpolation hG (b i) (w j)).comp hs)
  have hMs : Continuous M := continuous_matrix fun i j => continuous_const.mul (hα i j)
  have hNs : Continuous N := continuous_matrix fun i j => continuous_const.mul (hα i j)
  have hmeas (i : I) : AEStronglyMeasurable (fun t => signed t i) μ := by
    rcases i with u | ⟨⟨i,j⟩,γ⟩
    · exact hMs.matrix_det.aestronglyMeasurable
    · by_cases h : γ = 0
      · simpa only [signed, Sum.elim_inr, h, ite_true, mul_zero] using
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : X => (0 : ℂ)) μ)
      · have hm := (torusFirstStep_integratedCofactor_measurable μ M N hMs hNs i j).mul
          ((continuous_const (y := τ γ.val * f (x j - z i + γ.val))).mul (hα i j)).aestronglyMeasurable
        apply hm.congr
        filter_upwards [] with t
        simp only [signed, Sum.elim_inr, h, ite_false, Pi.mul_apply]
  have hweight (i : I) : 1 ≤ weight i := by
    rcases i with u | p
    · exact le_rfl
    · exact Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hdom (i : I) : ∀ᵐ t ∂μ, weight i * ‖signed t i‖ ≤ bound i :=
    Filter.Eventually.of_forall fun t => by
      rcases i with u | ⟨⟨i,j⟩,γ⟩
      · simpa only [weight, signed, bound, Sum.elim_inl, one_mul] using
          (hf T y q x z G (s t) b w).2.2.2.2 (.inl u)
      · simpa only [weight, signed, bound, Sum.elim_inr, A, pos, mul_assoc] using
          (hf T y q x z G (s t) b w).2.2.2.2 (.inr ((i, j), γ))
  let torusClosed (i : I) : Prop := (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0
  let bulkClosed (i : I) : Prop := torusFirstStepMinorClosing i = 0
  have hts : ∀ᵐ t ∂μ, HasSum (fun i : I => @ite ℂ (torusClosed i) (Classical.propDecidable _) (signed t i) 0) (N t).det :=
    Filter.Eventually.of_forall fun t => by
      convert (hf T y q x z G (s t) b w).1 using 1
      all_goals
        funext i
        by_cases hi : (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 <;>
          simp only [torusClosed, hi, ite_true, ite_false, signed, M, N, α, Γ, τ, f]
  have hps : ∀ᵐ t ∂μ, HasSum
      (fun i : I => @ite ℂ (bulkClosed i) (Classical.propDecidable _) (signed t i) 0) (M t).det :=
    Filter.Eventually.of_forall fun t => by
      convert (hf T y q x z G (s t) b w).2.1 using 1
      all_goals
        funext i
        by_cases hi : torusFirstStepMinorClosing i = 0 <;>
          simp only [bulkClosed, hi, ite_true, ite_false, signed, M, N, α, Γ, τ, f]
  have ht := torusFirstStep_closingImage_hasSum_integral μ torusClosed
    (fun i t => signed t i) (fun t => (N t).det) bound weight hweight hmeas hdom hbound hts
  have hp := torusFirstStep_closingImage_hasSum_integral μ bulkClosed
    (fun i t => signed t i) (fun t => (M t).det) bound weight hweight hmeas hdom hbound hps
  refine ⟨?_, ?_, ht.2.1⟩
  · convert ht.1 using 1
    funext i
    by_cases h : (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 <;>
      simp only [torusClosed, h, ite_true, ite_false, integrated]
  · convert hp.1 using 1
    funext i
    by_cases h : torusFirstStepMinorClosing i = 0 <;>
      simp only [bulkClosed, h, ite_true, ite_false, integrated]

end TiltedIsing.Impl.RG
