-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedTupleBound
import Mathlib.Tactic

/-! # The length reserve on the selected lines of a plane correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann MeasureTheory Lozenge
open scoped ENNReal

private theorem planeVertexCorrectionLength_nonneg
    {q k : ℕ} (z : Fin (q+q) → JetLeg × Pt) (h : ContractionHistory q k) :
    0 ≤ vacuumPlanarContractionLength (fun b w =>
      firstIntegrationLatticeLength ((z (Fin.castAdd q b)).2 - (z (Fin.natAdd q w)).2)) h :=
  vacuumPlanarContractionLength_nonneg _ _ (fun _ _ => momentumNorm_nonneg _)

/-- The reserved weight of a correction tree is carried by its original
selected contraction entries and the chosen child lengths. The correction
residual determinant always evaluates the original covariance. This includes
the self case, where the selected length is zero. -/
theorem physicalT3PlaneVertexFactor_lengthWeight_le
    {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)}
    {w : SourceWord} {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (v : PhysicalT3ProductionVertex a w S)
    (L : Fin (r+1) → ℝ) (hL : ∀ i, 0 ≤ L i) {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    let z := v.2.2.1.val
    let t := v.2.2.2.1.val
    let h := v.2.2.2.2.val
    let C := jetKernelOneStepCovariance g z
    let d : Matrix (Fin q) (Fin q) ℝ := fun b w =>
      firstIntegrationLatticeLength ((z (Fin.castAdd q b)).2 - (z (Fin.natAdd q w)).2)
    let Cw : Matrix (Fin q) (Fin q) ℂ := fun b w =>
      (Real.exp (c * Real.sqrt (s * d b w)) : ℂ) * C b w
    let residual := ‖∫ u in Set.Icc (fun _ : t => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix t a.blackVertex a.whiteVertex C u h).det‖
    Real.exp (c * Real.sqrt (s * ((∑ i, L i) + vacuumPlanarContractionLength d h))) *
      ‖physicalT3PlaneVertexFactor g v‖ ≤
      (∏ i, Real.exp (c * Real.sqrt (s * L i))) *
        (‖physicalT3CutoffVertexFactor w v.1 v.2.1 * jetKernelOneStepDatumNormalization a‖ *
          (‖contractionCovarianceProduct Cw h‖ * residual *
            renormalizedExternalExtractionCost n)) := by
  intro z t h C d Cw residual
  let D := vacuumPlanarContractionLength d h
  let X := ∏ i, Real.exp (c * Real.sqrt (s * L i))
  let Y := Real.exp (c * Real.sqrt (s * D))
  let U := ‖physicalT3CutoffVertexFactor w v.1 v.2.1 * jetKernelOneStepDatumNormalization a‖
  let V := renormalizedExternalExtractionCost n
  have hD : 0 ≤ D := planeVertexCorrectionLength_nonneg z h
  have hsum := vacuumPlanar_sqrt_sum_le Finset.univ (fun i => s * L i)
    (fun i => mul_nonneg hs (hL i))
  rw [← Finset.mul_sum] at hsum
  have he : Real.exp (c * Real.sqrt (s * ((∑ i, L i) + D))) ≤ X * Y := by
    unfold X Y
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add, mul_add s]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((vacuumPlanar_sqrt_add_le (mul_nonneg hs (Finset.sum_nonneg fun i _ => hL i))
        (mul_nonneg hs hD)).trans (add_le_add_left hsum _)) hc)
  have hC : Y * ‖contractionCovarianceProduct C h‖ ≤ ‖contractionCovarianceProduct Cw h‖ :=
    vacuumPlanar_contractionLength_weight_le_weightedProduct C d h
      (fun _ _ => momentumNorm_nonneg _) hc hs
  have hnorm : ‖physicalT3PlaneVertexFactor g v‖ =
      U * (‖contractionCovarianceProduct C h‖ * residual * V) := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    simp only [U, V, residual, physicalT3PlaneVertexFactor, renormalizedVertexBBFChannel,
      z, t, h, C, hε, norm_mul, firstTree_unitSign_norm, one_mul,
      renormalizedExternalExtractionCost]
  rw [hnorm]
  calc
    _ ≤ (X * Y) * (U * (‖contractionCovarianceProduct C h‖ * residual * V)) :=
      mul_le_mul_of_nonneg_right he (by dsimp only [U, V, residual, renormalizedExternalExtractionCost]; positivity)
    _ = X * (U * ((Y * ‖contractionCovarianceProduct C h‖) * residual * V)) := by ring
    _ ≤ _ := by
      change _ ≤ X * (U * (‖contractionCovarianceProduct Cw h‖ * residual * V))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _)) (by dsimp only [X]; positivity)

/-- The length of the selected correction lines in the original compatible
history of this vertex. -/
@[expose] noncomputable def physicalT3PlaneVertexSelectedLength
    {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)}
    {w : SourceWord} {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a w S) : ℝ :=
  let z := v.2.2.1.val
  let h := v.2.2.2.2.val
  vacuumPlanarContractionLength (fun b w =>
    firstIntegrationLatticeLength ((z (Fin.castAdd q b)).2 - (z (Fin.natAdd q w)).2)) h

/-- The absolute correction factor with a reserve in its selected
entries. The residual integral and both factorials stay on this vertex. -/
@[expose] noncomputable def physicalT3PlaneVertexReservedMass
    {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)}
    {w : SourceWord} {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (v : PhysicalT3ProductionVertex a w S)
    (s c : ℝ) : ℝ :=
  let z := v.2.2.1.val
  let t := v.2.2.2.1.val
  let h := v.2.2.2.2.val
  let C := jetKernelOneStepCovariance g z
  let Cw : Matrix (Fin q) (Fin q) ℂ := fun b w =>
    let d := firstIntegrationLatticeLength ((z (Fin.castAdd q b)).2 - (z (Fin.natAdd q w)).2)
    (Real.exp (c * Real.sqrt (s * d)) : ℂ) * C b w
  let residual := ‖∫ u in Set.Icc (fun _ : t => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix t a.blackVertex a.whiteVertex C u h).det‖
  ‖physicalT3CutoffVertexFactor w v.1 v.2.1 * jetKernelOneStepDatumNormalization a‖ *
    (‖contractionCovarianceProduct Cw h‖ * residual * renormalizedExternalExtractionCost n)

/-- Distribute a total-length reserve on the literal nested correction rows
before comparing or summing across any of their signed histories. The
child lengths may depend on their individual histories. The test cap is
on the complete sample family of a single correction row. -/
theorem physicalT3PlaneVertexRows_lengthWeightedMass_le_of_testMass
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)) (w : SourceWord)
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (R : Fin (r+1) → PhysicalT3PlaneCoefficientRows) (b : Fin n → JetLeg) (y : Fin n → Pt)
    {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (U : Type*) :
    let rows := physicalT3PlaneVertexRows a w S mask g R b y
    let child (v : PhysicalT3ProductionVertex a w S) (i : Fin (r+1)) :=
      physicalT3PlaneVertexChild mask R b y v i
    ∀ (L : ∀ v i, (child v i).Index → ℝ)
      (test : rows.Index → U → ℂ) (M : PhysicalT3ProductionVertex a w S → ℝ≥0∞),
      (∀ v i h, 0 ≤ L v i h) →
      (∀ (j : rows.Index), (∑' u, ‖test j u‖ₑ) ≤ M j.1) →
      (∑ j ∈ @Finset.univ rows.Index rows.finite,
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
          ((∑ i, L j.1 i (j.2 i)) + physicalT3PlaneVertexSelectedLength j.1)))) *
          ‖rows.amplitude j‖ₑ * (∑' u, ‖test j u‖ₑ)) ≤
      ∑ v : PhysicalT3ProductionVertex a w S,
        ENNReal.ofReal (physicalT3PlaneVertexReservedMass g v s c) * M v *
          ∏ i, ∑ h ∈ @Finset.univ (child v i).Index (child v i).finite,
            ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L v i h))) *
              ‖(child v i).amplitude h‖ₑ := by
  intro rows child L test M hL hTest
  let childFinite (v : PhysicalT3ProductionVertex a w S) (i : Fin (r+1)) :
      Fintype (child v i).Index := (child v i).finite
  let I := Σ v : PhysicalT3ProductionVertex a w S, (i : Fin (r+1)) → (child v i).Index
  let entry (j : I) := physicalT3PlaneVertexFactor g j.1 *
    ∏ i, (child j.1 i).amplitude (j.2 i)
  let W (j : I) := Real.exp (c * Real.sqrt (s *
    ((∑ i, L j.1 i (j.2 i)) + physicalT3PlaneVertexSelectedLength j.1)))
  let F v := ENNReal.ofReal (physicalT3PlaneVertexReservedMass g v s c) * M v
  let B (v : PhysicalT3ProductionVertex a w S) (i : Fin (r+1)) (j : (child v i).Index) :=
    ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L v i j))) * ‖(child v i).amplitude j‖ₑ
  change (∑ j ∈ @Finset.univ I rows.finite, ENNReal.ofReal (W j) *
    ‖entry j‖ₑ * (∑' u, ‖test j u‖ₑ)) ≤ _
  rw [show @Finset.univ I rows.finite = (Finset.univ : Finset I) from
    congrArg (@Finset.univ I) (Subsingleton.elim _ _), Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro v _
  calc
    _ ≤ ∑ z : (i : Fin (r+1)) → (child v i).Index, F v * ∏ i, B v i (z i) := by
      apply Finset.sum_le_sum
      intro z _
      let j : I := ⟨v,z⟩
      have hWeight := ENNReal.ofReal_le_ofReal
        (physicalT3PlaneVertexFactor_lengthWeight_le g v (fun i => L v i (z i)) (fun i => hL v i _) hs hc)
      change ENNReal.ofReal (W j * ‖physicalT3PlaneVertexFactor g v‖) ≤
        ENNReal.ofReal ((∏ i, Real.exp (c * Real.sqrt (s * L v i (z i)))) *
          physicalT3PlaneVertexReservedMass g v s c) at hWeight
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul
        (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ofReal_norm] at hWeight
      let G := ‖physicalT3PlaneVertexFactor g v‖ₑ
      let T := ∏ i, ‖(child v i).amplitude (z i)‖ₑ
      have he : ‖entry j‖ₑ = G * T := by
        simp only [entry, G, T, j, ← ofReal_norm]
        rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      change ENNReal.ofReal (W j) * ‖entry j‖ₑ * (∑' u, ‖test j u‖ₑ) ≤ _
      rw [he, ← mul_assoc]
      refine (mul_le_mul' (mul_le_mul' hWeight le_rfl) (hTest j)).trans_eq ?_
      simp only [T, F, B, Finset.prod_mul_distrib]
      ac_rfl
    _ = _ := by rw [← Finset.mul_sum, Fintype.prod_sum]

end TiltedIsing.Impl.RG.Packet3
