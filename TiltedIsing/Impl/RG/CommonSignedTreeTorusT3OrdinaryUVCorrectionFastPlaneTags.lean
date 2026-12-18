-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCompositePlaneTags
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOuter
import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows
import Mathlib.Tactic

/-! # Tags on the original primitive inputs of the plane fast logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped FirstSourceGaussianBanach

/-- The fast logarithm of the source-free plane input, with an activity
for each original primitive. A primitive can appear in several ordered
slots of the same connected history. -/
@[expose] noncomputable def physicalT3PlaneFastTagLog {ι : Type*} {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (k : ℕ) (t : Option ι → ℂ) : Algebra d :=
  let Y := ∑ P : A, vacuumPlanarWindowInput loc (fun p => t (some (tag p)) * amp p) P.val
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (externalCovarianceFunctional C)
      (ExteriorAlgebra.map (LinearMap.id.prod emit) Y)) (k+1)

/-- Native fast BBF weight on an ordered primitive tuple. -/
@[expose] noncomputable def physicalT3PlaneFastHistoryWeight {n d k : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (I : Finset (Fin (2*d))) (h : PhysicalFieldBarePlanarHistory P d) : ℂ :=
  let word := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel word
  let M := C.submatrix (loc ∘ label) (loc ∘ label)
  let wave (x : HexVertex) := emit (if x.2 then whiteVector (loc x) else blackVector (loc x))
  ((k+1).factorial : ℂ)⁻¹ * (∏ i, amp (P i)) *
    torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
      (fun l => !(label l).2) id id (wave ∘ label) I h

/-- One monomial per original fast history, with the multidegree counted
on its entire ordered primitive tuple. The factors in the history are
the original BBF entry and the connected-order factorial. -/
@[expose] noncomputable def physicalT3PlaneFastTagPolynomial {ι : Type*} [DecidableEq ι]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (k : ℕ) (I : Finset (Fin (2*d))) :
    MvPolynomial (Option ι) ℂ :=
  ∑ P : Fin (k+1) → A, ∑ h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d,
    MvPolynomial.monomial (physicalT3ChildTagCount fun i => some (tag (P i).val))
      (physicalT3PlaneFastHistoryWeight C loc emit amp (Subtype.val ∘ P) I h)

/-- The fast coefficient keeps exactly the native primitive tuples
with the prescribed ordinary multidegree. -/
theorem physicalT3_planeFastTagPolynomial_coeff {ι : Type*} [DecidableEq ι]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (k : ℕ) (I : Finset (Fin (2*d)))
    (ν : Option ι →₀ ℕ) :
    (physicalT3PlaneFastTagPolynomial C loc emit A amp tag k I).coeff ν =
      ∑ P : Fin (k+1) → A, ∑ h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d,
        if (physicalT3ChildTagCount fun i => some (tag (P i).val)) = ν then
          physicalT3PlaneFastHistoryWeight C loc emit amp (Subtype.val ∘ P) I h
        else 0 := by
  classical
  rw [physicalT3PlaneFastTagPolynomial, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun h _ => MvPolynomial.coeff_monomial _ _ _

/-- Evaluating the primitive tags gives the native fast logarithm
formed from the activity-weighted input before the fast integration.
The primitive cutoff and the full finite BBF history carrier agree. -/
theorem physicalT3_planeFastTagPolynomial_eval {ι : Type*} [DecidableEq ι] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (k : ℕ) (I : Finset (Fin (2*d)))
    (t : Option ι → ℂ) :
    MvPolynomial.eval t (physicalT3PlaneFastTagPolynomial C loc emit A amp tag k I) =
      (monomialBasis d).coord I (physicalT3PlaneFastTagLog C loc emit A amp tag k t) := by
  classical
  let Y (P : A) := ExteriorAlgebra.map (LinearMap.id.prod emit)
    (vacuumPlanarWindowInput loc (fun p => t (some (tag p)) * amp p) P.val)
  have hY : ExteriorAlgebra.map (LinearMap.id.prod emit)
      (∑ P : A, vacuumPlanarWindowInput loc (fun p => t (some (tag p)) * amp p) P.val) =
      ∑ P : A, Y P := map_sum _ _ _
  simp only [physicalT3PlaneFastTagLog, hY]
  rw [← firstSourceGaussianTupleCumulant_log_coefficient (m := k+1) C]
  simp only [physicalT3PlaneFastTagPolynomial, map_sum, childTagMonomial_eval, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro P _
  have hTuple := vacuumPlanarWindow_fieldCumulant_eq_histories C loc emit
    (fun p => t (some (tag p)) * amp p) (Subtype.val ∘ P) I
  dsimp only [Y]
  simp only [Function.comp_apply] at hTuple
  rw [hTuple, tsum_fintype, Finset.prod_mul_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  unfold physicalT3PlaneFastHistoryWeight
  simp only [Function.comp_apply]
  ring

/-- The compensated ordered input for the plane correction. The zero-jet
readout preserves the native support sign and Fermi phase. The local
quadratic has its own tag and is added only after the fast logarithm. -/
@[expose] noncomputable def physicalT3TaggedPlaneFastRaw {ι : Type*} [DecidableEq ι]
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) : PhysicalT3PolynomialRaw ι := by
  classical
  exact fun w m α x => if w = [] then
    (if 2 ≤ m ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
      let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
      MvPolynomial.C (initialEndpoint_orderingSign v *
        infraredFermiPhase p (fun i => (α i).1) x) *
        (∑ k : O, ∑ I : Finset (Fin (2*d)),
          if I.image (firstTreeWindowOutput sites d) = Finset.univ.image v then
            MvPolynomial.C (initialEndpoint_orderingSign
              (initialEndpoint_windowTuple sites d I)) *
              physicalT3PlaneFastTagPolynomial C loc emit A amp tag k.val I
          else 0)
      else 0) + MvPolynomial.monomial (Finsupp.single none 1) (J.value m α x)
    else 0

/-- At every ordered raw position, the tags evaluate to the independent
fast logarithm in the usual plane units plus the tagged compensator. -/
theorem physicalT3_taggedPlaneFastRaw_eval {ι : Type*} [DecidableEq ι]
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) (t : Option ι → ℂ) :
    let read k _ I := (monomialBasis d).coord I (physicalT3PlaneFastTagLog C loc emit A amp tag k t)
    MvPolynomial.eval t (physicalT3TaggedPlaneFastRaw C loc emit A amp tag O sites J w m α x) =
      if w = [] then physicalT3PlaneOuterRaw (J.smul (t none)) sites O read w m α x else 0 := by
  classical
  intro read
  by_cases hw : w = []
  · subst w
    simp only [physicalT3TaggedPlaneFastRaw, ite_true, physicalT3PlaneOuterRaw,
      sourceRGRawAdd, coefficientRgZeroJetRaw, map_add, MvPolynomial.eval_monomial,
      Finsupp.prod_single_index, pow_one, pow_zero, JetKernel.smul]
    rw [mul_comm (J.value m α x)]
    congr 1
    by_cases hj : 2 ≤ m ∧ ∀ i, (α i).2 = JetMultiIndex.zero
    · simp only [ite_eq_left hj]
      simp only [map_mul, MvPolynomial.eval_C, map_sum,
        coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport,
        physicalT3PlaneOuterSupport]
      rw [mul_right_comm]
      congr 2
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro I _
      have himage {M : Type} (eq : DecidableEq FieldOccurrence) (v : M → FieldOccurrence)
          (S : Finset M) :
          @Finset.image _ _ eq v S = @Finset.image _ _ (Classical.decEq FieldOccurrence) v S :=
        congrArg (fun e => @Finset.image _ _ e v S) (Subsingleton.elim _ _)
      simp only [himage]
      split_ifs <;> simp [physicalT3_planeFastTagPolynomial_eval, read, mul_comm]
    · simp only [ite_eq_right hj, map_zero]
  · simp [physicalT3TaggedPlaneFastRaw, hw]

end TiltedIsing.Impl.RG.Packet3

