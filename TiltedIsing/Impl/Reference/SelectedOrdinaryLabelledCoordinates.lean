-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedExpansion
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import Mathlib.Tactic

/-! # Native substituted coordinates of differentiated input words -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Splitting one differentiated position probe keeps its original
fast orientation and its derivative multiplier in the slow component. -/
theorem nativeOrdinary_split_shift_occurrenceJet
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (y : ℝ × ℝ) :
    let v := nativeOrdinaryOccurrenceJet c L T a β dirs y
    (LinearMap.prod xiGen phiGen) (shiftGen v) =
      (nativeOrdinaryFastJet c L T a β dirs y, phiGen v) := by
  classical
  intro v
  let N (p : Fin (irDim c L)) : ℂ :=
    nativeOrdinaryOccurrenceJet c L T a β dirs y (phiIdx p (!β.2))
  have hv : v = ∑ p : Fin (irDim c L), N p • Pi.single (phiIdx p (!β.2)) 1 := by
    unfold v
    rw [← Equiv.sum_comp (irEquiv c L) _]
    apply Finset.sum_congr rfl
    intro p _
    let C : ℂ := if decide (p.2 = 1) = β.1 then
      ((T : ℂ)^2)⁻¹ * Complex.exp
        (referenceDensityTorusRawFourierPhase T p.1.val (if β.2 then y else -y)) *
        nativeOrdinaryJetMultiplier β.2 dirs (adaptedMode T p.1.val) else 0
    have hprod :
        (dirs.map (fun x => referenceDensityTorusRawFourierPhase T p.1.val
          (if β.2 then x else -x))).prod =
          nativeOrdinaryJetMultiplier β.2 dirs (adaptedMode T p.1.val) := rfl
    change ((if decide (p.2 = 1) = β.1 then
      ((T : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase T p.1.val
        (if β.2 then y else -y)) * (dirs.map (fun x =>
          referenceDensityTorusRawFourierPhase T p.1.val (if β.2 then x else -x))).prod
      else 0) : ℂ) • _ = _
    rw [hprod]
    change C • ((if β.2 then -a⁻¹ else a⁻¹) •
      Pi.single (phiIdx (irEquiv c L p) (!β.2)) 1) =
      N (irEquiv c L p) • Pi.single (phiIdx (irEquiv c L p) (!β.2)) 1
    rw [smul_smul]
    congr 1
    simp only [N, nativeOrdinaryOccurrenceJet_apply_mode, wardRetainedPositionProbe_apply,
      Equiv.symm_apply_apply, C]
    split_ifs <;> ring
  rw [hv, map_sum, map_sum, map_sum]
  apply Prod.ext
  · simp only [Finset.sum_apply, map_smul, split_shift_phiIdx, Prod.fst_sum,
      Prod.smul_fst]
    cases hc : β.2
    · simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        nativeOrdinaryFastJet, N]
    · simp only [hc, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        nativeOrdinaryFastJet, N]
  · simp only [map_smul, split_shift_phiIdx, Prod.snd_sum, Prod.smul_snd]

/-- Every tested coordinate of the substituted labelled cumulant expands
over the placements of its distinct external labels. Each retained
probe keeps the derivative list of its own input occurrence. -/
theorem nativeOrdinaryJet_coordCumulant_eq_uniquePlacements
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (u : Finset (Fin (2 * irDim c L)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let m := irDim c L
    let ι := u.orderEmbOfFin rfl
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let V (i : Fin b) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let read := (monomialBasis m).coord u
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin u.card) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    read (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i)))) =
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin u.card)) // referenceUV_hasUniquePlacementLabels k},
        (∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V i l) (ι q))) *
          read (gaussianCovarianceJointCumulant C
            (fun i => nativeOrdinaryPlacedJetWord c L T a β dirs k.val e i (y i))) := by
  classical
  intro m ι e V X read
  let G := GeneratorSpace m
  let P : G →ₗ[ℂ] G := (Pi.basisFun ℂ (Fin (2*m))).constr ℂ fun l =>
    if l ∈ u then Pi.basisFun ℂ (Fin (2*m)) l else 0
  have hP (v : G) : P v = ∑ q : Fin u.card, v (ι q) • e q := by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin (2*m))).sum_repr v]
    simp only [map_sum, map_smul, Pi.basisFun_repr, P,
      Module.Basis.constr_basis, smul_ite, smul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort u]
    let I := (u.orderIsoOfFin rfl).toEquiv
    exact Fintype.sum_equiv I.symm _ _ fun l => by
      change v l.val • Pi.basisFun ℂ (Fin (2*m)) l.val =
        v (ι (I.symm l)) • Pi.basisFun ℂ (Fin (2*m)) (ι (I.symm l))
      rw [show ι (I.symm l) = l.val from congrArg Subtype.val (I.apply_symm_apply l)]
  have hread (A : Algebra m) : read (ExteriorAlgebra.map P A) = read A := by
    have hp (l : Fin (2*m)) :
        P (Pi.basisFun ℂ (Fin (2*m)) l) = (if l ∈ u then (1 : ℂ) else 0) •
          Pi.basisFun ℂ (Fin (2*m)) l := by
      unfold P
      rw [Module.Basis.constr_basis]
      split_ifs <;> simp
    have hcoord : read ∘ₗ (ExteriorAlgebra.map P).toLinearMap = read := by
      apply (monomialBasis m).ext
      intro q
      have hq : ExteriorAlgebra.map P (monomialBasis m q) =
          (∏ l ∈ q, if l ∈ u then (1 : ℂ) else 0) • monomialBasis m q := by
        rw [monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
        simp only [Function.comp_def, ← Pi.basisFun_apply, hp]
        let E (l : Fin q.card) := Pi.basisFun ℂ (Fin (2*m)) (q.orderEmbOfFin rfl l)
        let W (l : Fin q.card) : ℂ := if q.orderEmbOfFin rfl l ∈ u then 1 else 0
        refine ((ExteriorAlgebra.ιMulti ℂ q.card).toMultilinearMap.map_smul_univ W E).trans ?_
        change _ • ExteriorAlgebra.ιMulti ℂ q.card E = _ • ExteriorAlgebra.ιMulti ℂ q.card E
        congr 1
        rw [← Finset.prod_coe_sort q]
        exact Fintype.prod_equiv (Finset.orderIsoOfFin q rfl).toEquiv _ _ fun _ => rfl
      change read (ExteriorAlgebra.map P (monomialBasis m q)) = read (monomialBasis m q)
      rw [hq, map_smul]
      by_cases hu : q = u
      · subst q
        rw [Finset.prod_eq_one (fun l hl => ite_eq_left hl), one_smul]
      · simp [read, Module.Basis.coord_apply, hu]
    exact DFunLike.congr_fun hcoord A
  let R := (LinearMap.id : G →ₗ[ℂ] G).prodMap P
  let v (i : Fin b) (l : Fin (f i)) := nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l))
  let ψ (i : Fin b) (l : Fin (f i)) (q : Fin u.card) := phiGen (V i l) (ι q)
  have hword (i : Fin b) :
      ExteriorAlgebra.map R (splitAlg (substitute (X i))) =
        ExteriorAlgebra.ιMulti ℂ (f i) (fun l => (v i l, ∑ q, ψ i l q • e q)) := by
    simp only [X, substitute, splitAlg, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext l
    change R ((LinearMap.prod xiGen phiGen) (shiftGen
      (nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))))) = _
    rw [nativeOrdinary_split_shift_occurrenceJet]
    change (v i l, P (phiGen (V i l))) = _
    rw [hP]
  rw [← hread, ← gaussianCovarianceJointCumulant_map_external C P]
  change read (gaussianCovarianceJointCumulant C
    (fun i => ExteriorAlgebra.map R (splitAlg (substitute (X i))))) = _
  simp_rw [hword]
  rw [referenceUV_shellCumulant_expand_retainedAssignments C f v e ψ, map_sum]
  simp only [map_smul, smul_eq_mul]
  let F (k : ∀ i, Fin (f i) → Option (Fin u.card)) :=
    (∏ i, ∏ l, (k i l).elim 1 (ψ i l)) *
      read (gaussianCovarianceJointCumulant C
        (fun i => nativeOrdinaryPlacedJetWord c L T a β dirs k e i (y i)))
  change (∑ k, F k) = ∑ k : {k // referenceUV_hasUniquePlacementLabels k}, F k.val
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter F]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hnot
  have hu : ¬ referenceUV_hasUniquePlacementLabels k := fun h =>
    hnot (Finset.mem_filter.mpr ⟨hk,h⟩)
  unfold referenceUV_hasUniquePlacementLabels at hu
  push Not at hu
  obtain ⟨l, hl⟩ := hu
  have hzero : read (gaussianCovarianceJointCumulant C
      (fun i => nativeOrdinaryPlacedJetWord c L T a β dirs k e i (y i))) = 0 :=
    referenceUV_shellPlacement_coord_eq_zero_of_labelCount_ne_one C f v u k l hl
  simp only [F, hzero, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
