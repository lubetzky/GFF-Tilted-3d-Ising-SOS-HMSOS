-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredWordReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementSupport
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import all TiltedIsing.Impl.Reference.SelectedCenteredPairIntegral
import TiltedIsing.Impl.RG.ReferenceUVTorusShellRetainedSlots
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import Mathlib.Tactic

/-! # Signed finite receiving placements in every retained coordinate -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At any outgoing exterior coordinate the native substitution and
connected cumulant give precisely the placements of its retained labels.
Each label retains its own phase, and the other slots are contracted
with the original covariance. The identity also applies when the
tuple contains the explicit bilinear source block (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCentered_coordCumulant_eq_uniquePlacements
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (u : Finset (Fin (2 * irDim c L)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let m := irDim c L
    let ι := u.orderEmbOfFin rfl
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let V (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let read := (monomialBasis m).coord u
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin u.card) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    read (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i)))) =
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin u.card)) // referenceUV_hasUniquePlacementLabels k},
        (∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V i l) (ι q))) *
          read (gaussianCovarianceJointCumulant C
            (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i))) := by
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
  let v (i : Fin b) (l : Fin (f i)) := nativeCenteredFastProbe c L T a (β i l) (y i (.inl l))
  let ψ (i : Fin b) (l : Fin (f i)) (q : Fin u.card) := phiGen (V i l) (ι q)
  have hword (i : Fin b) :
      ExteriorAlgebra.map R (splitAlg (substitute (X i))) =
        ExteriorAlgebra.ιMulti ℂ (f i) (fun l => (v i l, ∑ q, ψ i l q • e q)) := by
    simp only [X, substitute, splitAlg, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext l
    change R ((LinearMap.prod xiGen phiGen) (shiftGen
      (packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))))) = _
    rw [nativeCentered_split_shift_retainedProbe]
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
        (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)))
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
      (fun i => nativeCenteredPlacedWord c L T a β k e i (y i))) = 0 :=
    referenceUV_shellPlacement_coord_eq_zero_of_labelCount_ne_one C f v u k l hl
  simp only [F, hzero, mul_zero]

/-- Integrating the finite degree coordinate preserves the same signed
placement expansion with the actual restored incoming coefficients.
The outgoing phases remain inside their own placement integral. -/
theorem nativeCentered_coordWordIntegral_eq_uniquePlacementIntegrals
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (u : Finset (Fin (2 * irDim c L)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let m := irDim c L
    let ι := u.orderEmbOfFin rfl
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let V (y : Y) (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let read := (monomialBasis m).coord u
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin u.card) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    (∫ᵛ y, read (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (X y i)))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin u.card)) // referenceUV_hasUniquePlacementLabels k},
        ∫ᵛ y, (∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V y i l) (ι q))) *
          read (gaussianCovarianceJointCumulant C
            (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i)))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro m ι e Y V X read μ
  let K := {k : (∀ i, Fin (f i) → Option (Fin u.card)) // referenceUV_hasUniquePlacementLabels k}
  let W (k : K) (y : Y) := ∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V y i l) (ι q))
  let F (k : K) (y : Y) := read (gaussianCovarianceJointCumulant C
    (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i)))
  have hV (i : Fin b) (l : Fin (f i)) : Continuous (fun y : Y => V y i l) :=
    (retainedPositionProbe_continuous c L T a _).comp
      ((continuous_apply _).comp (continuous_apply _))
  have hW (k : K) : Continuous (W k) := by
    refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun l _ => ?_
    cases hk : k.val i l with
    | none => exact continuous_const
    | some q =>
      exact (continuous_apply (ι q)).comp (phiGen.continuous_of_finiteDimensional.comp (hV i l))
  have hI (k : K) : μ.Integrable (fun y => W k y * F k y) :=
    referenceUV_torusRestoreProduct_integrable T U _
      ((hW k).mul (centeredPlacedTest_continuous c L T a β k.val e C read))
  have hpoint (y : Y) : read (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (X y i)))) = ∑ k : K, W k y * F k y :=
    nativeCentered_coordCumulant_eq_uniquePlacements c L T a C u β y
  simp_rw [hpoint]
  exact VectorMeasure.integral_finsetSum _ (fun k _ => hI k)

/-- Expanding the native substitution before testing a coordinate gives
one term per retained subset. Every surviving probe stays in the original
occurrence order. The signed sum therefore carries no outgoing-degree
factorial from relabelling the same retained subset (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCentered_cumulant_eq_retainedSubsetSum
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let V (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let v (i : Fin b) (l : Fin (f i)) :=
      nativeCenteredFastProbe c L T a (β i l) (y i (.inl l))
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let word (i : Fin b) (K : Finset (Fin (f i))) :=
      ExteriorAlgebra.ιMulti ℂ (f i)
        (fun l => if l ∈ K then (0, phiGen (V i l)) else (v i l, 0))
    gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i))) =
      ∑ K : (∀ i, Finset (Fin (f i))), gaussianCovarianceJointCumulant C (fun i => word i (K i)) := by
  classical
  intro V v X word
  let G := GeneratorSpace (irDim c L)
  have hword (i : Fin b) : splitAlg (substitute (X i)) = ∑ K, word i K := by
    let F := (ExteriorAlgebra.ιMulti ℂ (f i) (M := G × G)).toMultilinearMap
    let slot (l : Fin (f i)) (h : Bool) : G × G :=
      if h then (0, phiGen (V i l)) else (v i l, 0)
    have hs (l : Fin (f i)) : (∑ h : Bool, slot l h) = (v i l, phiGen (V i l)) := by
      rw [Fintype.sum_bool]
      simp [slot]
    let e : (Fin (f i) → Bool) ≃ Finset (Fin (f i)) :=
      { toFun := fun m => Finset.univ.filter fun l => m l
        invFun := fun K l => decide (l ∈ K)
        left_inv := fun m => by
          funext l
          cases hl : m l <;> simp [hl]
        right_inv := fun K => by ext l; simp }
    have hsplit : splitAlg (substitute (X i)) = F (fun l => (v i l, phiGen (V i l))) := by
      simp only [X, substitute, splitAlg, ExteriorAlgebra.map_apply_ιMulti]
      change F (fun l => (LinearMap.prod xiGen phiGen) (shiftGen (V i l))) =
        F (fun l => (v i l, phiGen (V i l)))
      apply congrArg F
      funext l
      exact nativeCentered_split_shift_retainedProbe c L T a (β i l) (y i (.inl l))
    rw [hsplit]
    simp_rw [← hs]
    rw [F.map_sum]
    exact Fintype.sum_equiv e _ _ fun m => by
      suffices he : (fun l => slot l (m l)) =
          fun l => if l ∈ e m then (0, phiGen (V i l)) else (v i l, 0) by
        exact congrArg F he
      funext l
      cases hl : m l <;> simp [e, slot, hl]
  let M := firstSourceCumulantMultilinear (V := Fin b) (externalCovarianceFunctional (d := irDim c L) C)
  simp_rw [← firstSourceCumulantMultilinear_gaussian]
  change M (fun i => splitAlg (substitute (X i))) = ∑ K : (∀ i, Finset (Fin (f i))), M (fun i => word i (K i))
  simp_rw [hword]
  exact M.map_sum word

end TiltedIsing.Impl.Reference.Packet7R1
