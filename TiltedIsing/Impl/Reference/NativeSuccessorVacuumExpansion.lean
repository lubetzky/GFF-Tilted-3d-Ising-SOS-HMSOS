-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import all TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import TiltedIsing.Impl.Reference.SelectedCenteredVacuumHistory
import Mathlib.Tactic

/-! # The signed vacuum expansion of the native labelled shell -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem reorderHistory (a b c d : ℂ) :
    (a*b)*c*d = (a*b)*(d*c) := by ring

private theorem augmentation_wedge_of_empty {n d : ℕ} (hn : n = 0)
    (E : Fin n → GeneratorSpace d) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ n E) = 1 := by
  subst n
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]

private theorem nativeLabelledVacuum_wordIntegral_eq_emptyPlacement
    {b : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ) [Fact (0 < T)] (C : Fin (irDim c L) → ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (dir : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (hf : ∀ i, Even (f i)) (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
    let e : Fin 0 → GeneratorSpace (irDim c L) := Fin.elim0
    (∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
    ∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k e i (y i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro Y μ X k e
  let 𝒦 := ContinuousLinearMap.mul ℝ ℂ
  let empty : (i : Fin b) → Finset (Fin (f i)) := fun _ => ∅
  rw [nativeOrdinaryLabelled_restoredCumulant_integral_eq_retainedSubsets c L T a
    (Matrix.diagonal C) β dir U scalarPart]
  rw [Finset.sum_eq_single empty]
  rotate_left
  · intro K _ hK
    have hpos : 0 < ∑ i, (K i).card := by
      obtain ⟨i, hi⟩ : ∃ i, K i ≠ ∅ := by
        by_contra! hn
        exact hK (funext hn)
      exact (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi)).trans_le
        (Finset.single_le_sum (fun i _ => Nat.zero_le (K i).card) (Finset.mem_univ i))
    let placed := Classical.choice (centeredProjected_placement_exists K)
    let P' (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ K i then (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l)
        (dir i l) (y i (.inl l))))
      else (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    have hpoint (y : Y) :
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P' y))) = 0 := by
      let E (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
        let z := referenceUV_placedSlotEquiv placed.val placed.property.1 l
        phiGen (nativeOrdinaryOccurrenceJet c L T a (β z.1 z.2.val) (dir z.1 z.2.val)
          (y z.1 (.inl z.2.val)))
      have hy := funext fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir K placed.val
        placed.property.1 placed.property.2 y i
      change (fun i => nativeOrdinaryPlacedJetWord c L T a β dir placed.val E i (y i)) = P' y at hy
      rw [← hy]
      by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β placed.val) .fastWhite =
          firstTreeRoleCount (referenceUV_torusPlacedRole β placed.val) .fastBlack
      · have hExt : firstTreeRoleCount (referenceUV_torusPlacedRole β placed.val) .external =
            ∑ i, (K i).card := by
          simpa only [Fintype.card_fin] using
            Fintype.card_congr (nativeCenteredExternalLabels β placed.val placed.property.1)
        have hv := nativeOrdinaryPlacedJetCumulant_eq_signedHistories c L T a C β dir placed.val E hf hb y
        dsimp only at hv
        rw [hv, scalarPart_phiEmbed]
        simp only [map_sum, map_smul]
        refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun H _ => ?_
        rw [show ∀ F : Fin (firstTreeRoleCount (referenceUV_torusPlacedRole β placed.val) .external) →
            GeneratorSpace (irDim c L), ExteriorAlgebra.algebraMapInv
              (ExteriorAlgebra.ιMulti ℂ _ F) = 0 from fun F => by
            rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
            simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
              ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
            rw [zero_pow (hExt.symm ▸ hpos).ne'], smul_zero]
      · rw [nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a
          (Matrix.diagonal C) β placed.val dir E y hb, map_zero, map_zero]
    change (∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (P' y))) ∂[𝒦; μ]) = 0
    simp only [hpoint, VectorMeasure.integral_zero]
  · simp
  have hEmpty (y : Y) (i : Fin b) :
      (ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        if l ∈ empty i then (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l)
          (dir i l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))) =
        nativeOrdinaryPlacedJetWord c L T a β dir k e i (y i) := by
    simp [empty, k, nativeOrdinaryPlacedJetWord]
  simp only [hEmpty, μ]

/-- The vacuum of the independent restored words is the signed sum
of the compatible occupied histories with no retained slots. An
unbalanced family has zero vacuum before integration. -/
theorem nativeLabelledVacuum_wordIntegral_eq_histories
    {b : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    let C := nativeReceivingCovariance D g L j
    let dir (i : Fin b) (l : Fin (f i)) := (dirs i l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
    let role := referenceUV_torusPlacedRole β k
    (∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
        let m := firstTreeRoleCount role .fastBlack
        let r := firstTreeRoleCount role .external
        let σ := firstTreeBalancedRoleEnum role h
        let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
        let u (q : Fin m) := slot (Fin.castAdd r (Fin.castAdd m q))
        let v (q : Fin m) := slot (Fin.castAdd r (Fin.natAdd m q))
        let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
        let K (y : Y) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
          nativeOrdinaryOccurrenceJet c L T a ((β (u p).1 (u p).2).1,true) (dir (u p).1 (u p).2)
            (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
          nativeOrdinaryOccurrenceJet c L T a ((β (v q).1 (v q).2).1,false) (dir (v q).1 (v q).2)
            (y (v q).1 (.inl (v q).2)) (phiIdx l true)
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex,
          (A.wickSign * (contractionHistorySign H : ℂ)) *
            ∫ᵛ y, (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix S A.blackVertex A.whiteVertex (K y) p H).det) *
              contractionCovarianceProduct (K y) H ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      else 0 := by
  classical
  intro c s T a Y μ C dir X k role
  let e : Fin 0 → GeneratorSpace (irDim c L) := Fin.elim0
  let 𝒦 := ContinuousLinearMap.mul ℝ ℂ
  rw [nativeLabelledVacuum_wordIntegral_eq_emptyPlacement c L T a C β dir hf U]
  change (∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k e i (y i)))) ∂[𝒦; μ]) = _
  split_ifs with h
  ·
    let m := firstTreeRoleCount role .fastBlack
    let r := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role h
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (q : Fin m) := slot (Fin.castAdd r (Fin.castAdd m q))
    let v (q : Fin m) := slot (Fin.castAdd r (Fin.natAdd m q))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let E : Fin r → GeneratorSpace (irDim c L) := fun _ => 0
    let K (y : Y) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      nativeOrdinaryOccurrenceJet c L T a ((β (u p).1 (u p).2).1,true) (dir (u p).1 (u p).2)
        (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
      nativeOrdinaryOccurrenceJet c L T a ((β (v q).1 (v q).2).1,false) (dir (v q).1 (v q).2)
        (y (v q).1 (.inl (v q).2)) (phiIdx l true)
    let F (S : Finset (ForestPair (Fin b))) (H : ContractionHistory m S.toList.length) (y : Y) :=
      (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S A.blackVertex A.whiteVertex (K y) p H).det) *
          contractionCovarianceProduct (K y) H
    let M (S : Finset (ForestPair (Fin b))) (H : ContractionHistory m S.toList.length) (y : Y) :=
      (A.wickSign * (contractionHistorySign H : ℂ)) * F S H y
    have hr : r = 0 := by
      letI noRetained : IsEmpty {p // role p = .external} := ⟨by
        rintro ⟨p,hp⟩
        change (if (β ((jetKernelOneStepInputEnum f).symm p).1
          ((jetKernelOneStepInputEnum f).symm p).2).2 then
          FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = .external at hp
        split at hp <;> cases hp⟩
      exact Fintype.card_of_isEmpty
    have hK (p q : Fin m) : Continuous (fun y : Y => K y p q) := by
      simp only [K, Matrix.of_apply]
      apply continuous_finsetSum
      intro l _
      exact (((continuous_apply (phiIdx l false)).comp
        ((nativeOrdinaryOccurrenceJet_continuous c L T a _ _).comp
          ((continuous_apply _).comp (continuous_apply _)))).mul continuous_const).mul
        ((continuous_apply (phiIdx l true)).comp
          ((nativeOrdinaryOccurrenceJet_continuous c L T a _ _).comp
            ((continuous_apply _).comp (continuous_apply _))))
    have hz : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .external = 0 := hr
    have hcoeff : (monomialBasis (irDim c L)).coord ∅ (ExteriorAlgebra.ιMulti ℂ r E) = 1 := by
      rw [← SiteCluster.algebraMapInv_eq_coord_empty]
      exact augmentation_wedge_of_empty hr E
    have hpoint (y : Y) :
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k e i (y i)))) =
          ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
            A.blackVertex A.whiteVertex, M S H y := by
      have hy := nativeOrdinaryPlacedJetCumulant_eq_signedHistories c L T a C β dir k e hf h y
      dsimp only at hy
      rw [hy, scalarPart_phiEmbed, map_sum]
      simp only [map_sum, map_smul, augmentation_wedge_of_empty hz, smul_eq_mul, mul_one]
      exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun H _ => by
        exact reorderHistory A.wickSign (contractionHistorySign H : ℂ)
          (contractionCovarianceProduct (K y) H)
          (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S A.blackVertex A.whiteVertex (K y) p H).det)
    have hM (S : Finset (ForestPair (Fin b))) (hS : S ∈ wickSpanningTrees)
        (H : ContractionHistory m S.toList.length) : Continuous (M S H) := by
      have hcont := referenceUV_markedDensity_continuous A E ∅ K hK S hS H
      convert hcont using 1
      funext y
      change M S H y = referenceUV_markedDensity A id id E (K y) ∅ S H
      unfold referenceUV_markedDensity
      rw [Matrix.submatrix_id_id, map_smul]
      change M S H y = _ • (monomialBasis (irDim c L)).coord ∅ (ExteriorAlgebra.ιMulti ℂ r E)
      rw [hcoeff, smul_eq_mul, mul_one]
      exact (reorderHistory A.wickSign (contractionHistorySign H : ℂ)
        (contractionCovarianceProduct (K y) H)
        (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex (K y) p H).det)).symm
    have hI (S : Finset (ForestPair (Fin b))) (hS : S ∈ wickSpanningTrees)
        (H : ContractionHistory m S.toList.length) : μ.Integrable (M S H) :=
      referenceUV_torusRestoreProduct_integrable T U _ (hM S hS H)
    simp_rw [hpoint]
    rw [VectorMeasure.integral_finsetSum _ (fun S hS =>
      VectorMeasure.Integrable.fun_finsetSum _ fun H _ => hI S hS H)]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [VectorMeasure.integral_finsetSum _ (fun H _ => hI S hS H)]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hε : A.wickSign * (contractionHistorySign H : ℂ) ≠ 0 := by
      obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
      rw [hε]
      rw [← norm_ne_zero_iff, norm_mul, firstTree_unitSign_norm, firstTree_unitSign_norm, one_mul]
      exact one_ne_zero
    have hF : μ.Integrable (F S H) := by
      have hi := (hI S hS H).const_mul (A.wickSign * (contractionHistorySign H : ℂ))⁻¹
      simpa only [M, ← mul_assoc, inv_mul_cancel₀ hε, one_mul] using hi
    exact referenceUV_pair_const_mul μ _ hF _
  · have hz (y : Y) : gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k e i (y i)) = 0 :=
      nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a (Matrix.diagonal C) β k dir e y h
    simp only [hz, map_zero, VectorMeasure.integral_zero]

end TiltedIsing.Impl.Reference.Packet7R1
