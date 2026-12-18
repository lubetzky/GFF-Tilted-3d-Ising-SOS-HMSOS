-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumHistory
public import TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
import all TiltedIsing.Impl.Reference.SelectedCenteredPlacedIdentity
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import Mathlib.Tactic

/-! # Signed auxiliary vacuum words -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem placedCumulant_eq_histories_of_diagonal
    {b d t : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (L : ℝ)
    (C : Fin (irDim (packet7InitialRadius D) L) → ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (k : ∀ i, Fin (f i) → Option (Fin t))
    (e : Fin t → GeneratorSpace d) (hf : ∀ i, Even (f i))
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let role := referenceUV_torusPlacedRole β k
    let m := firstTreeRoleCount role .fastBlack
    let r := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role h
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (q : Fin m) := slot (Fin.castAdd r (Fin.castAdd m q))
    let v (q : Fin m) := slot (Fin.castAdd r (Fin.natAdd m q))
    let E (q : Fin r) := let z := slot (Fin.natAdd (m+m) q); (k z.1 z.2).elim 0 e
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      packet7C3RetainedPositionProbe c L T a ((β (u p).1 (u p).2).1,true)
        (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
      packet7C3RetainedPositionProbe c L T a ((β (v q).1 (v q).2).1,false)
        (y (v q).1 (.inl (v q).2)) (phiIdx l true)
    gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)) =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex,
          (((A.wickSign * (contractionHistorySign H : ℂ)) * contractionCovarianceProduct K H *
            ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S A.blackVertex A.whiteVertex K p H).det) •
            ExteriorAlgebra.ιMulti ℂ r E) := by
  classical
  intro c s T a role m r σ slot u v E A K
  let χ (q : Fin m) := (β (u q).1 (u q).2).1
  let ψ (q : Fin m) := (β (v q).1 (v q).2).1
  let U (q : Fin m) := y (u q).1 (.inl (u q).2)
  let V (q : Fin m) := y (v q).1 (.inl (v q).2)
  let B p l := packet7C3RetainedPositionProbe c L T a (χ p,true) (U p) (phiIdx l false)
  let W q l := packet7C3RetainedPositionProbe c L T a (ψ q,false) (V q) (phiIdx l true)
  let F := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let P (z : JetKernelOneStepInputSlots f) : GeneratorSpace (irDim c L) × GeneratorSpace d :=
    (k z.1 z.2).elim
      (nativeCenteredFastProbe c L T a (β z.1 z.2) (y z.1 (.inl z.2)), 0)
      (fun q => (0, e q))
  have hP : F ∘ gaussianPhysicalSourceVectors id id E = P ∘ slot := by
    funext q
    cases q using Fin.addCases with
    | left q =>
      cases q using Fin.addCases with
      | left q =>
        have hr := firstTreeBalancedRoleEnum_black role h q
        change (match k (u q).1 (u q).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (u q).1 (u q).2).2 then .fastBlack else .fastWhite) = .fastBlack at hr
        cases hk : k (u q).1 (u q).2 <;> cases hb : (β (u q).1 (u q).2).2 <;>
          simp [hk, hb] at hr
        change F (gaussianPhysicalSourceVectors id id E _) = P (u q)
        simp [gaussianPhysicalSourceVectors, F, P, hk, B, χ, U,
          nativeCenteredFastProbe_black _ _ _ _ _ _ hb]
      | right q =>
        have hr := firstTreeBalancedRoleEnum_white role h q
        change (match k (v q).1 (v q).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (v q).1 (v q).2).2 then .fastBlack else .fastWhite) = .fastWhite at hr
        cases hk : k (v q).1 (v q).2 <;> cases hb : (β (v q).1 (v q).2).2 <;>
          simp [hk, hb] at hr
        change F (gaussianPhysicalSourceVectors id id E
          (Fin.castAdd r (Fin.natAdd m q))) = P (v q)
        rw [gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right]
        simp [F, P, hk, W, ψ, V, nativeCenteredFastProbe_white _ _ _ _ _ _ hb]
    | right q =>
      have hr := firstTreeBalancedRoleEnum_external role h q
      let z := slot (Fin.natAdd (m+m) q)
      change (match k z.1 z.2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β z.1 z.2).2 then .fastBlack else .fastWhite) = .external at hr
      cases hk : k z.1 z.2 with
      | none => cases hb : (β z.1 z.2).2 <;> simp [hk,hb] at hr
      | some q' =>
        change F (gaussianPhysicalSourceVectors id id E _) = P z
        have hE : E q = e q' := by change (k z.1 z.2).elim 0 e = e q'; simp [hk]
        simp [gaussianPhysicalSourceVectors, F, P, hk, hE]
  have hw (i : Fin b) :
      A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) i =
        nativeCenteredPlacedWord c L T a β k e i (y i) := by
    rw [hP]
    change (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ).insertion
      ((P ∘ (jetKernelOneStepInputEnum f).symm) ∘ σ) i = _
    rw [firstTreeOccurrenceRelabel_insertion]
    simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, nativeCenteredPlacedWord,
      List.map_ofFn, Function.comp_def]
    have hh (l : Fin (f i)) :
        (jetKernelOneStepInputEnum f).symm ((jetKernelOneStepInputEnum f) ⟨i,l⟩) = ⟨i,l⟩ :=
      (jetKernelOneStepInputEnum f).symm_apply_apply ⟨i,l⟩
    simp only [hh, P]
  have hEven := firstTreeOccurrenceRelabel_even (jetKernelOneStepInputFamily f) σ
    (fun i => by simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using hf i)
  rw [← show A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) =
      (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)) from funext hw]
  have hMap (i : Fin b) :
      A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) i =
        ExteriorAlgebra.map F (A.insertion (gaussianPhysicalSourceVectors id id E) i) :=
    (A.insertion_map_linear F _ i).symm
  rw [funext hMap]
  rw [referenceUV_covarianceCumulant_linear]
  have hK : (Matrix.of fun h k => ∑ l, ∑ l', B h l * Matrix.diagonal C l l' * W k l') = K := by
    ext h k
    simp [Matrix.of_apply, K, Matrix.diagonal_apply, mul_ite, ite_mul, B, W, χ, ψ, U, V]
  rw [hK, A.physical_tree_expansion id id E K hEven, Matrix.submatrix_id_id]

private theorem reorderHistory (a b c d : ℂ) :
    (a*b)*c*d = (a*b)*(d*c) := by ring

private theorem augmentation_wedge_of_empty {n d : ℕ} (hn : n = 0)
    (E : Fin n → GeneratorSpace d) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ n E) = 1 := by
  subst n
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one]

/-- The vacuum of the independent restored words is the signed sum
of the compatible occupied histories with no retained slots. An
unbalanced family has zero vacuum before integration. -/
private theorem vacuumWordIntegral_eq_histories_of_diagonal
    {b : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (L : ℝ)
    (C : Fin (irDim (packet7InitialRadius D) L) → ℂ)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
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
          packet7C3RetainedPositionProbe c L T a ((β (u p).1 (u p).2).1,true)
            (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
          packet7C3RetainedPositionProbe c L T a ((β (v q).1 (v q).2).1,false)
            (y (v q).1 (.inl (v q).2)) (phiIdx l true)
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex,
          (A.wickSign * (contractionHistorySign H : ℂ)) *
            ∫ᵛ y, (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
                (wickResidualMatrix S A.blackVertex A.whiteVertex (K y) p H).det) *
              contractionCovarianceProduct (K y) H ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      else 0 := by
  classical
  intro c s T a Y μ X k role
  let e : Fin 0 → GeneratorSpace (irDim c L) := Fin.elim0
  let 𝒦 := ContinuousLinearMap.mul ℝ ℂ
  have hword (y : Y) :
      scalarPart (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (X y i))))) =
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)))) :=
    nativeCenteredVacuum_cumulant_eq_unretained c L T a β y (Matrix.diagonal C)
  simp_rw [hword]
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
      packet7C3RetainedPositionProbe c L T a ((β (u p).1 (u p).2).1,true)
        (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
      packet7C3RetainedPositionProbe c L T a ((β (v q).1 (v q).2).1,false)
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
      change Continuous (fun y : Y => ∑ l,
        packet7C3RetainedPositionProbe c L T a ((β (u p).1 (u p).2).1,true)
          (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
        packet7C3RetainedPositionProbe c L T a ((β (v q).1 (v q).2).1,false)
          (y (v q).1 (.inl (v q).2)) (phiIdx l true))
      apply continuous_finsetSum
      intro l _
      exact (((continuous_apply (phiIdx l false)).comp
        ((retainedPositionProbe_continuous c L T a _).comp
          ((continuous_apply _).comp (continuous_apply _)))).mul continuous_const).mul
        ((continuous_apply (phiIdx l true)).comp
          ((retainedPositionProbe_continuous c L T a _).comp
            ((continuous_apply _).comp (continuous_apply _))))
    have hz : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .external = 0 := hr
    have hcoeff : (monomialBasis (irDim c L)).coord ∅ (ExteriorAlgebra.ιMulti ℂ r E) = 1 := by
      rw [← SiteCluster.algebraMapInv_eq_coord_empty]
      exact augmentation_wedge_of_empty hr E
    have hpoint (y : Y) :
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)))) =
          ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
            A.blackVertex A.whiteVertex, M S H y := by
      have hy := placedCumulant_eq_histories_of_diagonal D L C β k e hf h y
      dsimp only at hy
      rw [hy, scalarPart_phiEmbed, _root_.map_sum]
      simp only [_root_.map_sum, map_smul, augmentation_wedge_of_empty hz, smul_eq_mul, mul_one]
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
        (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)) = 0 :=
      nativeCenteredPlacedCumulant_eq_zero_of_unbalanced c L T a (Matrix.diagonal C) β k e y h
    simp only [hz, map_zero, VectorMeasure.integral_zero]

/-- The signed vacuum of one auxiliary tuple obeys the fully contracted
BBF bound at its prescribed ratio, with a single Haar area. -/
theorem selectedAuxiliaryVacuum_wordIntegral_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B : ℝ, 1 ≤ Γ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ)
        {L : ℝ}, 0 < L →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        ‖z‖ ≤ 1/2 → 1 ≤ L →
        ∀ [Fact (0 < T)] (n : ℕ) (f : Fin (n+1) → ℕ)
          (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
        let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
        let C := (packet7C3Parameters D).shellCovariance c L 0 z
        let X (y : Y) (i : Fin (n+1)) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
          packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
        ‖∫ᵛ y, scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤
          (volume : Measure (ReferenceUVSquareTorus T)) Set.univ *
            (∏ k, (U k).variation Set.univ) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
              ENNReal.ofReal ((B/Γ)^n * (Real.sqrt Γ)^(∑ k, f k))) := by
  classical
  obtain ⟨B, hB, hI⟩ := selectedAuxiliaryVacuumHistory_integral_le P
  let Γ : ℝ := max 1 (384/Real.pi^2)
  have hΓ : 1 ≤ Γ := le_max_left _ _
  refine ⟨Γ, B, hΓ, hB, ?_⟩
  intro i z L hL D c t T a hz hLarge _ n f β hf U _ Y μ C X
  let k : ∀ i, Fin (f i) → Option (Fin 0) := fun _ _ => none
  let role := referenceUV_torusPlacedRole β k
  have hEq := vacuumWordIntegral_eq_histories_of_diagonal D L C β hf U
  dsimp only at hEq
  rw [hEq]
  split_ifs with hb
  · let m := firstTreeRoleCount role .fastBlack
    let ext := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hb
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (q : Fin m) := slot (Fin.castAdd ext (Fin.castAdd m q))
    let v (q : Fin m) := slot (Fin.castAdd ext (Fin.natAdd m q))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let bv := A.blackVertex
    let wv := A.whiteVertex
    let χ (q : Fin m) := (β (u q).1 (u q).2).1
    let ψ (q : Fin m) := (β (v q).1 (v q).2).1
    let K (y : Y) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      packet7C3RetainedPositionProbe c L T a (χ p,true) (y (u p).1 (.inl (u p).2)) (phiIdx l false) *
        C l * packet7C3RetainedPositionProbe c L T a (ψ q,false)
          (y (v q).1 (.inl (v q).2)) (phiIdx l true)
    let Trees := wickSpanningTrees (V := Fin (n+1))
    let M := (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * (∏ k, (U k).variation Set.univ)
    let F := ENNReal.ofReal (Γ^(m-n) * B^n)
    let V (S : Trees) (H : JetKernelOneStepCompatibleHistories S.val.toList bv wv) :=
      (A.wickSign * (contractionHistorySign H.val : ℂ)) *
        ∫ᵛ y, (∫ p in Set.Icc (fun _ : S.val => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S.val bv wv (K y) p H.val).det) *
          contractionCovarianceProduct (K y) H.val ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    have hcap (i : Fin (n+1)) :
        Nat.card {l : Fin m ⊕ Fin m // Sum.elim bv wv l = i} = f i := by
      have h := referenceUV_torusPlaced_capacity β k hb i
      change _ = f i - (referenceUV_placedSlots k i).card at h
      rw [show referenceUV_placedSlots k i = ∅ by simp [referenceUV_placedSlots, k],
        Finset.card_empty, Nat.sub_zero] at h
      exact h
    have htotal : (∑ k, f k)/2 = m := by
      have h := referenceUV_torusPlaced_sum_capacity β k hb
      have hnone (i : Fin (n+1)) : referenceUV_placedSlots k i = ∅ := by
        simp [referenceUV_placedSlots, k]
      simp only [hnone, Finset.card_empty, Nat.sub_zero] at h
      change (∑ k, f k) = 2*m at h
      omega
    have hc : (∑ S : Trees, Fintype.card (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) ≤
        Nat.card (JetKernelOneStepAssignedWickTrees f) := by
      have h := jetKernelOneStep_wick_histories_sum_le_assigned bv wv
      rw [show (fun i => Nat.card {l : Fin m ⊕ Fin m // Sum.elim bv wv l = i}) = f from
        funext hcap] at h
      rw [← Finset.sum_coe_sort] at h
      simpa only [Trees, JetKernelOneStepCompatibleHistories, Fintype.card_coe] using h
    have hV (S : Trees) (H : JetKernelOneStepCompatibleHistories S.val.toList bv wv) :
        ‖V S H‖ₑ ≤ M * F := by
      dsimp only [V]
      rw [enorm_mul]
      have hsign : ‖A.wickSign * (contractionHistorySign H.val : ℂ)‖ₑ = 1 := by
        obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
        rw [← ofReal_norm, hε, norm_mul, firstTree_unitSign_norm, firstTree_unitSign_norm,
          one_mul, ENNReal.ofReal_one]
      rw [hsign, one_mul]
      have h := hI i z hL 0 hz (by simpa using hLarge)
        (0 : Fin (n+1)) S.val S.property u v χ ψ H U (fun _ => 1) 1 (fun _ => by simp)
      simp only [pow_zero, inv_one, one_mul, mul_one, div_one] at h
      refine h.trans ?_
      dsimp only [M, F]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Γ^(m-n))]
      calc
        _ = ((volume : Measure (ReferenceUVSquareTorus T)) Set.univ *
                ∏ k, (U k).variation Set.univ) *
              (ENNReal.ofReal ((384 / Real.pi^2)^(m-n)) * ENNReal.ofReal (B^n)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (by positivity) (le_max_right 1 (384/Real.pi^2)) _)) le_rfl)
    change ‖∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList bv wv,
      (A.wickSign * (contractionHistorySign H : ℂ)) *
        ∫ᵛ y, (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S bv wv (K y) p H).det) *
          contractionCovarianceProduct (K y) H ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤ _
    rw [← Finset.sum_coe_sort]
    simp_rw [← Finset.sum_coe_sort (compatibleContractionHistories _ _ _)]
    change ‖∑ S : Trees, ∑ H : JetKernelOneStepCompatibleHistories S.val.toList bv wv, V S H‖ₑ ≤ _
    calc
      _ ≤ ∑ S : Trees, ∑ H : JetKernelOneStepCompatibleHistories S.val.toList bv wv, ‖V S H‖ₑ :=
        (enorm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => enorm_sum_le _ _)
      _ ≤ ∑ S : Trees, ∑ _ : JetKernelOneStepCompatibleHistories S.val.toList bv wv, M * F :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun H _ => hV S H
      _ = M * ((↑(∑ S : Trees, Fintype.card
            (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) : ℝ≥0∞) * F) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ac_rfl
      _ ≤ M * ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) * F) := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        exact_mod_cast hc
      _ ≤ _ := by
        have h := referenceUV_torusShell_assignmentWeight_le f Γ B hΓ hB.le
        rw [htotal, show n+1-1 = n by omega] at h
        dsimp only [F]
        rw [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hΓ) _),
          ENNReal.ofReal_pow hB.le, mul_comm (ENNReal.ofReal (Γ^(m-n))) _]
        exact mul_le_mul' le_rfl (by simpa only [mul_assoc] using h)
  · simp only [enorm_zero, zero_le]

end TiltedIsing.Impl.Reference.Packet7R1
