-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredWordReadout
public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import Mathlib.Tactic

/-! # The restored vacuum on the same centered shell pencil -/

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

/-- The vacuum of the independent restored words is the signed sum
of the compatible occupied histories with no retained slots. An
unbalanced family has zero vacuum before integration. -/
theorem nativeCenteredVacuum_wordIntegral_eq_histories
    {b : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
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
    let C l := nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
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
  intro c s T a Y μ C X k role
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
      have hy := nativeCenteredPlacedCumulant_eq_histories D g w L j x τ β k e hf h y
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
        (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)) = 0 :=
      nativeCenteredPlacedCumulant_eq_zero_of_unbalanced c L T a (Matrix.diagonal C) β k e y h
    simp only [hz, map_zero, VectorMeasure.integral_zero]

end TiltedIsing.Impl.Reference.Packet7R1
