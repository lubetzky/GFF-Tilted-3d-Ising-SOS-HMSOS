-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairOrder
public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedArity
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # The exact occupied histories of the restored two-label test -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The exact selected readout of the cumulant of one fixed tuple of
restored ordinary words is controlled by the absolute sum of its
occupied histories. The retained-slot permutation is made in the
signed integrals before taking absolute values. -/
theorem nativeCenteredPair_wordIntegral_le_occupied
    {n : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let V (y : Y) (i : Fin (n+1)) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (y : Y) (i : Fin (n+1)) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
    let read := nativeOutgoingProbe D g w L (j+1)
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    ‖∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
        nativeCenteredRestoredPairPlacementMass D g w L j x τ β k U := by
  classical
  intro c s T a Y V X C read μ
  let d := irDim c L
  let z : Fin d := irEquiv c L (⟨(0,0),hn⟩,w)
  let P : Finset (Fin (2*d)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
  let ι := P.orderEmbOfFin (nativeCenteredPairLabels_card z)
  let e := fun l => Pi.basisFun ℂ (Fin (2*d)) (ι l)
  let 𝒦 := ContinuousLinearMap.mul ℝ ℂ
  let Places := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let wt (k : Places) (y : Y) := ∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V y i l) (ι q))
  let G (k : Places) (y : Y) := read (phiEmbed (gaussianCovarianceJointCumulant C
    (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i))))
  have hsum := nativeCenteredPair_wordIntegral_eq_uniquePlacementIntegrals D g w L j x τ hn β U
  dsimp only at hsum
  change (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
    (fun i => splitAlg (substitute (X y i))))) ∂[𝒦; μ]) =
    ∑ k : Places, ∫ᵛ y, wt k y * G k y ∂[𝒦; μ] at hsum
  change ‖∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
    (fun i => splitAlg (substitute (X y i))))) ∂[𝒦; μ]‖ₑ ≤ _
  rw [hsum]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  let R := referenceUV_torusPlacedRole β k.val
  unfold nativeCenteredRestoredPairPlacementMass
  dsimp only
  split_ifs with h
  · let m := firstTreeRoleCount R .fastBlack
    let r := firstTreeRoleCount R .external
    let σ := firstTreeBalancedRoleEnum R h
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (l : Fin m) := slot (Fin.castAdd r (Fin.castAdd m l))
    let v (l : Fin m) := slot (Fin.castAdd r (Fin.natAdd m l))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let B (l : Fin m) := (β (u l).1 (u l).2).1
    let W (l : Fin m) := (β (v l).1 (v l).2).1
    let p := referenceUV_placedSlotEquiv k.val k.property
    let keep (l : Fin 2) : JetKernelOneStepInputSlots f := ⟨(p l).1,(p l).2.val⟩
    let α (l : Fin 2) := β (keep l).1 (keep l).2
    let matched := α 0 = (decide (w = 1), true) ∧ α 1 = (decide (w = 1), false)
    let E (q : Fin r) := let b := slot (Fin.natAdd (m+m) q); (k.val b.1 b.2).elim 0 e
    let K (y : Y) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k =>
      ∑ l, packet7C3RetainedPositionProbe c L T a (B h,true) (y (u h).1 (.inl (u h).2)) (phiIdx l false) *
        (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
        packet7C3RetainedPositionProbe c L T a (W k,false) (y (v k).1 (.inl (v k).2)) (phiIdx l true)
    let F (y : Y) := read (ExteriorAlgebra.ιMulti ℂ 2 (fun l => V y (keep l).1 (keep l).2))
    let J (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length) (y : Y) :=
      F y * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S A.blackVertex A.whiteVertex (K y) p H).det) *
          contractionCovarianceProduct (K y) H)
    let sign {l : ℕ} (H : ContractionHistory m l) := A.wickSign * (contractionHistorySign H : ℂ)
    let Trees := wickSpanningTrees (V := Fin (n+1))
    let histories (S : Trees) :=
      JetKernelOneStepCompatibleHistories S.val.toList A.blackVertex A.whiteVertex
    have hE : E = e ∘ nativeCenteredExternalLabels β k.val k.property := by
      funext q
      have hq := nativeCenteredExternalLabels_apply β k.val k.property h q
      dsimp only at hq
      dsimp only [E, Function.comp_apply]
      rw [show k.val (slot (Fin.natAdd (m+m) q)).1 (slot (Fin.natAdd (m+m) q)).2 =
        some (nativeCenteredExternalLabels β k.val k.property q) from hq]
      rfl
    obtain ⟨ε, hε⟩ := nativeCenteredExteriorPair_sign (d := d)
      (nativeCenteredExternalLabels β k.val k.property)
    have hExt : ExteriorAlgebra.ιMulti ℂ r E = (ε : ℂ) • ExteriorAlgebra.ιMulti ℂ 2 e :=
      by rw [hE]; exact hε e
    have hwt (y : Y) : wt k y = ∏ q, phiGen (V y (keep q).1 (keep q).2) (ι q) := by
      have hw (i : Fin (n+1)) :=
        referenceUV_placedSlots_weight_eq_product k.val p
          (referenceUV_placedSlotEquiv_apply k.val k.property)
          (fun i l q => phiGen (V y i l) (ι q)) i
      change (∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V y i l) (ι q))) = _
      simp_rw [hw]
      rw [← Fintype.prod_sigma']
      exact (Fintype.prod_equiv p _ _ (fun q => by rw [p.symm_apply_apply])).symm
    have htest (y : Y) :
        wt k y * read (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)) = if matched then F y else 0 := by
      rw [hwt]
      exact nativeCenteredPair_labelWeight_read D g w L j hn α
        (fun l => y (keep l).1 (.inl (keep l).2))
    have hpoint (y : Y) : wt k y * G k y =
        ∑ S : Trees, ∑ H : histories S,
          (if matched then (ε : ℂ) else 0) * (sign H.val * J S.val H.val y) := by
      have hy := nativeCenteredPlacedCumulant_eq_histories D g w L j x τ β k.val e hf h y
      dsimp only at hy
      change gaussianCovarianceJointCumulant C
        (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i)) = _ at hy
      unfold G
      rw [hy, map_sum, map_sum, Finset.mul_sum]
      rw [← Finset.sum_coe_sort Trees]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [Finset.mul_sum, ← Finset.sum_coe_sort
        (compatibleContractionHistories S.val.toList A.blackVertex A.whiteVertex)]
      refine Finset.sum_congr rfl fun H _ => ?_
      change wt k y * ((sign H.val * contractionCovarianceProduct (K y) H.val *
        (∫ p in Set.Icc (fun _ : S.val => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S.val A.blackVertex A.whiteVertex (K y) p H.val).det)) *
        read (phiEmbed (ExteriorAlgebra.ιMulti ℂ r E))) = _
      rw [hExt, map_smul, map_smul, smul_eq_mul]
      rw [show ∀ a b c D E : ℂ, a * ((b*c*D) * (E *
        read (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)))) =
          E * (b*c*D) * (a * read (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e))) by
        intros; ring]
      rw [htest]
      unfold J
      split_ifs <;> ring
    have hK (p q : Fin m) : Continuous (fun y : Y => K y p q) := by
      simp only [K, Matrix.of_apply]
      apply continuous_finsetSum
      intro l _
      exact (((continuous_apply (phiIdx l false)).comp
        ((retainedPositionProbe_continuous c L T a _).comp
          ((continuous_apply _).comp (continuous_apply _)))).mul continuous_const).mul
        ((continuous_apply (phiIdx l true)).comp
          ((retainedPositionProbe_continuous c L T a _).comp
            ((continuous_apply _).comp (continuous_apply _))))
    have hF : Continuous F := by
      let V' (l : Fin 2) (y : Y) := phiGen (V y (keep l).1 (keep l).2)
      have hV' (l : Fin 2) : Continuous (V' l) :=
        phiGen.continuous_of_finiteDimensional.comp
          ((retainedPositionProbe_continuous c L T a _).comp
            ((continuous_apply _).comp (continuous_apply _)))
      let B := Pi.basisFun ℂ (Fin (2*d))
      let R' := (read.comp (phiEmbed (m := d)).toLinearMap).compMultilinearMap
        (ExteriorAlgebra.ιMulti ℂ 2 (M := GeneratorSpace d)).toMultilinearMap
      have htest' (y : Y) : F y = R' (fun l => V' l y) := by
        unfold F
        change read (ExteriorAlgebra.ιMulti ℂ 2 (fun l => V y (keep l).1 (keep l).2)) =
          read (ExteriorAlgebra.map phiEmbedGen (ExteriorAlgebra.ιMulti ℂ 2 (fun l => V' l y)))
        rw [ExteriorAlgebra.map_apply_ιMulti]
        congr 2
        exact funext fun l => (nativeCentered_phiEmbedGen_retainedProbe c L T a
          (β (keep l).1 (keep l).2) (y (keep l).1 (.inl (keep l).2))).symm
      have he (y : Y) : R' (fun l => V' l y) =
          ∑ v : Fin 2 → Fin (2*d),
            (∏ l, B.coord (v l) (V' l y)) • R' (fun l => B (v l)) := by
        conv_lhs => rw [← funext (fun l : Fin 2 => B.sum_repr (V' l y))]
        simp only [R'.map_sum, R'.map_smul_univ, Module.Basis.coord_apply]
      rw [show F = _ from funext htest']
      simp_rw [he]
      exact continuous_finsetSum _ fun v _ =>
        (continuous_finsetProd _ fun l _ =>
          (B.coord (v l)).continuous_of_finiteDimensional.comp (hV' l)).smul continuous_const
    have hJ (S : Trees) (H : histories S) : μ.Integrable (J S.val H.val) := by
      apply referenceUV_torusRestoreProduct_integrable T U
      unfold J
      refine hF.mul (Continuous.mul ?_ ?_)
      · apply continuous_parametric_integral_of_continuous _ isCompact_Icc
        apply Continuous.matrix_det
        apply continuous_matrix
        intro i j
        unfold wickResidualMatrix
        exact (Complex.continuous_ofReal.comp
          (((continuous_forestInterpolation (wickSpanningTrees_isTree S.property).isAcyclic _ _).comp
            (continuous_forestEdgeParameters _ _ S.val)).comp continuous_snd)).mul
              ((hK _ _).comp continuous_fst)
      · exact referenceUV_continuous_covarianceProduct K hK H.val
    have hInt (S : Trees) (H : histories S) :
        μ.Integrable (fun y => (if matched then (ε : ℂ) else 0) * (sign H.val * J S.val H.val y)) :=
      ((hJ S H).const_mul _).const_mul _
    simp_rw [hpoint]
    rw [VectorMeasure.integral_finsetSum _ (fun S _ =>
      VectorMeasure.Integrable.fun_finsetSum _ fun H _ => hInt S H)]
    simp_rw [VectorMeasure.integral_finsetSum _ (fun H _ => hInt _ H)]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun S _ =>
      (enorm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_))
    rw [referenceUV_pair_const_mul μ _ ((hJ S H).const_mul _) _,
      referenceUV_pair_const_mul μ _ (hJ S H) _, enorm_mul]
    have hsgn : ‖(if matched then (ε : ℂ) else 0)‖ₑ ≤ 1 := by
      split_ifs
      · rw [← ofReal_norm, firstTree_unitSign_norm, ENNReal.ofReal_one]
      · simpa only [enorm_zero] using (zero_le_one : (0 : ℝ≥0∞) ≤ 1)
    exact (mul_le_mul' hsgn le_rfl).trans_eq (one_mul _)
  · have hz (y : Y) : G k y = 0 := by
      rw [show G k y = read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i)))) from rfl,
        nativeCenteredPlacedCumulant_eq_zero_of_unbalanced c L T a C β k.val e y h,
        map_zero, map_zero]
    simp only [hz, mul_zero, VectorMeasure.integral_zero, enorm_zero, le_refl]

end TiltedIsing.Impl.Reference.Packet7R1
