-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredHistoryPairLimit
public import TiltedIsing.Impl.Reference.SelectedCenteredPlacementSlots
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedHistory
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredPairHistory
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Signed limit of one actual occupied placement -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The order of the two surviving slots has one sign for every
finite exterior carrier. -/
theorem nativeCenteredExteriorPair_uniformSign {r : ℕ} (p : Fin r ≃ Fin 2) :
    ∃ ε : ℤˣ, ∀ {d : ℕ} (e : Fin 2 → GeneratorSpace d),
      ExteriorAlgebra.ιMulti ℂ r (e ∘ p) = (ε : ℂ) • ExteriorAlgebra.ιMulti ℂ 2 e := by
  have hr : r = 2 := by simpa only [Fintype.card_fin] using Fintype.card_congr p
  subst r
  refine ⟨Equiv.Perm.sign p, fun {d} e => ?_⟩
  simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using
    (ExteriorAlgebra.ιMulti ℂ 2 (M := GeneratorSpace d)).map_perm e p

/-- For a fixed balanced placement, the actual native outgoing-pair
contraction has a limit with moving incoming coefficient measures.
Each compatible history keeps its Wick, tree and retained-permutation
sign through the plane limit. -/
theorem tendsto_nativeCenteredPlacementHistorySum_of_variation
    {n : ℕ} {f : Fin (n+1) → ℕ} (hf : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin 2)) (hk : referenceUV_hasUniquePlacementLabels k)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)) :
    let c := packet7InitialRadius D
    let s := c/2
    let amp : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    ∃ v : ℂ, Tendsto (fun L : ℝ =>
      let T := s*L
      if hT : 0 < T then
        letI : Fact (0 < T) := ⟨hT⟩
        if hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L then
          let d := irDim c L
          let z : Fin d := irEquiv c L (⟨(0,0),hn⟩,w)
          let u : Finset (Fin (2*d)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
          let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
          let e := fun l => Pi.basisFun ℂ (Fin (2*d)) (ι l)
          let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
            (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
          let wt y := ∏ i, ∏ l, (k i l).elim 1 (fun q => phiGen
            (packet7C3RetainedPositionProbe c L T amp (β i l) (y i (.inl l))) (ι q))
          ∫ᵛ y, wt y * nativeOutgoingProbe D g w L (j+1)
            (phiEmbed (gaussianCovarianceJointCumulant C
              (fun i => nativeCenteredPlacedWord c L T amp β k e i (y i))))
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
              (fun i => referenceUV_restoreCoefficient T (U L i))]
        else 0
      else 0) atTop (𝓝 v) := by
  classical
  intro c s amp
  let R := referenceUV_torusPlacedRole β k
  let m := firstTreeRoleCount R .fastBlack
  let r := firstTreeRoleCount R .external
  let σ := firstTreeBalancedRoleEnum R hb
  let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
  let u (l : Fin m) := slot (Fin.castAdd r (Fin.castAdd m l))
  let v (l : Fin m) := slot (Fin.castAdd r (Fin.natAdd m l))
  let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
  let B (l : Fin m) := (β (u l).1 (u l).2).1
  let W (l : Fin m) := (β (v l).1 (v l).2).1
  let p := referenceUV_placedSlotEquiv k hk
  let keep (l : Fin 2) : JetKernelOneStepInputSlots f := ⟨(p l).1,(p l).2.val⟩
  let α (l : Fin 2) := β (keep l).1 (keep l).2
  let matched := α 0 = (decide (w = 1), true) ∧ α 1 = (decide (w = 1), false)
  let labels := nativeCenteredExternalLabels β k hk
  let pick := nativeCenteredPlacementSlots β k hk hb
  have hp : ∀ i : Fin 2, pick (.inr (.inr i)) = keep i :=
    (nativeCenteredPlacementSlots_apply β k hk hb).2.2
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let sign (H : Hist) : ℂ := A.wickSign * (contractionHistorySign H.2.val : ℂ)
  let test (H : Hist) (L : ℝ) :=
    let T := s*L
    if hT : 0 < T then
      letI : Fact (0 < T) := ⟨hT⟩
      ∫ᵛ y, nativeCenteredOccupiedHistoryTest D g w L j x τ H.1.val H.2.val pick B W α y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
          (fun i => referenceUV_restoreCoefficient T (U L i))]
    else 0
  have hlim (H : Hist) : ∃ q, Tendsto (test H) atTop (𝓝 q) :=
    tendsto_nativeCenteredOccupiedHistory_pair_of_variation hf D g w j hz x τ pick B W α H 0 U V hU
  choose q hq using hlim
  obtain ⟨ε, hε⟩ := nativeCenteredExteriorPair_uniformSign labels
  let coef : ℂ := if matched then (ε : ℂ) else 0
  have ht : Tendsto (fun L : ℝ => ∑ H : Hist, coef * (sign H * test H L)) atTop
      (𝓝 (∑ H : Hist, coef * (sign H * q H))) :=
    tendsto_finsetSum Finset.univ fun H _ => ((hq H).const_mul (sign H)).const_mul coef
  refine ⟨_, ht.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
  let T := s*L
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  letI : Fact (0 < T) := ⟨hT⟩
  let d := irDim c L
  let z : Fin d := irEquiv c L (⟨(0,0), hn⟩, w)
  let out : Finset (Fin (2*d)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
  let ι := out.orderEmbOfFin (nativeCenteredPairLabels_card z)
  let e := fun l => Pi.basisFun ℂ (Fin (2*d)) (ι l)
  let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
    (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
  let read := nativeOutgoingProbe D g w L (j+1)
  let P (y : Y) (i : Fin (n+1)) (l : Fin (f i)) :=
    packet7C3RetainedPositionProbe c L T amp (β i l) (y i (.inl l))
  let wt (y : Y) := ∏ i, ∏ l, (k i l).elim 1 (fun q => phiGen (P y i l) (ι q))
  let G (y : Y) := read (phiEmbed (gaussianCovarianceJointCumulant C
    (fun i => nativeCenteredPlacedWord c L T amp β k e i (y i))))
  let testF (H : Hist) := nativeCenteredOccupiedHistoryTest D g w L j x τ H.1.val H.2.val pick B W α
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U L i))
  let M := ContinuousLinearMap.mul ℝ ℂ
  have hpoint (y : Y) : wt y * G y = ∑ H : Hist, coef * (sign H * testF H y) := by
    let ext (q : Fin r) := let b := slot (Fin.natAdd (m+m) q); (k b.1 b.2).elim 0 e
    have hExt : ExteriorAlgebra.ιMulti ℂ r ext = (ε : ℂ) • ExteriorAlgebra.ιMulti ℂ 2 e := by
      have he : ext = e ∘ labels := by
        funext q
        have hq := nativeCenteredExternalLabels_apply β k hk hb q
        dsimp only at hq
        dsimp only [ext, Function.comp_apply]
        rw [show k (slot (Fin.natAdd (m+m) q)).1 (slot (Fin.natAdd (m+m) q)).2 =
          some (labels q) from hq]
        rfl
      rw [he]
      exact hε e
    have hwt : wt y = ∏ q, phiGen (P y (keep q).1 (keep q).2) (ι q) := by
      have hw (i : Fin (n+1)) := referenceUV_placedSlots_weight_eq_product k p
        (referenceUV_placedSlotEquiv_apply k hk) (fun i l q => phiGen (P y i l) (ι q)) i
      unfold wt
      simp_rw [hw]
      rw [← Fintype.prod_sigma']
      exact (Fintype.prod_equiv p _ _ (fun q => by rw [p.symm_apply_apply])).symm
    have htest : wt y * read (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)) =
        if matched then read (ExteriorAlgebra.ιMulti ℂ 2 (fun l => P y (keep l).1 (keep l).2)) else 0 := by
      rw [hwt]
      exact nativeCenteredPair_labelWeight_read D g w L j hn α
        (fun l => y (keep l).1 (.inl (keep l).2))
    have hCy := nativeCenteredPlacedCumulant_eq_histories D g w L j x τ β k e hf hb y
    dsimp only at hCy
    change gaussianCovarianceJointCumulant C
      (fun i => nativeCenteredPlacedWord c L T amp β k e i (y i)) = _ at hCy
    let Trees := wickSpanningTrees (V := Fin (n+1))
    let histories (S : Trees) :=
      JetKernelOneStepCompatibleHistories S.val.toList A.blackVertex A.whiteVertex
    have hSum : (∑ H : Hist, coef * (sign H * testF H y)) =
        ∑ S : Trees, ∑ H : histories S, coef * (sign ⟨S,H⟩ * testF ⟨S,H⟩ y) :=
      Fintype.sum_sigma' (fun S (H : histories S) => coef * (sign ⟨S,H⟩ * testF ⟨S,H⟩ y))
    unfold G
    rw [hCy, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_coe_sort Trees, hSum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_coe_sort
      (compatibleContractionHistories S.val.toList A.blackVertex A.whiteVertex)]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [show ExteriorAlgebra.ιMulti ℂ r _ = _ from hExt, map_smul, map_smul, smul_eq_mul]
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k =>
      ∑ l, packet7C3RetainedPositionProbe c L T amp (B h,true) (y (u h).1 (.inl (u h).2)) (phiIdx l false) *
        (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
        packet7C3RetainedPositionProbe c L T amp (W k,false) (y (v k).1 (.inl (v k).2)) (phiIdx l true)
    let R := read (ExteriorAlgebra.ιMulti ℂ 2 (fun l => P y (keep l).1 (keep l).2))
    let J := ∫ p in Set.Icc (fun _ : S.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S.val A.blackVertex A.whiteVertex K p H.val).det
    let E := contractionCovarianceProduct K H.val
    have hF : testF ⟨S,H⟩ y = R * (J * E) := by
      let Y₀ (l : Fin 2) := packet7C3RetainedPositionProbe c L T amp (α l)
        (y (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      have hY : Y₀ = fun l => P y (keep l).1 (keep l).2 := by
        funext l
        dsimp only [Y₀]
        rw [hp l]
      change read (ExteriorAlgebra.ιMulti ℂ 2 Y₀) * (J * E) = R * (J * E)
      rw [hY]
    change wt y * ((sign ⟨S,H⟩ * E * J) *
      ((ε : ℂ) * read (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)))) =
      coef * (sign ⟨S,H⟩ * testF ⟨S,H⟩ y)
    rw [hF]
    rw [show ∀ a b c D E J : ℂ, a * ((b*c*D) * (E * J)) = E * (b*c*D) * (a * J) by
      intros; ring, htest]
    dsimp only [coef]
    split_ifs <;> first | ring | simp
  have hInt (H : Hist) : μ.Integrable (fun y => coef * (sign H * testF H y)) := by
    apply referenceUV_torusRestoreProduct_integrable T (U L)
    exact ((occupiedHistory_continuous D g w L j x τ H.1.val H.1.property H.2.val pick B W α).const_mul
      _).const_mul _
  dsimp only
  rw [dite_eq_left hT, dite_eq_left hn]
  change (∑ H : Hist, coef * (sign H * test H L)) =
    ∫ᵛ y, wt y * G y ∂[M; μ]
  simp_rw [hpoint]
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hInt H)]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hi : μ.Integrable (testF H) := by
    apply referenceUV_torusRestoreProduct_integrable T (U L)
    exact occupiedHistory_continuous D g w L j x τ H.1.val H.1.property H.2.val pick B W α
  rw [referenceUV_pair_const_mul μ _ (hi.const_mul _) _, referenceUV_pair_const_mul μ _ hi _]
  unfold test
  rw [dite_eq_left (show 0 < s*L from hT)]

/-- The outgoing pair of one fixed tuple of genuine restored ordinary
words has a signed limit. The finitely many placements are summed
after identifying each contraction on the same native carrier. -/
theorem tendsto_nativeCenteredPair_wordIntegral_of_variation
    {n : ℕ} {f : Fin (n+1) → ℕ} (hf : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)) :
    let c := packet7InitialRadius D
    let s := c/2
    let amp : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    ∃ v : ℂ, Tendsto (fun L : ℝ =>
      let T := s*L
      if hT : 0 < T then
        letI : Fact (0 < T) := ⟨hT⟩
        let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
          (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
        ∫ᵛ y, nativeOutgoingProbe D g w L (j+1)
          (phiEmbed (gaussianCovarianceJointCumulant C
            (fun i => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (f i)
              (fun l => packet7C3RetainedPositionProbe c L T amp (β i l) (y i (.inl l))))))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
            (fun i => referenceUV_restoreCoefficient T (U L i))]
      else 0) atTop (𝓝 v) := by
  classical
  intro c s amp
  let Places := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let test (k : Places) (L : ℝ) : ℂ :=
    let T := s*L
    if hT : 0 < T then
      letI : Fact (0 < T) := ⟨hT⟩
      if hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L then
        let d := irDim c L
        let z : Fin d := irEquiv c L (⟨(0,0),hn⟩,w)
        let u : Finset (Fin (2*d)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
        let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
        let e := fun l => Pi.basisFun ℂ (Fin (2*d)) (ι l)
        let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
          (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
        let wt y := ∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen
          (packet7C3RetainedPositionProbe c L T amp (β i l) (y i (.inl l))) (ι q))
        ∫ᵛ y, wt y * nativeOutgoingProbe D g w L (j+1)
          (phiEmbed (gaussianCovarianceJointCumulant C
            (fun i => nativeCenteredPlacedWord c L T amp β k.val e i (y i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
            (fun i => referenceUV_restoreCoefficient T (U L i))]
      else 0
    else 0
  have h (k : Places) : ∃ v, Tendsto (test k) atTop (𝓝 v) := by
    by_cases hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .fastBlack
    · exact tendsto_nativeCenteredPlacementHistorySum_of_variation hf D g w j hz x τ β k.val k.property hb U V hU
    refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
    have hT : 0 < s*L := mul_pos (half_pos (packet7Radius_pos D)) hL
    have hn' : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L := hn
    dsimp only [test]
    rw [dite_eq_left hT, dite_eq_left hn']
    letI : Fact (0 < s*L) := ⟨hT⟩
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (U L i))
    let M := ContinuousLinearMap.mul ℝ ℂ
    calc
      (0 : ℂ) = ∫ᵛ _y, (0 : ℂ) ∂[M; μ] := by rw [VectorMeasure.integral_zero]
      _ = _ := by
        refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [nativeCenteredPlacedCumulant_eq_zero_of_unbalanced c L _ amp _ β k.val _ y hb,
          map_zero, map_zero, mul_zero]
  choose v hv using h
  refine ⟨_, (tendsto_finsetSum Finset.univ fun k _ => hv k).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
  have hT : 0 < s*L := mul_pos (half_pos (packet7Radius_pos D)) hL
  letI : Fact (0 < s*L) := ⟨hT⟩
  dsimp only
  rw [dite_eq_left hT]
  have hn' : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L := hn
  simp only [test, dite_eq_left hT, dite_eq_left hn']
  exact (nativeCenteredPair_wordIntegral_eq_uniquePlacementIntegrals D g w L j x τ hn β (U L)).symm

end TiltedIsing.Impl.Reference.Packet7R1
