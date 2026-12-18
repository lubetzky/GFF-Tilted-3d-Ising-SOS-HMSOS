-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticPin
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticOccupied
import all TiltedIsing.Impl.Reference.SelectedOrdinaryKineticPin
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import Mathlib.Tactic

/-! # Signed integration of the ordinary kinetic stencil at shell zero -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The kinetic test of one incoming tuple on the actual receiving covariance. -/
@[expose] noncomputable def nativeOrdinaryKineticWord
    {n : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] : ℂ :=
  let c := packet7InitialRadius D
  let t := c/2
  let T := t*L
  let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc))⁻¹
  ∫ᵛ y, nativeKineticTestTwo c L (phiEmbed (gaussianCovarianceJointCumulant
    (Matrix.diagonal (nativeReceivingCovariance D g L j))
    (fun i => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))))))))
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]

/-- The signed contribution of a particular placement. Its four-mode
test is evaluated on one set of exterior pairs and contraction histories. -/
@[expose] noncomputable def nativeOrdinaryKineticPlacement
    {n : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin 2)) (hk : referenceUV_hasUniquePlacementLabels k)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] : ℂ :=
  ∫ᵛ y, nativeKineticTestTwo (packet7InitialRadius D) L
    (nativeOrdinaryRetainedPair D g L j β k hk y)
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient ((packet7InitialRadius D/2)*L) (U i))]

/-- The signed placement integral agrees with the finite sum of the
same signed kinetic histories whose spatial bound uses the first moment. -/
theorem nativeOrdinaryKineticPlacement_eq_histories
    {n : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin 2)) (hk : referenceUV_hasUniquePlacementLabels k)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := (packet7InitialRadius D/2)*L
    let role := referenceUV_torusPlacedRole β k
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    let pick := nativeCenteredPlacementSlots β k hk hb
    let χ (l : Fin m) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
    let ψ (l : Fin m) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
    let α (l : Fin 2) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
    let ε := (nativeCenteredExteriorPair_uniformSign (nativeCenteredExternalLabels β k hk)).choose
    (referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))).Integrable
      (fun y => nativeKineticTestTwo (packet7InitialRadius D) L
        (nativeOrdinaryRetainedPair D g L j β k hk y)) ∧
    nativeOrdinaryKineticPlacement D g L j β k hk U =
      if α 0 = (true,true) ∧ α 1 = (true,false) then
        ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
          ((ε : ℂ) * (A.wickSign * (contractionHistorySign H.2.val : ℂ))) *
            ∫ᵛ y, nativeOrdinaryKineticHistoryTest D g L j H.1.val H.2.val pick χ ψ α y
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
              (fun i => referenceUV_restoreCoefficient T (U i))]
      else 0 := by
  classical
  intro T role m A pick χ ψ α ε
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let F (H : Hist) := nativeOrdinaryKineticHistoryTest D g L j H.1.val H.2.val pick χ ψ α
  let σ (H : Hist) := (ε : ℂ) * (A.wickSign * (contractionHistorySign H.2.val : ℂ))
  have hα (q : Fin 2) : α q = β (referenceUV_placedSlotEquiv k hk q).1
      (referenceUV_placedSlotEquiv k hk q).2.val := by
    unfold α
    rw [(nativeCenteredPlacementSlots_apply β k hk hb).2.2 q]
  have he : ((β (referenceUV_placedSlotEquiv k hk 0).1 (referenceUV_placedSlotEquiv k hk 0).2.val =
      (true,true)) ∧ (β (referenceUV_placedSlotEquiv k hk 1).1 (referenceUV_placedSlotEquiv k hk 1).2.val =
      (true,false))) ↔ α 0 = (true,true) ∧ α 1 = (true,false) := by rw [hα 0, hα 1]
  by_cases h : α 0 = (true,true) ∧ α 1 = (true,false)
  · rw [ite_eq_left h]
    have hi (H : Hist) : μ.Integrable (F H) :=
      referenceUV_torusRestoreProduct_integrable T U _
        (nativeOrdinaryKineticHistory_test_laws D g L hL j hMode H.1.val H.1.property
          H.2.val pick χ ψ α).1
    have hp (y : Y) : nativeKineticTestTwo (packet7InitialRadius D) L
        (nativeOrdinaryRetainedPair D g L j β k hk y) = ∑ H : Hist, σ H * F H y := by
      unfold nativeOrdinaryRetainedPair
      dsimp only
      rw [dite_eq_left hb]
      rw [ite_eq_left (he.mpr h)]
      simp only [map_sum, map_smul, smul_eq_mul]
      let Trees := wickSpanningTrees (V := Fin (n+1))
      let histories (S : Trees) :=
        JetKernelOneStepCompatibleHistories S.val.toList A.blackVertex A.whiteVertex
      have hSum : (∑ H : Hist, σ H * F H y) =
          ∑ S : Trees, ∑ H : histories S, σ ⟨S,H⟩ * F ⟨S,H⟩ y :=
        Fintype.sum_sigma' (fun S (H : histories S) => σ ⟨S,H⟩ * F ⟨S,H⟩ y)
      rw [hSum, ← Finset.sum_coe_sort (wickSpanningTrees (V := Fin (n+1)))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_coe_sort (compatibleContractionHistories S.val.toList A.blackVertex A.whiteVertex)]
      refine Finset.sum_congr rfl fun H _ => ?_
      let r := firstTreeRoleCount role .external
      let slot := (jetKernelOneStepInputEnum f).symm ∘ firstTreeBalancedRoleEnum role hb
      have hu (l : Fin m) : pick (.inl l) = slot (Fin.castAdd r (Fin.castAdd m l)) :=
        (nativeCenteredPlacementSlots_apply β k hk hb).1 l
      have hv (l : Fin m) : pick (.inr (.inl l)) = slot (Fin.castAdd r (Fin.natAdd m l)) :=
        (nativeCenteredPlacementSlots_apply β k hk hb).2.1 l
      have hw (l : Fin 2) : pick (.inr (.inr l)) =
          ⟨(referenceUV_placedSlotEquiv k hk l).1, (referenceUV_placedSlotEquiv k hk l).2.val⟩ :=
        (nativeCenteredPlacementSlots_apply β k hk hb).2.2 l
      let q : Fin m ⊕ (Fin m ⊕ Fin 2) → JetKernelOneStepInputSlots f :=
        Sum.elim (fun l => slot (Fin.castAdd r (Fin.castAdd m l)))
          (Sum.elim (fun l => slot (Fin.castAdd r (Fin.natAdd m l)))
            (fun l => ⟨(referenceUV_placedSlotEquiv k hk l).1, (referenceUV_placedSlotEquiv k hk l).2.val⟩))
      have hPick : (⇑pick) = q := by
        funext l
        rcases l with l | l
        · exact hu l
        rcases l with l | l
        · exact hv l
        · exact hw l
      dsimp only [F, σ, nativeOrdinaryKineticHistoryTest, χ, ψ, α]
      rw [hPick]
      dsimp only [q, Sum.elim_inl, Sum.elim_inr]
      let c := packet7InitialRadius D
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc))⁻¹
      let P (l : JetKernelOneStepInputSlots f) (color : Bool × Bool) :=
        packet7C3RetainedPositionProbe c L T a color (y l.1 (.inl l.2))
      let b (l : Fin m) := slot (Fin.castAdd r (Fin.castAdd m l))
      let v (l : Fin m) := slot (Fin.castAdd r (Fin.natAdd m l))
      let Z : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun l p => ∑ a',
        P (b l) ((β (b l).1 (b l).2).1,true) (phiIdx a' false) *
          nativeReceivingCovariance D g L j a' *
          P (v p) ((β (v p).1 (v p).2).1,false) (phiIdx a' true)
      let e (l : Fin 2) : JetKernelOneStepInputSlots f :=
        ⟨(referenceUV_placedSlotEquiv k hk l).1, (referenceUV_placedSlotEquiv k hk l).2.val⟩
      let O := nativeKineticTestTwo c L (ExteriorAlgebra.ιMulti ℂ 2
        (fun l => P (e l) (β (e l).1 (e l).2)))
      let R := ∫ p in Set.Icc (fun _ : S.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S.val A.blackVertex A.whiteVertex Z p H.val).det
      let E := contractionCovarianceProduct Z H.val
      let sign := ((ε : ℂ) * (A.wickSign * (contractionHistorySign H.val : ℂ)))
      change (sign * E * R) * O = sign * (O * (R * E))
      ac_rfl
    have hInt : μ.Integrable (fun y =>
        nativeKineticTestTwo (packet7InitialRadius D) L (nativeOrdinaryRetainedPair D g L j β k hk y)) := by
      simp_rw [hp]
      exact VectorMeasure.Integrable.fun_finsetSum _ (fun H _ => (hi H).const_mul _)
    refine ⟨hInt, ?_⟩
    unfold nativeOrdinaryKineticPlacement
    simp_rw [hp]
    rw [VectorMeasure.integral_finsetSum _ (fun H _ => (hi H).const_mul _)]
    exact Finset.sum_congr rfl fun H _ => referenceUV_pair_const_mul μ _ (hi H) _
  · rw [ite_eq_right h]
    unfold nativeOrdinaryKineticPlacement nativeOrdinaryRetainedPair
    simp only [hb, dite_eq_left, ite_eq_right (fun h' => h (he.mp h')), map_zero,
      VectorMeasure.integral_zero, and_true]
    exact integrable_zero _ _ _

end TiltedIsing.Impl.Reference.Packet7R1
