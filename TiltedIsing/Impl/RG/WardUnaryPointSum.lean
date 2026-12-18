-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedWord
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
public import TiltedIsing.Impl.Reference.SquareChartUnarySplit
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import Mathlib.Tactic

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem wardUnaryProperSlotSums {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool)
    (F : Finset (Fin f) → ℂ) (hEmpty : F ∅ = 0)
    (hUnbalanced : ∀ S, ¬ NativePositionSlotsBalanced (fun _ : Fin 1 => β) (fun _ => S) → F S = 0) :
    (∑ K : NativePositionProperUnarySubset β, F (K.val.slots 0)) =
      ∑ S : NativeUnarySubset f, F S.val := by
  classical
  let good (S : NativeUnarySubset f) := 0 < S.val.card ∧
    NativePositionSlotsBalanced (fun _ : Fin 1 => β) (fun _ => S.val)
  let e : {S // good S} ≃ NativePositionProperUnarySubset β := by
    let makeSubset (S : {S // good S}) : NativePositionRetainedSubset
        (fun _ : Fin 1 => f) (fun _ => β) :=
      nativePositionRetainedSubsetOfSlots (fun _ : Fin 1 => hf) (fun _ => β)
        ⟨fun _ => S.val.val, by
          simpa only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
            using S.property.1, S.property.2⟩
    have hto (S : {S // good S}) : 0 < (makeSubset S).pairs := by
      have hCount := (makeSubset S).pairs_add_degree
      have hDegree := (makeSubset S).degree_eq
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hCount hDegree
      change (makeSubset S).degree = S.val.val.card at hDegree
      have hlt := S.val.property.1
      omega
    let inv (K : NativePositionProperUnarySubset β) : NativeUnarySubset f := by
      have hCount := K.val.pairs_add_degree
      have hDegree := K.val.degree_eq
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hCount hDegree
      refine ⟨K.val.slots 0, ?_, hDegree ▸ K.val.degree_even⟩
      have h := K.property
      omega
    have hinv (K : NativePositionProperUnarySubset β) : good (inv K) := by
      have hSlots : (fun _ : Fin 1 => (inv K).val) = K.val.slots :=
        funext fun i => congrArg K.val.slots (Fin.eq_zero i).symm
      refine ⟨?_, hSlots.symm ▸ K.val.balanced⟩
      have h := K.val.positive
      simpa only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using h
    refine ⟨fun S => ⟨makeSubset S, hto S⟩, fun K => ⟨inv K, hinv K⟩, fun _ => rfl, ?_⟩
    intro K
    apply Subtype.ext
    apply NativePositionRetainedSubset.eq_of_slots_eq
    funext i
    exact congrArg K.val.slots (Fin.eq_zero i).symm
  rw [← e.sum_comp (fun K => F (K.val.slots 0))]
  rw [← Fintype.sum_subtype_add_sum_subtype good (fun S => F S.val)]
  have hBad (S : {S // ¬ good S}) : F S.val.val = 0 := by
    by_cases hS : 0 < S.val.val.card
    · exact hUnbalanced _ (fun hB => S.property ⟨hS, hB⟩)
    · rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hS), hEmpty]
  rw [Finset.sum_eq_zero (fun S _ => hBad S), add_zero]
  rfl

/-- At fixed incoming positions, the positive-degree unary update sums
exactly the proper balanced subsets used by the rooted engineering mass. -/
theorem wardUnaryProperSubset_pointSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (Fin 2)) (y : Fin f → ℝ × ℝ)
    (test : Field D L →ₗ[ℂ] ℂ) (hTest : test 1 = 0) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let v (i : Fin f) := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (y i)
    let w (i : Fin f) := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (y i)
    let C := nativeReceivingCovariance D g L j
    let X := ExteriorAlgebra.ιMulti ℂ f v
    let subset (S : Finset (Fin f)) := gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
        (fun l => if l ∈ S then (0, phiGen (v l)) else (w l, 0)))
    (∑ K : NativePositionProperUnarySubset β, test (phiEmbed (subset (K.val.slots 0)))) =
      test (partialWick C (substitute X) - X) := by
  classical
  intro c T a E v w C X subset
  have hEmpty : test (phiEmbed (subset ∅)) = 0 := by
    let G := GeneratorSpace (irDim c L)
    let u := ExteriorAlgebra.ιMulti ℂ f w
    let inl := ExteriorAlgebra.map (LinearMap.inl ℂ G G)
    let inr := ExteriorAlgebra.map (LinearMap.inr ℂ G G)
    have hWord : (ExteriorAlgebra.ιMulti ℂ f (fun l => (w l, (0 : G)))) = inl u := by
      rw [show inl u = ExteriorAlgebra.map (LinearMap.inl ℂ G G) (ExteriorAlgebra.ιMulti ℂ f w) from rfl,
        ExteriorAlgebra.map_apply_ιMulti]
      rfl
    simp only [subset, Finset.notMem_empty, ite_false, hWord, gaussianCovarianceJointCumulant,
      gaussianJointCumulant_singleton, externalCovarianceFunctional_doubled]
    rw [← mul_one (inl u), ← map_one inr, externalCovarianceFunctional_separated,
      map_smul, map_one, map_smul, hTest, smul_zero]
  have hUnbalanced (S : Finset (Fin f))
      (hB : ¬ NativePositionSlotsBalanced (fun _ : Fin 1 => β) (fun _ => S)) :
      test (phiEmbed (subset S)) = 0 := by
    let k := Classical.choice (centeredProjected_placement_exists (fun _ : Fin 1 => S))
    let x : Fin 1 → (Fin f ⊕ Fin 0) → ℝ × ℝ := fun _ => Sum.elim y Fin.elim0
    let β' : Fin 1 → Fin f → Bool × Bool := fun _ => β
    let ds : Fin 1 → Fin f → List (ℝ × ℝ) := fun _ l => (dirs l).map E
    let pick (l : Fin (∑ _ : Fin 1, S.card)) : JetKernelOneStepInputSlots (fun _ : Fin 1 => f) :=
      let z := referenceUV_placedSlotEquiv k.val k.property.1 l
      ⟨z.1,z.2.val⟩
    let testSlot (l : Fin (∑ _ : Fin 1, S.card)) := phiGen (v (pick l).2)
    have hWords (i : Fin 1) :=
      labelledRetainedPlaced_word_eq_subset c L T a β' ds (fun _ => S) k.val
        k.property.1 k.property.2 x i
    have hZ := nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a (Matrix.diagonal C)
      β' k.val ds testSlot x hB
    have hWord (i : Fin 1) : nativeOrdinaryPlacedJetWord c L T a β' ds k.val testSlot i (x i) =
        ExteriorAlgebra.ιMulti ℂ f (fun l => if l ∈ S then (0, phiGen (v l)) else (w l, 0)) :=
      hWords i
    simp_rw [hWord] at hZ
    change subset S = 0 at hZ
    simp only [hZ, map_zero]
  rw [wardUnaryProperSlotSums hf β (fun S => test (phiEmbed (subset S))) hEmpty hUnbalanced]
  rw [← map_sum test]
  exact congrArg test (nativeSquareUnary_properSubsets_eq_partialWick_sub D g j L hf β dirs y)

end TiltedIsing.Impl.RG.Weak51.WardMerger
