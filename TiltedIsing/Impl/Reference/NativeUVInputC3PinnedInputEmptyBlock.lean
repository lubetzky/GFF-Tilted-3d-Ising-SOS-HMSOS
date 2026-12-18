-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellCarry
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarryAssembly

/-! # Empty-shell cancellation on specified pinned children -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem placement_emptyBand_eq_zero_of_many
    {b d f q : ℕ} {F Q : Fin b → ℕ} (hb : 2 ≤ b)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (Q i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (V : ∀ i, VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ)
    (he : ∀ i, Even (F i)) :
    nativeUVC3PinnedInputPlacement L hL M h h β κ e t E u V = 0 := by
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩

  let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL h h M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
  have hD : D = 0 := by
    funext x
    dsimp only [D, Pi.zero_apply]
    rw [bandCovariance_self L hL h M, ← referenceUV_bandCovariance_self L hL h M]
    exact referenceUV_torusPlacedCumulant_coord_emptyBand_eq_zero_of_many hb L hL M h
      β κ E he x u
  change ((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (V i))).withDensity
    D (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_torusRetainedSlots _ e t) = 0
  rw [hD, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- With zero covariance, a connected occupied block vanishes for every
choice of its pinned child measures whenever it has at least two children. -/
theorem nativeUVC3PinnedInputShellBlock_emptyBand_eq_zero_of_many
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : 2 ≤ S.card)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (V : let ι := (Fintype.equivFin S).symm
         NativeUVC3PinnedBlockInputs (Fintype.card S)
           (fun i => (ι i).val.2.val) (fun i => layout.sourceOrder (ι i))) :
    nativeUVC3PinnedInputShellBlock L hL M h h S layout u α V = 0 := by
  classical
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  have hb : 2 ≤ b := by simpa only [b, Fintype.card_coe] using hS
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  unfold nativeUVC3PinnedInputShellBlock
  dsimp only
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · rw [ite_eq_right hocc]
  rw [ite_eq_left hocc]
  refine smul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun κ _ => ?_
  by_cases hk : referenceUV_hasUniquePlacementLabels κ
  swap
  · rw [dite_eq_right hk]
  rw [dite_eq_left hk]
  by_cases hα : ∀ l, α l = β (referenceUV_placedSlotEquiv κ hk l).1
      (referenceUV_placedSlotEquiv κ hk l).2.val
  swap
  · rw [ite_eq_right hα]
  rw [ite_eq_left hα]
  exact placement_emptyBand_eq_zero_of_many hb L hL M h β κ
    (referenceUV_placedSlotEquiv κ hk) _ E u (V β) (fun i => (hocc i).2)

end TiltedIsing.Impl.Reference
