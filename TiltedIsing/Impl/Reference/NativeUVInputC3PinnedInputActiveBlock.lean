-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellBlock
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellCarry

/-! # Active placements in a signed occupied-family increment -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem placement_eq_zero_of_unbalanced
    {b d f q : ℕ} {F Q : Fin b → ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (lo hi : ℤ)
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (Q i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (V : ∀ i, VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ)
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite ≠
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) :
    nativeUVC3PinnedInputPlacement L hL M lo hi β κ e t E u V = 0 := by
  let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL lo hi M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
  have hD : D = 0 := by
    funext x
    dsimp only [D, Pi.zero_apply]
    rw [nativeUVC3PlacedCumulant_eq_zero_of_unbalanced L hL M _ β κ E x hc, map_zero]
  change ((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (V i))).withDensity
    D (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_torusRetainedSlots _ e t) = 0
  rw [hD, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Subtracting the empty shell from the common pinned block removes
all-retained placements. The remaining contribution uses balanced colours. -/
theorem nativeUVC3PinnedInputShellBlock_sub_emptyBand
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (lo hi : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let F (i : Fin b) := (ι i).val.2.val
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    ∀ K : NativeUVC3PinnedBlockInputs b F Q,
      let t : Fin q ≃ Σ i, Fin (Q i) := layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
      let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
      let w := (∏ i, ((layout.couplingOrder (ι i)).factorial : ℝ) * ((Q i).factorial : ℝ)) /
        ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
      nativeUVC3PinnedInputShellBlock L hL M lo hi S layout u α K -
        nativeUVC3PinnedInputShellBlock L hL M hi hi S layout u α K =
        if ∀ i, 0 < F i + Q i ∧ Even (F i) then
          w • ∑ β : ∀ i, Fin (F i) → Bool × Bool, ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
            if hκ : referenceUV_hasUniquePlacementLabels κ then
              let e := referenceUV_placedSlotEquiv κ hκ
              if (∀ j, α j = β (e j).1 (e j).2.val) ∧ (¬ ∀ i j, (κ i j).isSome) ∧
                firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
                  firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
                nativeUVC3PinnedInputPlacement L hL M lo hi β κ e t E u (K β)
              else 0
            else 0
        else 0 := by
  classical
  intro b ι F Q K t E w
  letI : Nonempty (Fin b) := ⟨ι.symm ⟨hS.choose, hS.choose_spec⟩⟩
  have hb (l : ℤ) :
      nativeUVC3PinnedInputShellBlock L hL M l hi S layout u α K =
        if ∀ i, 0 < F i + Q i ∧ Even (F i) then
          w • ∑ β : ∀ i, Fin (F i) → Bool × Bool, ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
            if hf : referenceUV_hasUniquePlacementLabels κ then
              let e := referenceUV_placedSlotEquiv κ hf
              if ∀ j, α j = β (e j).1 (e j).2.val then
                nativeUVC3PinnedInputPlacement L hL M l hi β κ e t E u (K β)
              else 0
            else 0
        else 0 := rfl
  rw [hb lo, hb hi]
  by_cases hocc : ∀ i, 0 < F i + Q i ∧ Even (F i)
  swap
  · simp only [ite_eq_right hocc, sub_zero]
  simp only [ite_eq_left hocc, ← smul_sub, ← Finset.sum_sub_distrib]
  apply congrArg (fun v : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => w • v)
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => ?_
  by_cases hf : referenceUV_hasUniquePlacementLabels κ
  swap
  · simp only [dite_eq_right hf, sub_zero]
  simp only [dite_eq_left hf]
  let e := referenceUV_placedSlotEquiv κ hf
  by_cases hcol : ∀ j, α j = β (e j).1 (e j).2.val
  swap
  · simp [hcol, e]
  have hcol' : ∀ j, α j = β ((referenceUV_placedSlotEquiv κ hf) j).1
      ((referenceUV_placedSlotEquiv κ hf) j).2.val := hcol
  simp only [hcol']
  have htrue : ∀ _ : Fin u.card, True := fun _ => True.intro
  simp only [eq_true htrue, ite_true, true_and]
  letI : Decidable (∀ i j, (κ i j).isSome) := Classical.propDecidable _
  have hh := nativeUVC3PlacedPushforward_sub_emptyBand L hL M lo hi β κ E
    (fun i => (hocc i).2) u
    (referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K β i)))
    (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t)
  have hh' : nativeUVC3PinnedInputPlacement L hL M lo hi β κ e t E u (K β) -
    nativeUVC3PinnedInputPlacement L hL M hi hi β κ e t E u (K β) =
      if ∀ i j, (κ i j).isSome then 0 else
        nativeUVC3PinnedInputPlacement L hL M lo hi β κ e t E u (K β) := by
    dsimp only at hh
    simpa only [nativeUVC3PinnedInputPlacement] using hh
  rw [hh']
  by_cases hr : ∀ i j, (κ i j).isSome
  · simp [hr]
  have hres : nativeUVC3PinnedInputPlacement L hL M lo hi β κ e t E u (K β) =
      if firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack then
        nativeUVC3PinnedInputPlacement L hL M lo hi β κ e t E u (K β) else 0 := by
    split
    · rfl
    · rename_i hc
      exact placement_eq_zero_of_unbalanced L hL M lo hi β κ e t E u (K β) hc
  simpa only [ite_eq_right hr, eq_true hr, true_and] using hres

end TiltedIsing.Impl.Reference
