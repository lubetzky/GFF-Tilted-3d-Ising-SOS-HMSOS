-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockSlots
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementAmbient
import Mathlib.Tactic

/-! # Connected spatial contraction of polarized torus blocks

At fixed coupling and source order, a family of disjoint occupied
blocks fixes the labels of the incoming coefficients. Placing their
surviving generators gives a signed product-measure pushforward for
each compatible placement, including repeated position coordinates.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The spatial shell contraction for one compatible family of
polarized blocks. The fermion letters are matched before taking
the sum of pushforwards, so the measure is independent of the probes
used to test it. The product of the incoming factorials restores
polarization and the outgoing factorials undo it. -/
@[expose] noncomputable def referenceUV_torusShellBlockContraction
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (s n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let k := h + (s : ℤ)
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  exact if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
    w • ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
        if hκ : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hκ
          if ∀ a, α a = β (e a).1 (e a).2.val then
            let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
            let τ := referenceUV_coefficientProduct (fun i =>
              referenceUV_torusRestoredCoefficient (r := R i) L hL v (χ' i) (β i) M k n (j i))
            let D := fun (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) =>
              (monomialBasis d).coord u (gaussianCovarianceJointCumulant
                (-referenceUV_bandCovariance L hL h k M)
                (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
            (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
              (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
          else 0
        else 0
  else 0

/-- At fixed order the connected spatial shell measure is a finite
sum over all disjoint occupied families. The bare order bounds the
exterior degrees, independently of the ambient Fourier space. -/
@[expose] noncomputable def referenceUV_torusConnectedShellContraction
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (s n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let I := ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))
  let A := (Finset.univ : Finset I).powerset.filter (fun S =>
    referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))) =
      referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S))
  exact ∑ S ∈ A.attach, referenceUV_torusShellBlockContraction L hL M h s n v S.val
    (referenceUV_incomingBlockEnumeration S.val (Finset.mem_filter.mp S.property).2) χ u α

set_option backward.isDefEq.respectTransparency false in
/-- The complete contraction for a fixed polarized block family
depends on the two bands and retains the same spatial measure when
the ambient space is enlarged. -/
theorem referenceUV_torusShellBlockContraction_eq_of_ambient
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M M' : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M) (hM' : h + (s : ℤ) + (n : ℤ) ≤ M')
    (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    referenceUV_torusShellBlockContraction L hL M h s n v S layout χ u α =
      referenceUV_torusShellBlockContraction L hL M' h s n v S layout χ u α := by
  classical
  unfold referenceUV_torusShellBlockContraction
  dsimp only
  split
  · apply congrArg (fun W : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => (_ : ℝ) • W)
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => ?_
    by_cases hk : referenceUV_hasUniquePlacementLabels κ
    · simp only [dif_pos hk]
      split
      · exact referenceUV_torusPlacedContraction_eq_of_ambient L hL M M' h s n hM hM' v
          _ _ β _ κ _ _ _
      · rfl
    · simp only [dif_neg hk]
  · rfl

/-- Fourier tests on increasing carriers read one fixed shell
contraction measure at the prescribed coupling and source order. -/
theorem referenceUV_torusConnectedShellContraction_eq_of_ambient
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M M' : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M) (hM' : h + (s : ℤ) + (n : ℤ) ≤ M')
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    referenceUV_torusConnectedShellContraction (r := r) L hL M h s n v χ u α =
      referenceUV_torusConnectedShellContraction (r := r) L hL M' h s n v χ u α := by
  classical
  unfold referenceUV_torusConnectedShellContraction
  exact Finset.sum_congr rfl fun S _ =>
    referenceUV_torusShellBlockContraction_eq_of_ambient L hL M M' h s n hM hM' v
      S.val _ χ u α

end TiltedIsing.Impl.RG
