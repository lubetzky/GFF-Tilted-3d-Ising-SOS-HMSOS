-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusConnectedMaskedRead
public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import Mathlib.Tactic

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem wardRetainedSubset_nonemptyCoord_eq_zero_of_bad
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {r : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (y : ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u ≠ ∅) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let V i l := nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let read := (basis _).coord u
    let word (K : ∀ i, Finset (Fin (f i))) i := ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ K i then (0, phiGen (V i l)) else
        (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    ∀ K, ¬ (0 < ∑ i, (K i).card ∧ NativePositionSlotsBalanced β K) →
      read (phiEmbed (gaussianCovarianceJointCumulant C (word K))) = 0 := by
  classical
  intro c T a C dir V read word K hK
  let y₀ (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  let obs := read.comp phiEmbed.toLinearMap
  let val (K : ∀ i, Finset (Fin (f i))) := obs (gaussianCovarianceJointCumulant C (word K))
  change val K = 0
  let p := Classical.choice (centeredProjected_placement_exists K)
  by_cases hb : NativePositionSlotsBalanced β K
  · have hZero : (∑ i, (K i).card) = 0 := Nat.eq_zero_of_not_pos (fun h => hK ⟨h,hb⟩)
    have hExt : firstTreeRoleCount (referenceUV_torusPlacedRole β p.val) .external = 0 := by
      have h := Fintype.card_congr (nativeCenteredExternalLabels β p.val p.property.1)
      have hh : firstTreeRoleCount (referenceUV_torusPlacedRole β p.val) .external =
          ∑ i, (K i).card := by simpa only [Fintype.card_fin] using h
      exact hh.trans hZero
    have h := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs K
      p.val p.property.1 p.property.2 hb y₀
    change obs (gaussianCovarianceJointCumulant C (word K)) = _
    rw [show gaussianCovarianceJointCumulant C (word K) = _ from h, map_smul]
    have hRead : obs 1 = 0 := by
      change (basis _).coord u (phiEmbed 1) = 0
      rw [map_one, ← basis_empty, coord_basis, ite_eq_right (Ne.symm hu)]
    have hW {t : ℕ} (ht : t = 0) (z : Fin t → GeneratorSpace (irDim c L)) :
        ExteriorAlgebra.ιMulti ℂ t z = 1 := by
      subst t
      exact ExteriorAlgebra.ιMulti_zero_apply z
    rw [hW hExt, hRead, smul_zero]
  · let E (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
      let v := referenceUV_placedSlotEquiv p.val p.property.1 l
      phiGen (V v.1 v.2.val)
    have hy := funext fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir K p.val
      p.property.1 p.property.2 y₀ i
    change (fun i => nativeOrdinaryPlacedJetWord c L T a β dir p.val E i (y₀ i)) = word K at hy
    unfold val
    rw [← hy, nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a C β p.val dir E y₀ hb,
      map_zero]

private theorem sum_ward_retained_subsets
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l)) (β : ∀ l, Fin (f l) → Bool × Bool)
    (val : (∀ i, Finset (Fin (f i))) → ℂ)
    (hBad : ∀ K, ¬ (0 < ∑ i, (K i).card ∧ NativePositionSlotsBalanced β K) → val K = 0) :
    (∑ K, val K) = ∑ K : NativePositionRetainedSubset f β, val K.slots := by
  classical
  let valid (K : ∀ i, Finset (Fin (f i))) :=
    0 < ∑ i, (K i).card ∧ NativePositionSlotsBalanced β K
  have hZero : (∑ K : {K // ¬ valid K}, val K.val) = 0 :=
    Finset.sum_eq_zero fun K _ => hBad K.val K.property
  rw [← Fintype.sum_subtype_add_sum_subtype valid val, hZero, add_zero]
  let e : {K // valid K} ≃ NativePositionRetainedSubset f β :=
    { toFun := nativePositionRetainedSubsetOfSlots hf β
      invFun := fun K => ⟨K.slots, K.positive, K.balanced⟩
      left_inv := fun K => Subtype.ext rfl
      right_inv := by rintro ⟨K, hp, he, hb⟩; rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- On an exterior coordinate of positive degree, the native cumulant
is the sum over its positive balanced placements. The all-fast placement
contributes to the separate scalar series. -/
theorem wardPositiveCumulant_eq_sum_retainedSubsets
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {r : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (y : ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u ≠ ∅) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let V i l := nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let X i := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let read := (basis _).coord u
    let word (K : ∀ i, Finset (Fin (f i))) i := ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      if l ∈ K i then (0, phiGen (V i l)) else
        (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i))))) =
      ∑ K : NativePositionRetainedSubset f β,
        read (phiEmbed (gaussianCovarianceJointCumulant C (word K.slots))) := by
  classical
  intro c T a C dir V X read word
  let y₀ (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  let obs := read.comp phiEmbed.toLinearMap
  let val (K : ∀ i, Finset (Fin (f i))) := obs (gaussianCovarianceJointCumulant C (word K))
  let valid (K : ∀ i, Finset (Fin (f i))) :=
    0 < ∑ i, (K i).card ∧ NativePositionSlotsBalanced β K
  have hExpand := nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum c L T a C β dir y₀
  change gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i))) =
    ∑ K, gaussianCovarianceJointCumulant C (word K) at hExpand
  have hSum : obs (∑ K : ∀ i, Finset (Fin (f i)), gaussianCovarianceJointCumulant C (word K)) =
      ∑ K : ∀ i, Finset (Fin (f i)), val K := map_sum obs _ _
  have hBad (K : ∀ i, Finset (Fin (f i))) (hK : ¬ valid K) : val K = 0 :=
    wardRetainedSubset_nonemptyCoord_eq_zero_of_bad D g j L hf β dirs y u hu K hK
  exact (congrArg obs hExpand).trans (hSum.trans (sum_ward_retained_subsets hf β val hBad))

end TiltedIsing.Impl.RG.Weak51.WardMerger
