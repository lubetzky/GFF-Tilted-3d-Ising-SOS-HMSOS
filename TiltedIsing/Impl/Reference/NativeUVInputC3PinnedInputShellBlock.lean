-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation

/-! # Native shell contractions with replaced pinned inputs -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Pinned measures with the degrees and colorings of a single occupied family. -/
abbrev NativeUVC3PinnedBlockInputs (b : ℕ) (F Q : Fin b → ℕ) :=
  ∀ (_β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin b),
    VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ

/-- The restored native shell placement for specified incoming measures.
The band, exterior coefficient and output map are shared by both input families. -/
noncomputable def nativeUVC3PinnedInputPlacement
    {b d f q : ℕ} {F Q : Fin b → ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (ambient : ℕ) (lo hi : ℤ)
    (β : ∀ i, Fin (F i) → Bool × Bool)
    (κ : ∀ i, Fin (F i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i))
    (t : Fin q ≃ Σ i, Fin (Q i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (V : ∀ i, VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  let D (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL lo hi ambient)
      (fun i => referenceUV_torusPlacedWord L hL ambient β κ E i (x i)))
  ((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (V i))).withDensity
    D (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t)

/-- The occupied-family shell contraction with a specified pinned input at each block.
The placement constraints and factorials are those of the native shell. -/
noncomputable def nativeUVC3PinnedInputShellBlock
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (ambient : ℕ) (lo hi : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (K : let ι := (Fintype.equivFin S).symm
         NativeUVC3PinnedBlockInputs (Fintype.card S)
           (fun i => (ι i).val.2.val) (fun i => layout.sourceOrder (ι i))) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let t : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  exact if ∀ i, 0 < F i + Q i ∧ Even (F i) then
    w • ∑ β : ∀ i, Fin (F i) → Bool × Bool, ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
      if hκ : referenceUV_hasUniquePlacementLabels κ then
        let e := referenceUV_placedSlotEquiv κ hκ
        if ∀ a, α a = β (e a).1 (e a).2.val then
          nativeUVC3PinnedInputPlacement L hL ambient lo hi β κ e t E u (K β)
        else 0
      else 0
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- Using the actual pinned native children recovers the existing occupied-family
contraction on the same Fourier carrier. -/
theorem nativeUVC3TopShellBlockContraction_eq_pinnedInputShellBlock
    {r q B d : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (M ambient hi : ℕ) (lo : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let F (i : Fin b) := (ι i).val.2.val
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let v := nativeUVTorusPotential L width hL hw
    ∀ ho : ∀ i, 0 < F i + Q i ∧ Even (F i),
      let K (β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin b) :=
        nativeUVC3TopCoefficient L width hL hw top hi M (layout.couplingOrder (ι i))
          (χ ∘ layout.sourceLabels (ι i)) (β i) (finSumFinEquiv.symm ⟨0, (ho i).1⟩)
      nativeUVC3TopShellBlockContraction L hL top M ambient lo hi v S layout χ u α =
        nativeUVC3PinnedInputShellBlock L hL ambient lo hi S layout u α K := by
  classical
  intro b ι F Q v ho K
  let w := (∏ i : Fin b, ((layout.couplingOrder (ι i)).factorial : ℝ) *
      ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  have hrest (β : ∀ i, Fin (F i) → Bool × Bool) :
      (fun i => nativeUVC3TopFullCoefficient (r := layout.couplingOrder (ι i))
        L hL v top hi M (χ ∘ layout.sourceLabels (ι i)) (β i)
        (finSumFinEquiv.symm ⟨0, (ho i).1⟩)) =
      fun i => referenceUV_restoreCoefficient L (K β i) := by
    funext i
    letI : Nonempty (Fin (layout.couplingOrder (ι i) + Q i)) :=
      ⟨⟨0, layout.occupied (ι i)⟩⟩
    exact nativeUVC3TopFullCoefficient_eq_restoreCoefficient L hL width hw hv top hi M
      (χ ∘ layout.sourceLabels (ι i)) (β i) (finSumFinEquiv.symm ⟨0, (ho i).1⟩)
  unfold nativeUVC3TopShellBlockContraction nativeUVC3PinnedInputShellBlock
  dsimp only
  rw [dite_eq_left ho, ite_eq_left ho]
  apply congrArg (fun μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => w • μ)
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => ?_
  by_cases hκ : referenceUV_hasUniquePlacementLabels κ
  · simp only [dite_eq_left hκ]
    by_cases hα : ∀ a, α a = β (referenceUV_placedSlotEquiv κ hκ a).1
        (referenceUV_placedSlotEquiv κ hκ a).2.val
    · simp only [ite_eq_left hα, nativeUVC3PinnedInputPlacement]
      rw [hrest β]
    · simp only [ite_eq_right hα]
  · simp only [dite_eq_right hκ]

/-- A common native placement telescopes into terms with one signed child difference. -/
theorem nativeUVC3PinnedInputPlacement_sub_eq_sum
    {b d f q : ℕ} {F Q : Fin b → ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (ambient : ℕ) (lo hi : ℤ)
    (β : ∀ i, Fin (F i) → Bool × Bool)
    (κ : ∀ i, Fin (F i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i))
    (t : Fin q ≃ Σ i, Fin (Q i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (K J : ∀ i, VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation] :
    let P := nativeUVC3PinnedInputPlacement L hL ambient lo hi β κ e t E u
    P K - P J = ∑ l : Fin b, P (fun i =>
      if i = l then K i - J i else if i < l then K i else J i) := by
  intro P
  unfold P nativeUVC3PinnedInputPlacement
  apply referenceUV_torusRestoreWeightedPushforward_sub_eq_sum
  exact placedCumulant_continuous L hL ambient (-nativeUVC3BandCovariance L hL lo hi ambient)
    β κ E ((monomialBasis d).coord u)

set_option backward.isDefEq.respectTransparency false in
/-- The same signed telescoping holds for the entire occupied family with
its original polarization factor and color constraints. -/
theorem nativeUVC3PinnedInputShellBlock_sub_eq_sum
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (ambient : ℕ) (lo hi : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let F (i : Fin b) := (ι i).val.2.val
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    ∀ K J : NativeUVC3PinnedBlockInputs b F Q,
      (∀ β i, IsFiniteMeasure (K β i).variation) →
      (∀ β i, IsFiniteMeasure (J β i).variation) →
      let A := nativeUVC3PinnedInputShellBlock L hL ambient lo hi S layout u α
      A K - A J = ∑ l : Fin b, A (fun β i =>
        if i = l then K β i - J β i else if i < l then K β i else J β i) := by
  classical
  intro b ι F Q K J hK hJ A
  let t : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let w := (∏ i : Fin b, ((layout.couplingOrder (ι i)).factorial : ℝ) *
      ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  let Z (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin u.card))
      (K' : NativeUVC3PinnedBlockInputs b F Q) :
      VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ :=
    if hκ : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hκ
      if ∀ a, α a = β (e a).1 (e a).2.val then
        nativeUVC3PinnedInputPlacement L hL ambient lo hi β κ e t E u (K' β)
      else 0
    else 0
  let W (l : Fin b) : NativeUVC3PinnedBlockInputs b F Q :=
    fun β i => if i = l then K β i - J β i else if i < l then K β i else J β i
  have hA (K' : NativeUVC3PinnedBlockInputs b F Q) :
      A K' = if ∀ i, 0 < F i + Q i ∧ Even (F i) then
        w • ∑ β, ∑ κ, Z β κ K' else 0 := rfl
  change A K - A J = ∑ l, A (W l)
  simp only [hA]
  by_cases ho : ∀ i, 0 < F i + Q i ∧ Even (F i)
  · simp only [ite_eq_left ho, ← Finset.smul_sum, ← smul_sub, ← Finset.sum_sub_distrib]
    apply congrArg (fun μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => w • μ)
    rw [Finset.sum_comm (f := fun (l : Fin b) (β : ∀ i, Fin (F i) → Bool × Bool) =>
      ∑ κ, Z β κ (W l))]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm (f := fun (l : Fin b) κ => Z β κ (W l))]
    refine Finset.sum_congr rfl fun κ _ => ?_
    unfold Z
    by_cases hκ : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hκ]
      by_cases hα : ∀ a, α a = β (referenceUV_placedSlotEquiv κ hκ a).1
          (referenceUV_placedSlotEquiv κ hκ a).2.val
      · simp only [ite_eq_left hα]
        letI (i : Fin b) := hK β i
        letI (i : Fin b) := hJ β i
        exact nativeUVC3PinnedInputPlacement_sub_eq_sum L hL ambient lo hi β κ
          (referenceUV_placedSlotEquiv κ hκ) t E u (K β) (J β)
      · simp only [ite_eq_right hα, sub_zero, Finset.sum_const_zero]
    · simp only [dite_eq_right hκ, sub_zero, Finset.sum_const_zero]
  · simp only [ite_eq_right ho, sub_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference
