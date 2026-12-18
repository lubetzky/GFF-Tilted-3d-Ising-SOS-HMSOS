-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
public import TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation

/-! # Telescoping the occupied C.3 blocks on a common carrier -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The actual occupied-block difference on the common carrier is
the sum of the signed contractions with one differenced incoming
coefficient. The original polarization factor multiplies the sum. -/
theorem nativeUVC3TopShellBlockContraction_sub_eq_sum_differenced
    {r q B d : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top top' : NativeUVC3TopDilation) (M M' ambient h : ℕ) (lo : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let T := layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ fun a => u.orderEmbOfFin rfl a
    let v := nativeUVTorusPotential L width hL hw
    let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    ∀ ho : ∀ i, 0 < F i + Q i ∧ Even (F i),
      let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0,(ho i).1⟩
      let K top M (β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin b) :=
        nativeUVC3TopCoefficient L width hL hw top h M (R i) (χ' i) (β i) (j i)
      let W (β : ∀ i, Fin (F i) → Bool × Bool) (l i : Fin b) :=
        if i = l then K top' M' β i - K top M β i
        else if i < l then K top' M' β i else K top M β i
      let D (β : ∀ i, Fin (F i) → Bool × Bool)
          (κ : ∀ i, Fin (F i) → Option (Fin u.card))
          (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) :=
        (monomialBasis d).coord u
          (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL lo h ambient)
            (fun i => referenceUV_torusPlacedWord L hL ambient β κ E i (x i)))
      nativeUVC3TopShellBlockContraction L hL top' M' ambient lo h v S layout χ u α -
        nativeUVC3TopShellBlockContraction L hL top M ambient lo h v S layout χ u α =
        w • ∑ β, ∑ κ, if hκ : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hκ
          if ∀ a, α a = β (e a).1 (e a).2.val then
            ∑ l : Fin b, ((referenceUV_coefficientProduct
              (fun i => referenceUV_restoreCoefficient L (W β l i))).withDensity
              (D β κ) (ContinuousLinearMap.mul ℝ ℂ)).map
                (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
          else 0
        else 0 := by
  classical
  intro b ι R Q F T χ' E v w ho j K W D
  have labels (i : Fin b) : Nonempty (Fin (R i+Q i)) :=
    ⟨⟨0, layout.occupied (ι i)⟩⟩
  have hfin (top : NativeUVC3TopDilation) (N : ℕ)
      (β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin b) :
      IsFiniteMeasure (K top N β i).variation :=
    topCoefficient_finiteVariation L hL width hw hv top h N (χ' i) (β i) (j i)
  unfold nativeUVC3TopShellBlockContraction
  dsimp only
  rw [dite_eq_left ho, dite_eq_left ho]
  change w • _ - w • _ = _
  rw [← smul_sub]
  apply congrArg (fun μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ => w • μ)
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ _ => ?_
  by_cases hκ : referenceUV_hasUniquePlacementLabels κ
  · simp only [dite_eq_left hκ]
    let e := referenceUV_placedSlotEquiv κ hκ
    by_cases hα : ∀ a, α a = β (referenceUV_placedSlotEquiv κ hκ a).1
        (referenceUV_placedSlotEquiv κ hκ a).2.val
    · simp only [ite_eq_left hα]
      have hrest (top : NativeUVC3TopDilation) (N : ℕ) :
          (fun i : Fin b => nativeUVC3TopFullCoefficient (r := R i) L hL v top h N
            (χ' i) (β i) (j i)) =
          fun i => referenceUV_restoreCoefficient L (K top N β i) := by
        funext i
        exact nativeUVC3TopFullCoefficient_eq_restoreCoefficient L hL width hw hv top h N
          (χ' i) (β i) (j i)
      rw [hrest top' M', hrest top M]
      have hD : Continuous (D β κ) := placedCumulant_continuous L hL ambient
        (-nativeUVC3BandCovariance L hL lo h ambient) β κ E ((monomialBasis d).coord u)
      have finiteUpper (i : Fin b) : IsFiniteMeasure (K top' M' β i).variation := hfin _ _ _ _
      have finiteLower (i : Fin b) : IsFiniteMeasure (K top M β i).variation := hfin _ _ _ _
      exact referenceUV_torusRestoreWeightedPushforward_sub_eq_sum L (K top' M' β)
        (K top M β) (D β κ) hD (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
    · simp only [ite_eq_right hα, sub_zero]
  · simp only [dite_eq_right hκ, sub_zero]

end TiltedIsing.Impl.Reference
