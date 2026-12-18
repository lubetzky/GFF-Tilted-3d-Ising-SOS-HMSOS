-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagTranslatedUnit
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.RG.DensityShortLagTranslatedUnit
import all TiltedIsing.Impl.RG.RouteBReferencePrefixNeutral

/-! # Flavor neutrality of the translated birth prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The translated diagonal birth preserves the ordinary run's separate
flavor neutrality through every sampled sourced prefix. -/
theorem shortLag_translatedBirth_prepared_neutral_of_ordinary
    {D : KernelChart} (B : Item5PrimitivePrefix D) (k : ℕ) (r : Fin 3) (i : Fin 2)
    (hOrd : ∀ j n (a : Fin n → JetLeg) x,
      (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → B.sourcePrepared j [] n a x = 0)
    (hPair : ∀ j l m, (B.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0) :
    ∀ j w n (a : Fin n → JetLeg) x,
      (∑ l, referenceFlavorCharge (a l).1) ≠ 0 →
      (B.withTranslatedDiagonalBirth k r i).sourcePrepared j w n a x = 0 := by
  let X := B.withTranslatedDiagonalBirth k r i
  have hEmpty (j : ℕ) : X.sourcePrepared j [] = B.sourcePrepared j [] := by
    simp only [sourcePrepared, KernelChart.sourceInput, state, X, translatedBirth_ordinaryPrefix]
    rfl
  intro j w n a x ha
  change X.sourcePrepared j w n a x = 0
  induction j generalizing w n with
  | zero =>
    cases w with
    | nil => rw [hEmpty]; exact hOrd 0 n a x ha
    | cons e es =>
      simp [sourcePrepared, KernelChart.sourceInput, sourcePrefix, X, withTranslatedDiagonalBirth,
        sourceRGRawAdd, sourceRGRawNormalize]
  | succ j ih =>
    cases w with
    | nil => rw [hEmpty]; exact hOrd (j+1) n a x ha
    | cons e es =>
      have hW : ∀ w n (a : Fin n → JetLeg) x,
          (∑ l, referenceFlavorCharge (a l).1) ≠ 0 →
          orderedField (X.paired j) (X.sourcePrepared j) w n a x = 0 :=
        orderedField_flavorVanishing _ (hPair j) _ ih
      have hPrefix : X.sourcePrefix (j+1) (e,es) n a x = 0 := by
        change (if es = [] then D.sourceR (j+1) e
          (orderedField (X.paired j) (X.sourcePrepared j) (e :: es))
          else orderedField (X.paired j) (X.sourcePrepared j) (e :: es)) n a x = 0
        split_ifs
        · exact sourceR_flavorVanishing _ _ _ _ (hW (e :: es)) n a x ha
        · exact hW (e :: es) n a x ha
      have hLocal : sourceLocal e (X.source (j+1) e) n a x = 0 := by
        refine sourceLocal_diagonal_flavorVanishing e _ ?_ n a x ha
        intro u v huv
        have h : ¬ (u = i ∧ v = i) := fun ⟨hu, hv⟩ => huv (hu.trans hv.symm)
        simp [X, withTranslatedDiagonalBirth, h]
      simp only [sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize,
        hPrefix, mul_zero, zero_add]
      split_ifs
      · exact hLocal
      · rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
