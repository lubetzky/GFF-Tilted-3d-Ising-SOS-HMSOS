-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFiberShift

/-! # Quotient energy under a diagonal translation

See the proof of Lemma 4.10 [`lem:periodic-locality`]: reindex the actual vertex and direction-labelled edge
orbit sums. Representative lifts may change by a prescribed physical period.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Translation of quotient columns by `(k,k)`; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def quotientDiagonalColumnEquiv (Q : FiniteTransverseQuotient) (k : ℤ) :
    TransverseQuotientSites Q ≃ TransverseQuotientSites Q where
  toFun v := v + QuotientAddGroup.mk (k, k)
  invFun v := v - QuotientAddGroup.mk (k, k)
  left_inv v := by simp
  right_inv v := by simp

private theorem shiftedRepresentative_class (Q : FiniteTransverseQuotient) (k : ℤ)
    (v : TransverseQuotientSites Q) :
    QuotientAddGroup.mk (s := Q.periods) (quotientSiteRepresentative Q v + (k, k)) =
      QuotientAddGroup.mk (s := Q.periods)
        (quotientSiteRepresentative Q (quotientDiagonalColumnEquiv Q k v)) := by
  rw [QuotientAddGroup.mk_add, quotientSiteRepresentative_spec,
    quotientSiteRepresentative_spec]
  rfl

/-- Exact invariance of the actual quotient excess under the common lift ambiguity. -/
theorem quotientPreimageExcessOn_diagonalShift (Q : FiniteTransverseQuotient) (k : ℤ)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (D : Set (TransverseQuotientSites Q)) :
    quotientPreimageExcessOn Q (diagonalShiftSpin k σ) (quotientDiagonalShiftSupport Q k D) =
      quotientPreimageExcessOn Q σ D := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let e := quotientDiagonalColumnEquiv Q k
  have hdots (v : TransverseQuotientSites Q) :
      dots (diagonalShiftSpin k σ) (quotientSiteRepresentative Q v) =
        dots σ (quotientSiteRepresentative Q (e v)) := by
    rw [diagonalShiftSpin_dots]
    exact quotientConfig_dots_eq_of_class Q σ hσ _ _ (shiftedRepresentative_class Q k v)
  have harr (v : TransverseQuotientSites Q) (j : Fin 2) :
      arrMin (diagonalShiftSpin k σ) (quotientEdgeLift Q (v, j)) =
        arrMin σ (quotientEdgeLift Q (e v, j)) := by
    change min
      (arrows (diagonalShiftSpin k σ) (quotientSiteRepresentative Q v)
        (quotientSiteRepresentative Q v + quotientDirectionVector j))
      (arrows (diagonalShiftSpin k σ)
        (quotientSiteRepresentative Q v + quotientDirectionVector j)
        (quotientSiteRepresentative Q v)) = _
    rw [diagonalShiftSpin_arrows, diagonalShiftSpin_arrows]
    have he : quotientSiteRepresentative Q v + quotientDirectionVector j + (k, k) =
        (quotientSiteRepresentative Q v + (k, k)) + quotientDirectionVector j := by abel
    rw [he]
    exact quotientConfig_arrMin_eq_of_class Q σ hσ _ _ _ (shiftedRepresentative_class Q k v)
  have htouch (v : TransverseQuotientSites Q) (j : Fin 2) :
      quotientEdgeTouchesSupport (quotientDiagonalShiftSupport Q k D) (v, j) ↔
        quotientEdgeTouchesSupport D (e v, j) := by
    change (v + QuotientAddGroup.mk (k, k) ∈ D ∨
      (v + QuotientAddGroup.mk (quotientDirectionVector j)) +
        QuotientAddGroup.mk (k, k) ∈ D) ↔
      (v + QuotientAddGroup.mk (k, k) ∈ D ∨
        (v + QuotientAddGroup.mk (k, k)) +
          QuotientAddGroup.mk (quotientDirectionVector j) ∈ D)
    rw [add_right_comm v]
  unfold quotientPreimageExcessOn
  congr 1
  · apply Fintype.sum_equiv e
    intro v
    change (if e v ∈ D then _ else 0) = _
    rw [hdots]
  · congr 1
    apply Fintype.sum_equiv (e.prodCongr (Equiv.refl (Fin 2)))
    intro a
    rcases a with ⟨v, j⟩
    exact if_congr (htouch v j) (harr v j) rfl

/-- The actual quotient fiber excess is unchanged by translating all columns and charges. -/
theorem quotientFiberDiagonalShift_excess (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    quotientFiberExcess Q (quotientDiagonalShiftHeight Q k h)
        (quotientFiberDiagonalShift Q k h σ) = quotientFiberExcess Q h σ := by
  unfold quotientFiberExcess
  rw [quotientFiberDiagonalShift_support]
  exact quotientPreimageExcessOn_diagonalShift Q k σ.val σ.property.1 _

end
end TiltedIsing.Impl.RG
