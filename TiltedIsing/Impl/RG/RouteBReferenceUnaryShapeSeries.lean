-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConnectedOccurrenceFibre
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedShapePrice
public import TiltedIsing.Impl.RG.RouteBReferenceGroupedUnaryPrice

/-! # The outgoing degree sum of the actual unary occurrences -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The unary occurrence majorants have the retained-cut degree budget
at every source length through the same cutoff. -/
theorem packet9RouteB_unaryShapes_degreeMass_le
    {m M : ℕ} (hm : m ≤ M) (j : ℕ) (κ a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 0 ≤ Γ) (hδ : 0 ≤ δ)
    (hΓ' : 16*(384/Real.pi^2) ≤ Γ) (hReserve : a+A/4 ≤ A) (hGram : Γ ≤ (A/4)^2)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) :
    let R := ((2 : ℝ)^j)⁻¹
    ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
      (∑' x : Packet9RouteBUnaryOccurrence m,
        ENNReal.ofReal ((a*Real.sqrt R)^x.1.val *
          R^(ordinaryJetOrder (selectedPlaneDirections ∘ x.2.1)+m) / R^2) *
          shapeMajorant B κ j U col x.2.2.val) ≤
      2 * ∑' q, boundedSourceInputActivity M κ A δ j U q := by
  intro R
  let F (x : Packet9RouteBUnaryOccurrence m) :=
    ENNReal.ofReal ((a*Real.sqrt R)^x.1.val *
      R^(ordinaryJetOrder (selectedPlaneDirections ∘ x.2.1)+m) / R^2) *
      shapeMajorant B κ j U col x.2.2.val
  let mass : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,l,β,c⟩ =>
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U f l β c).variation
  let alloc : Fin m → Fin 1 := fun _ => 0
  let price (q : FiniteWindowGroupedCutIndex 0) :=
    finiteWindowGroupedRetainedPrice j a (16*B) Γ mass col alloc q.1 q.2
  let deg (q : FiniteWindowGroupedCutIndex 0) := (finiteWindowGroupedCut q.1 q.2).degree
  have hWord (q : FiniteWindowGroupedCutIndex 0) (π : Equiv.Perm (Fin (deg q))) :
      F (packet9RouteB_unaryCutOccurrence q π) ≤ ((deg q).factorial : ℝ≥0∞)⁻¹ * price q := by
    rcases q with ⟨p,cut⟩
    let K := finiteWindowGroupedCut p cut
    let dirs (i : Fin 1) := selectedPlaneDirections ∘ (p i).2
    let out (l : Fin K.degree) := let t := K.pick (.inr (.inr (π l))); (p t.1).2 t.2
    have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ out) =
        ordinaryJetOrder (K.directions dirs) := by
      change (∑ l, ((K.directions dirs) (π l)).length) = ∑ l, ((K.directions dirs) l).length
      exact Equiv.sum_comp π (fun l => ((K.directions dirs) l).length)
    change ENNReal.ofReal ((a*Real.sqrt R)^K.degree *
      R^(ordinaryJetOrder (selectedPlaneDirections ∘ out)+m) / R^2) * _ ≤ _
    rw [hOrder]
    exact packet9RouteB_retainedShape_majorant_le_price
      (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2)
      K (finiteWindowAllocationSlots alloc) (finiteWindowAllocationSlots_strictMono alloc) π
      a B Γ κ j ha hB hΓ' U col
  have hSum : (∑' x, F x) ≤ ∑' q, price q := by
    refine (ENNReal.tsum_le_tsum_comp_of_surjective
      (packet9RouteB_unaryCutOccurrence_surjective m) F).trans ?_
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun q => ?_
    refine (ENNReal.tsum_le_tsum (hWord q)).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero (deg q))
        (ENNReal.natCast_ne_top _), one_mul]
  exact (mul_le_mul' le_rfl hSum).trans
    (packet9RouteB_groupedUnaryPrice_series_le hm j κ a A (16*B) Γ δ ha hA hΓ hδ hReserve hGram U col)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
