-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConnectedOccurrenceFibre
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedShapePrice

/-! # The outgoing degree sum of the actual connected occurrences -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The connected occurrence majorants sum at the retained field price.
Over each grouped cut the number of exterior permutations cancels the
exterior factorial in the price of its ordered occurrences. -/
theorem packet9RouteB_connectedShapes_degreeMass_le
    {m M : ℕ} (hm : m ≤ M) (j : ℕ) (κ a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hΓ' : 16*(384/Real.pi^2) ≤ Γ)
    (hδ : 0 ≤ δ) (hRes : a+4*Real.sqrt Γ ≤ A) (U : SelectedPlaneWords) (col : Fin m → Fin 3) :
    let R := ((2 : ℝ)^j)⁻¹
    let t := ENNReal.ofReal (2*(16*B/Γ))
    let E := ∑' p, boundedSourceInputActivity M κ A δ j U p
    t * E ≤ (2 : ℝ≥0∞)⁻¹ →
    ((ENNReal.ofReal δ)^m / (m.factorial : ℝ≥0∞)) *
      (∑' x : Packet9RouteBConnectedOccurrence m,
        ENNReal.ofReal ((a*Real.sqrt R)^x.1.val *
          R^(ordinaryJetOrder (selectedPlaneDirections ∘ x.2.1)+m) / R^2) *
          shapeMajorant B κ j U col x.2.2.val) ≤
      32 * (2 : ℝ≥0∞)^(m+2) * (t * E^2) := by
  intro R t E hSmall
  let F (x : Packet9RouteBConnectedOccurrence m) :=
    ENNReal.ofReal ((a*Real.sqrt R)^x.1.val *
      R^(ordinaryJetOrder (selectedPlaneDirections ∘ x.2.1)+m) / R^2) *
      shapeMajorant B κ j U col x.2.2.val
  let mass : PlaneInputIndex → ℝ≥0∞ := fun ⟨f,l,β,c⟩ =>
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U f l β c).variation
  let price (q : Packet9RouteBConnectedCutIndex m) :=
    finiteWindowGroupedRetainedPrice j a (16*B) Γ mass col q.2.1 q.2.2.1 q.2.2.2
  let deg (q : Packet9RouteBConnectedCutIndex m) := (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree
  have hWord (q : Packet9RouteBConnectedCutIndex m) (π : Equiv.Perm (Fin (deg q))) :
      F (packet9RouteB_connectedCutOccurrence q π) ≤ ((deg q).factorial : ℝ≥0∞)⁻¹ * price q := by
    rcases q with ⟨n,alloc,p,cut⟩
    let K := finiteWindowGroupedCut p cut
    let dirs (i : Fin (n+2)) := selectedPlaneDirections ∘ (p i).2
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
      (packet9RouteB_connectedCutOccurrence_surjective m) F).trans ?_
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun q => ?_
    refine (ENNReal.tsum_le_tsum (hWord q)).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero (deg q))
        (ENNReal.natCast_ne_top _), one_mul]
  refine (mul_le_mul' le_rfl hSum).trans ?_
  have h := packet9RouteB_groupedRetainedPrice_series_le hm j κ a A (16*B) Γ δ
    ha (by positivity) hΓ hδ hRes U col hSmall
  unfold price
  rw [ENNReal.tsum_sigma']
  simp_rw [ENNReal.tsum_prod', ENNReal.tsum_sigma']
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
