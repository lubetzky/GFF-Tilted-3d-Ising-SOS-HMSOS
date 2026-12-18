-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedHistoryCount
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedCutPrice
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # The normalized engineering price of an ordered occurrence -/

public section

open MeasureTheory
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The outgoing engineering price of an ordered occurrence uses one
exterior factorial in the denominator of the retained-cut price, with
the local input measures and source count unchanged. -/
theorem packet9RouteB_retainedShape_majorant_le_price
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hp : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (π : Equiv.Perm (Fin K.degree)) (a B Γ κ : ℝ) (j : ℕ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hΓ : 16*(384/Real.pi^2) ≤ Γ)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) :
    let R := ((2 : ℝ)^j)⁻¹
    let d := finiteWindowRetainedShape hf hp legs K keep hkeep π
    let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ legs i
    let mass (i : Fin (r+1)) :=
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(selectedPlaneVertexInput d U col i).variation
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
        R^(ordinaryJetOrder (K.directions dirs)+m) / R^2) * shapeMajorant B κ j U col d ≤
      (K.degree.factorial : ℝ≥0∞)⁻¹ * finiteWindowRetainedCutPrice (m := m)
        K dirs a (16*B) Γ R ((r+1 : ℂ)⁻¹) mass := by
  intro R d dirs mass
  let kBlack (l : Fin K.pairs) := dirs (K.pick (.inl l)).1 (K.pick (.inl l)).2
  let kWhite (l : Fin K.pairs) := dirs (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2
  let J := ordinaryJetOrder kBlack + ordinaryJetOrder kWhite
  let G : ℝ := 384 / Real.pi^2
  have hR : 0 < R := by dsimp [R]; positivity
  by_cases hq : r ≤ K.pairs
  swap
  · haveI : IsEmpty (histories d) := ⟨fun H => hq
      ((wickSpanningTrees_toList_length H.1.val H.1.property).symm.le.trans
        (contractionHistory_le H.2.val))⟩
    simp [shapeMajorant]
  let factor := (r+1 : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹
  let paid := factor * (K.degree.factorial : ℂ)⁻¹
  have hPaid : selectedPlaneOccurrenceFactor d = paid := by
    change (((r+1).factorial : ℂ) * K.degree.factorial)⁻¹ = _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_inv]
  have hOrd :
      (∑ l, (dirs (d.pick (.inl l)).1 (d.pick (.inl l)).2).length) +
        ∑ l, (dirs (d.pick (.inr (.inl l))).1 (d.pick (.inr (.inl l))).2).length = J := by
    let b := (finiteWindowRetainedCutPerms K).1
    let w := (finiteWindowRetainedCutPerms K).2
    change (∑ l, (kBlack (b l)).length) + (∑ l, (kWhite (w l)).length) = _
    unfold J ordinaryJetOrder
    rw [Equiv.sum_comp b (fun l => (kBlack l).length),
      Equiv.sum_comp w (fun l => (kWhite l).length)]
  let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K.slots i).card)) : ℝ≥0∞)
  have hCount : (Nat.card (histories d) : ℝ≥0∞) ≤ trees :=
    Nat.cast_le.mpr (packet9RouteB_retainedShape_history_card_le hf hp legs K keep hkeep π)
  have hMass : shapeMajorant B κ j U col d ≤
      (∏ i, mass i) * (trees * (‖paid‖ₑ * ENNReal.ofReal (B/R)^r *
        ENNReal.ofReal ((G*R)^(K.pairs-r)) * ENNReal.ofReal ((2*R)^J))) := by
    unfold shapeMajorant
    change (Nat.card (histories d) : ℝ≥0∞) *
      ((∏ i, mass i) * (‖selectedPlaneOccurrenceFactor d‖ₑ *
        ENNReal.ofReal ((B/R)^r * (G*R)^(K.pairs-r) * (2*R)^
          ((∑ l, (dirs (d.pick (.inl l)).1 (d.pick (.inl l)).2).length) +
            ∑ l, (dirs (d.pick (.inr (.inl l))).1 (d.pick (.inr (.inl l))).2).length)))) ≤ _
    rw [hPaid, hOrd, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    exact (mul_le_mul' hCount le_rfl).trans_eq (by ac_rfl)
  have h := K.engineeringMass_le_of_historyMass hq dirs
    (fun i l => selectedPlaneDirections_length_le_two (legs i l))
    a B G R Γ ha hB (by unfold G; positivity) hR hΓ _ _ paid hMass
  have hFactor : ‖paid‖ₑ = (K.degree.factorial : ℝ≥0∞)⁻¹ * ‖factor‖ₑ := by
    have hN : ‖(K.degree.factorial : ℂ)‖ₑ = (K.degree.factorial : ℝ≥0∞) := by
      rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    change ‖factor * (K.degree.factorial : ℂ)⁻¹‖ₑ = _
    rw [enorm_mul, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero K.degree), hN, mul_comm]
  let Q := ENNReal.ofReal (R^m/R^2)
  have hEngineering :
      ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)+m)/R^2) =
        Q * ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R^m/R^2)]
    congr 1
    rw [pow_add]
    ring
  rw [hEngineering, mul_assoc]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [hFactor]
  unfold finiteWindowRetainedCutPrice finiteWindowRetainedCutFactor
  change Q * ((∏ i, mass i) * (((K.degree.factorial : ℝ≥0∞)⁻¹ * ‖factor‖ₑ) * _) *
      (trees * _)) = (K.degree.factorial : ℝ≥0∞)⁻¹ *
      (Q * (∏ i, mass i) * (‖factor‖ₑ * _) * (trees * _))
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
