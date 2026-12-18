-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedCoefficient
import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering

/-! # Engineering weights for a mixed retained subset -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

private theorem mixedEngineering_linePowers {p r q : ℕ} (hp : p ≤ r) (hq : r ≤ q)
    {B G R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    (B / R) ^ p * (G * R) ^ (q - p) =
      (R ^ (2 * (r - p)) * (G/B) ^ (r - p)) * ((B / R) ^ r * (G * R) ^ (q - r)) := by
  have hr : r = p + (r - p) := by omega
  have hq' : q - p = q - r + (r - p) := by omega
  have hunit : R ^ 2 * (G / B) * (B / R) = G * R := by
    field_simp
  calc
    _ = (B / R) ^ p * ((G * R) ^ (q - r) * (G * R) ^ (r - p)) := by
      rw [hq', pow_add]
    _ = (B / R) ^ p * ((G * R) ^ (q - r) *
        ((R ^ 2) ^ (r - p) * (G / B) ^ (r - p) * (B / R) ^ (r - p))) := by
      rw [← mul_pow, ← mul_pow, hunit]
    _ = _ := by
      calc
        _ = ((R ^ 2) ^ (r - p) * (G / B) ^ (r - p)) *
            (((B / R) ^ p * (B / R) ^ (r - p)) * (G * R) ^ (q - r)) := by ac_rfl
        _ = _ := by rw [← pow_mul, ← pow_add, ← hr]

/-- Convert a mixed retained-subset variation bound to its engineering
weight. Fixed direction vertices use the pointwise price, and the scale
penalty is applied only to the ordinary vertices. -/
theorem stagedMixedRetainedSubset_engineeringMass_le
    {p r : ℕ} {f : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (hp : p ≤ r) (hq : r ≤ K.pairs)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hd : ∀ i l, (dirs i l).length ≤ 2)
    (a B G R Γ : ℝ) (ha : 0 ≤ a) (hB : 0 < B) (hG : 0 ≤ G) (hR : 0 < R)
    (hΓ : 16 * G ≤ Γ) (inputMass weightMass : ℝ≥0∞) (factor : ℂ) :
    let d (l : Fin K.pairs) := let s := K.pick (.inl l); (dirs s.1 s.2).length
    let e (l : Fin K.pairs) := let s := K.pick (.inr (.inl l)); (dirs s.1 s.2).length
    let trees := (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l - (K.slots l).card)) : ℝ≥0∞)
    weightMass ≤ inputMass * (trees * (‖factor‖ₑ *
      ENNReal.ofReal ((B/R)^p * (G*R)^(K.pairs-p) * (2*R)^((∑ l, d l) + ∑ l, e l)))) →
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) * weightMass ≤
      inputMass * (‖factor‖ₑ * ENNReal.ofReal
        ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*p) * (G/B)^(r-p))) *
      (trees * ENNReal.ofReal (a^K.degree * (16*B)^r * Γ^(K.pairs-r))) := by
  intro d e trees hMass
  let J := (∑ l, d l) + ∑ l, e l
  let adj := R^(2*(r-p)) * (G/B)^(r-p)
  let E := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k))
  have hMass' : weightMass ≤ (inputMass * ENNReal.ofReal adj) *
      (trees * (‖factor‖ₑ * ENNReal.ofReal (B/R)^r *
        ENNReal.ofReal ((G*R)^(K.pairs-r)) * ENNReal.ofReal ((2*R)^J))) := by
    apply hMass.trans_eq
    change inputMass * (trees * (‖factor‖ₑ * ENNReal.ofReal ((B/R)^p * (G*R)^(K.pairs-p) * (2*R)^J))) = _
    rw [mixedEngineering_linePowers hp hq hB hR]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ adj * ((B/R)^r * (G*R)^(K.pairs-r))),
      ENNReal.ofReal_mul (by positivity : 0 ≤ adj), ENNReal.ofReal_mul (by positivity : 0 ≤ (B/R)^r),
      ENNReal.ofReal_pow (by positivity : 0 ≤ B/R)]
    ac_rfl
  have hScale : adj * (E / R ^ (2*r)) = E / R ^ (2*p) * (G/B)^(r-p) := by
    have he : 2*r = 2*p + 2*(r-p) := by omega
    dsimp only [adj]
    rw [he, pow_add]
    field_simp
  refine (K.engineeringMass_le_of_historyMass hq dirs hd a B G R Γ ha hB.le hG hR hΓ _ _ factor hMass').trans_eq ?_
  change (inputMass * ENNReal.ofReal adj) * (‖factor‖ₑ * ENNReal.ofReal (E / R^(2*r))) *
      (trees * ENNReal.ofReal (a^K.degree * (16*B)^r * Γ^(K.pairs-r))) = _
  rw [← hScale, ENNReal.ofReal_mul (by positivity : 0 ≤ adj)]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
