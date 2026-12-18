-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteUnitSource

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceProductionEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import Mathlib.Tactic

/-! # Uniform initial envelopes for a unit insertion at a fixed edge -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- A local singleton endpoint has an envelope across all anchors from
the pointwise bound on its coefficient table. The estimate also applies
to a table supported at one physical edge. -/
theorem initialSourceOccurrence_env_of_local {D : KernelChart} (B : Item5PrimitivePrefix D)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hlocal : ∀ e, B.initial (e, []) = sourceLocal e (Γ e))
    {C κ κWide b τ : ℝ} (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C)
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
    (F : Item5Cutoff) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell 0
    Env (item5RelativeOccurrenceRow (B.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder B 0 0) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s)
      (if keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) := by
  intro s
  let weight := Item5AddressFamily.allSegmentsWeight D τ keep
  refine item5_occurrence_env_of_singleton (B.addressRemainder 0)
    (D.item5PositiveAddressTransport.remainder B 0) ?_ F weight κ b s ?_
  · intro r
    have hlen : (r.atAnchor 0).word.length = 1 := List.length_ofFn
    have hp : (r.atAnchor 0).word ≠ [] := fun h => by simp [h] at hlen
    rw [addressRemainder, ite_eq_right hp]
    exact inferInstanceAs (Subsingleton Unit)
  let H : Hist 1 := fun _ => (0, 0)
  obtain ⟨E, _, hE, hmass⟩ := item5_relativePreparedLocal_env_of_bilinear_support (D := D)
    H Γ 0 κWide b s C hΓ
  have hrow (u : Pt) (r : Item5RelativeSourceSlot 0) :
      let p := r.atAnchor u
      (B.addressRemainder 0 p).cutoffMass F weight =
        ‖p.read (⟨B.ordinary, B.initial⟩ : Item5CenteredState D)‖ₑ *
          weight [] [] (p.endpointLinks s) := by
    intro p
    have hlen : p.word.length = 1 := List.length_ofFn
    have hp : p.word ≠ [] := fun h => by simp [h] at hlen
    rw [addressRemainder, ite_eq_right hp]
    simp only [s, Item5AddressFamily.cutoffMass, Item5AddressFamily.withEndpointLinks,
      Item5AddressFamily.single, List.append_nil, Fintype.sum_unique]
  by_cases hk : keep []
  · refine ⟨E, ?_, by simpa only [ite_eq_left rfl, hk, ite_true] using hmass⟩
    intro u r
    let p := r.atAnchor u
    have hread :
        p.read (⟨B.ordinary, B.initial⟩ : Item5CenteredState D) =
          (Item5CenteredState.localState D).prepared H Γ p.word p.degree p.legs p.positions := by
      obtain ⟨e, hw⟩ : ∃ e, p.word = [e] := List.length_eq_one_iff.mp (show p.word.length = 1 from List.length_ofFn)
      unfold Item5RemainderSlot.read
      rw [hw, Item5CenteredState.prepared_singleton_localState]
      simp only [Item5CenteredState.remainder, one_ne_zero, ite_false, hlocal]
    have hweight : weight [] [] (p.endpointLinks s) =
        Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] [] (p.endpointLinks s) := by
      simp only [weight, Item5AddressFamily.allSegmentsWeight, hk, ite_true]
    change r.weight κ b s s u * (B.addressRemainder 0 (r.atAnchor u)).cutoffMass F weight ≤ E r
    rw [hrow u r, hweight]
    calc
      _ = (r.weight κ b s s u * Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] []
          (p.endpointLinks s)) * ‖p.read (⟨B.ordinary, B.initial⟩ : Item5CenteredState D)‖ₑ := by ac_rfl
      _ ≤ r.weight κWide b s s u * ‖p.read (⟨B.ordinary, B.initial⟩ : Item5CenteredState D)‖ₑ :=
        mul_le_mul_left (r.weight_mul_endpointLinks_le_of_reserve D u hb hτ hwide) _
      _ ≤ _ := by rw [hread]; exact hE u r
  · refine ⟨fun _ => 0, fun u r => ?_, by simp [hk]⟩
    change r.weight κ b s s u * (B.addressRemainder 0 (r.atAnchor u)).cutoffMass F weight ≤ 0
    rw [hrow u r]
    simp only [weight, Item5AddressFamily.allSegmentsWeight, hk, ite_false, mul_zero, le_refl]

/-- The actual unit column has an initial local envelope of activity one
when born at zero and activity zero when supplied at a later shell. -/
theorem withUnitSource_initialSourceOccurrence_env {D : KernelChart} (B : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    {κ κWide b τ : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
    (F : Item5Cutoff) (keep : List (Option ℕ) → Prop) :
    let X := B.withUnitSource k e v w
    let s := infraredScale D.shell 0
    Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 0) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s)
      (if keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * (if k = 0 then 1 else 0))) else 0) := by
  intro X s
  let Γ (f : CoefficientRgEdge) (a b : Fin 2) : ℂ := if k = 0 ∧ f = e ∧ a = v ∧ b = w then 1 else 0
  have hlocal (f : CoefficientRgEdge) : X.initial (f, []) = sourceLocal f (Γ f) := by
    by_cases hk : k = 0
    · simp only [X, withUnitSource, hk, true_and, ite_true, Γ]
    · simp only [X, withUnitSource, hk, false_and, ite_false, Γ]
      funext n a x
      simp [sourceLocal, liftBilinear, sourceRGRawSector, sourceBilinearAlternating, jetKernelOneStepAlternating]
  have hΓ (f : CoefficientRgEdge) (a b : Fin 2) : ‖Γ f a b‖ ≤ (if k = 0 then 1 else 0 : ℝ) := by
    by_cases hk : k = 0
    · simp only [Γ, hk, true_and, ite_true]
      split <;> simp
    · simp [Γ, hk]
  exact X.initialSourceOccurrence_env_of_local Γ hlocal hΓ hb hτ hwide F keep

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
