-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceProductionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

/-! # The initial envelope on the canonical relative occurrence carrier -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_occurrence_env_of_singleton {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (hsing : ∀ r : Item5RelativeSourceSlot m, Subsingleton (A (r.atAnchor 0)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s : ℝ) {cap : ENNReal}
    (hcap : Env (fun u (r : Item5RelativeSourceSlot m) =>
      r.weight κ b s s u * (A (r.atAnchor u)).cutoffMass F w) cap) :
    Env (item5RelativeOccurrenceRow A (T m) F w κ b s s) cap := by
  obtain ⟨M, hM, hsum⟩ := hcap
  let I := Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix
  have hinj : Function.Injective (Sigma.fst : I → Item5RelativeSourceSlot m) := by
    rintro ⟨r, i⟩ ⟨p, k⟩ (h : r = p)
    subst p
    exact congrArg (Sigma.mk r) ((hsing r).allEq i k)
  refine ⟨M ∘ Sigma.fst, ?_, (ENNReal.tsum_comp_le_tsum_of_injective hinj M).trans hsum⟩
  intro u v
  refine le_trans ?_ (hM u v.1)
  let B := A (v.1.atAnchor u)
  let i := T m u v.1 v.2
  let f (k : B.Ix) :=
    ‖B.coefficient k‖ₑ * w (B.ordinaryEndpoints k) (B.wickLinks k) (B.endpointLinks k)
  unfold item5RelativeOccurrenceRow
  change (if i ∈ B.select F then v.1.weight κ b s s u * f i else 0) ≤
    v.1.weight κ b s s u * B.cutoffMass F w
  by_cases hi : i ∈ B.select F
  · rw [ite_eq_left hi]
    have hmass : f i ≤ B.cutoffMass F w := Finset.single_le_sum (f := f) (fun _ _ => zero_le) hi
    exact mul_le_mul_right hmass _
  · rw [ite_eq_right hi]
    exact zero_le

/-- Start the unchanged positive induction with the paid endpoint
envelope on the actual transported recursive occurrence. -/
theorem Item5PrimitivePrefix.initialSourceOccurrence_env_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hB : SourceTranslation D.p B.initial)
    {κ κWide b ρ τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hwide : κ + 12 * τ ≤ κWide) (m : ℕ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    {C : ENNReal}
    (hC : item5EndpointMass (Item5Expansion.positiveWords B.initial) κWide b
      (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    Env (item5RelativeOccurrenceRow (B.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder B 0 m) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s)
      (if keep [] then C / ENNReal.ofReal (ρ ^ (m + 1)) else 0) := by
  intro s
  refine item5_occurrence_env_of_singleton (B.addressRemainder 0)
    (D.item5PositiveAddressTransport.remainder B 0) ?_ F _ κ b s
    (B.addressRemainder_zero_source_env_of_endpointMass hB hκ hb hρ hτ hwide m F keep hC)
  intro r
  have hp : (r.atAnchor 0).word ≠ [] := by
    have hlen : (r.atAnchor 0).word.length = m + 1 := List.length_ofFn
    intro h
    rw [h, List.length_nil] at hlen
    exact Nat.succ_ne_zero m hlen.symm
  rw [addressRemainder, ite_eq_right hp]
  exact inferInstanceAs (Subsingleton Unit)

/-- The distinguished initial change starts the marked positive
induction on the canonical relative transport, with its original
source-radius cost and with the internal endpoint tree paid. -/
theorem Item5PrimitivePrefix.initialSourceChangeOccurrence_env_of_endpointMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hX : SourceTranslation D.p X.initial) (hY : SourceTranslation D.p Y.initial)
    {κ κWide b ρ τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hwide : κ + 12 * τ ≤ κWide) (m : ℕ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    {C : ENNReal}
    (hC : item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial))
      κWide b (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y 0)
      (D.item5PositiveAddressTransport.marked X Y 0 m) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s)
      (if keep [] then C / ENNReal.ofReal (ρ ^ (m + 1)) else 0) := by
  intro s
  exact item5_occurrence_env_of_singleton (X.addressRemainderChange Y 0)
    (D.item5PositiveAddressTransport.marked X Y 0) (fun _ => inferInstanceAs (Subsingleton Unit))
    F _ κ b s
    (X.addressRemainderChange_zero_source_env_of_endpointMass Y hX hY hκ hb hρ hτ hwide m F keep hC)

end TiltedIsing.Impl.RG.Packet3
