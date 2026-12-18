-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnchangedInitialChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimInduction

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedInput
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedCarryColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalRow
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry
import Mathlib.Tactic

/-! # The untouched first field input, including the original carry -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem initial_carry_halve_le {m : ℕ} (r : Item5RelativeSourceSlot m)
    (u : Pt) {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    r.weight κ b s (s / 2) u ≤ r.weight κ b s s u := by
  have hd : (0 : ℝ) ≤ -engineeringDimension (r.1 + 2) (m + 1) +
      (jetWordOrder r.2.2 : ℝ) := by
    unfold engineeringDimension
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r.1, Nat.cast_nonneg (α := ℝ) m,
      Nat.cast_nonneg (α := ℝ) (jetWordOrder r.2.2)]
  simpa only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
    r.weight_halve_le_of_le_exponent u κ b s 0 hb hs hd

/-- The first untouched carry uses the original endpoint occurrence and
spatial segments. Its input normalization is one, and its local contribution
vanishes on every positive source word. -/
theorem addressField_initial_env_of_wick_and_endpoint (X : Item5PrimitivePrefix D)
    (hz : (X.history 0).2 = 0) (F : Item5Cutoff) (m : ℕ) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) {κ b : ℝ} (hb : 0 ≤ b)
    {Wick Endpoint : ENNReal} :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let P := X.addressRemainder 0
    let T := D.item5PositiveAddressTransport.remainder X 0
    Env (item5RelativeOccurrenceRow P (T m) F w κ b s s) Endpoint →
    Env (item5RelativeOccurrenceRow (fun p => X.addressFieldRows 0 p P)
      (X.unchangedWickTransport 0 m) F w κ b s t) Wick →
    Env (item5RelativeOccurrenceRow (fun p => X.addressField 0 p P)
      (X.inheritedCarryTrimInputTransport 0 m) F w κ b s t) (Endpoint + Wick) := by
  intro s t w P T hEndpoint hWick
  let A (p : Item5RemainderSlot) := X.addressField 0 p P
  let pull := X.inheritedCarryTrimInputTransport 0 m
  let R := Item5RelativeSourceSlot m
  let I (r : R) (c : Bool) := (X.fieldPart 0 (r.atAnchor 0) c).Ix
  let caps (c : Bool) := if c then Wick else Endpoint
  let out : Pt → (Σ r, Σ c, I r c) → ENNReal := item5RelativeOccurrenceRow A pull F w κ b s t
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell 0
  have hζ : KernelChart.z (fun k : Fin 1 => X.history k.val) = 0 := hz
  change Env out (caps false + caps true)
  refine @Env.of_boolFibres Pt R I out caps (fun c => ?_)
  cases c with
  | true =>
    refine hWick.of_le (fun u ⟨r, v⟩ => ?_) le_rfl
    have hL := relativeOccurrenceRow_trimOccurrenceMass A pull F w κ b s t u r ⟨true, v⟩
    have hR := relativeOccurrenceRow_trimOccurrenceMass
      (fun p => X.addressFieldRows 0 p P) (X.unchangedWickTransport 0 m) F w κ b s t u r v
    have he := X.transport_apply 0 m u r true v
    change pull u r ⟨true, v⟩ = ⟨true, X.unchangedWickTransport 0 m u r v⟩ at he
    let p := r.atAnchor u
    let W := r.weight κ b s t u
    have hm := congrArg (trimOccurrenceMass (A p) F w W) he
    have hpart := Item5CenteredAddress.bindUniv_occurrenceMass (X.fieldPart 0 p)
      F w W ⟨true, X.unchangedWickTransport 0 m u r v⟩
    exact (hL.trans (hm.trans (hpart.trans hR.symm))).le
  | false =>
    let embed (p : Σ r : R, (P (r.atAnchor 0)).Ix) : Σ r, I r false := ⟨p.1, .inl (), p.2⟩
    refine hEndpoint.fiber embed ?_
    rintro u ⟨r, c, v⟩
    let p := r.atAnchor u
    let W := r.weight κ b s t u
    cases c with
    | inl k =>
      cases k
      have hL := relativeOccurrenceRow_trimOccurrenceMass A pull F w κ b s t u r ⟨false, .inl (), v⟩
      change item5RelativeOccurrenceRow A pull F w κ b s t u ⟨r, ⟨false, .inl (), v⟩⟩ =
        trimOccurrenceMass (A p) F w W (pull u r (X.carryEmbed 0 (r.atAnchor 0) v)) at hL
      let i := T m u r v
      have hm := congrArg (trimOccurrenceMass (A p) F w W) (X.carryEmbed_transport 0 m u r v)
      have hpart := Item5CenteredAddress.bindUniv_occurrenceMass (X.fieldPart 0 p) F w W ⟨false, .inl (), i⟩
      have hpart' := Item5CenteredAddress.bindUniv_occurrenceMass (X.carryPart 0 p) F w W ⟨.inl (), i⟩
      have hscale : trimOccurrenceMass (X.carryPart 0 p (.inl ())) F w W i =
          trimOccurrenceMass (P p) F w W i := by
        change trimOccurrenceMass ((P p).scale ((1 + KernelChart.z
          (fun k : Fin 1 => X.history k.val))⁻¹ ^ (p.degree / 2))) F w W i = _
        rw [trimOccurrenceMass_scale, hζ, add_zero, inv_one, one_pow, enorm_one, one_mul]
      have hW : W ≤ r.weight κ b s s u := by
        change r.weight κ b s t u ≤ _
        rw [ht]
        exact initial_carry_halve_le r u hb hs
      have hR := relativeOccurrenceRow_trimOccurrenceMass P (T m) F w κ b s s u r v
      have hmass : trimOccurrenceMass (P p) F w W i ≤
          trimOccurrenceMass (P p) F w (r.weight κ b s s u) i := by
        unfold trimOccurrenceMass
        split
        · exact mul_le_mul_left hW _
        · exact le_rfl
      exact (hL.trans (hm.trans (hpart.trans (hpart'.trans hscale)))).trans_le (hmass.trans (hR.symm.le.trans
        (ENNReal.le_tsum (f := fun a : {a // embed a = ⟨r, .inl (), v⟩} =>
          item5RelativeOccurrenceRow P (T m) F w κ b s s u a.val) ⟨⟨r, v⟩, rfl⟩)))
    | inr k =>
      cases k
      obtain ⟨i, hi⟩ := X.transport_apply_local 0 m u r v
      have hL := relativeOccurrenceRow_trimOccurrenceMass A pull F w κ b s t u r ⟨false, .inr (), v⟩
      have hm := congrArg (trimOccurrenceMass (A p) F w W) hi
      have hpart := Item5CenteredAddress.bindUniv_occurrenceMass (X.fieldPart 0 p) F w W ⟨false, .inr (), i⟩
      have hpart' := Item5CenteredAddress.bindUniv_occurrenceMass (X.carryPart 0 p) F w W ⟨.inr (), i⟩
      have he := Item5CenteredAddress.occurrenceMass_cast
        (X.carryLocal_eq_single 0 p (positive_word_ne_nil r u)) F w W i
      have hz' : X.positiveLocal 0 p = 0 := X.prepared_positiveLocal_zero p (positive_word_ne_nil r u)
      refine (hL.trans (hm.trans (hpart.trans (hpart'.trans he)))).trans_le ?_
      unfold trimOccurrenceMass
      simp only [Item5AddressFamily.single, hz', enorm_zero, zero_mul, mul_zero, ite_self, zero_le]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
