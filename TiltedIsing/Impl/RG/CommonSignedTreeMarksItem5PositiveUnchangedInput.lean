-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeLocalEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickOccurrenceMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedCarryColumns
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry
import Mathlib.Tactic

/-! # The untouched local and Wick inputs on the original positive cutoff -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private noncomputable abbrev positiveLocal (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) : ℂ :=
  (Item5CenteredState.localState D).prepared (fun k : Fin (j + 1) => X.history k.val)
    (X.source j) p.word p.degree p.legs p.positions

private noncomputable abbrev carryPart (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) : Item5CarryPart → Item5AddressFamily
  | .inl _ => (X.addressRemainder j p).scale ((1 + KernelChart.z (fun k : Fin (j + 1) => X.history k.val))⁻¹ ^ (p.degree / 2))
  | .inr _ =>
      let A := Item5AddressFamily.single (X.positiveLocal j p)
      if p.word = [] ∧ j ≠ 0 then A.atOrdinaryEndpoint (some j) else A

private noncomputable abbrev fieldPart (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) : Bool → Item5AddressFamily
  | false => Item5CarryPart.addressFamily (D := D)
      (fun k : Fin (j + 1) => X.history k.val) (X.source j) p (X.addressRemainder j)
  | true => X.addressFieldRows j p (X.addressRemainder j)

/-- Restore a Wick occurrence on the unchanged side at the actual first source
anchor, keeping its complete sine label and child occurrence indices. -/
noncomputable def unchangedWickTransport (X : Item5PrimitivePrefix D) (j : ℕ) :
    Item5RelativeOccurrenceTransport (fun p => X.addressFieldRows j p (X.addressRemainder j)) :=
  fun _ u r => (X.translateFieldRows j u (X.translateRemainder u j) (r.atAnchor 0)).trans
    (Equiv.cast (congrArg (fun p => (X.addressFieldRows j p (X.addressRemainder j)).Ix)
      (r.atAnchor_eq_translate_zero u).symm))

private noncomputable def translateCarryChild (X : Item5PrimitivePrefix D) (j : ℕ)
    (u : Pt) (p : Item5RemainderSlot) (c : Item5CarryPart) :
    (X.carryPart j p c).Ix ≃ (X.carryPart j (p.translateSources u) c).Ix := by
  cases c
  · exact X.translateRemainder u j p
  · simp only [carryPart]
    split <;> split <;> exact Equiv.refl Unit

private noncomputable def translateFieldPart (X : Item5PrimitivePrefix D) (j : ℕ)
    (u : Pt) (p : Item5RemainderSlot) (c : Bool) :
    (X.fieldPart j p c).Ix ≃ (X.fieldPart j (p.translateSources u) c).Ix := by
  cases c
  · exact Equiv.sigmaCongrRight (X.translateCarryChild j u p)
  · exact X.translateFieldRows j u (X.translateRemainder u j) p

private theorem transport_apply (X : Item5PrimitivePrefix D)
    (j m : ℕ) (u : Pt) (r : Item5RelativeSourceSlot m) (c : Bool)
    (v : (X.fieldPart j (r.atAnchor 0) c).Ix) :
    X.inheritedCarryTrimInputTransport j m u r ⟨c, v⟩ =
      ⟨c, Equiv.cast (congrArg (fun p => (X.fieldPart j p c).Ix)
          (r.atAnchor_eq_translate_zero u).symm) (X.translateFieldPart j u (r.atAnchor 0) c v)⟩ := by
  cases c <;> exact sigmaCongrRight_trans_cast_apply (I := fun c p => (X.fieldPart j p c).Ix)
    (r.atAnchor_eq_translate_zero u).symm (X.translateFieldPart j u (r.atAnchor 0)) _ v

private theorem transport_apply_local (X : Item5PrimitivePrefix D)
    (j m : ℕ) (u : Pt) (r : Item5RelativeSourceSlot m)
    (v : (X.carryPart j (r.atAnchor 0) (.inr ())).Ix) :
    ∃ i : (X.carryPart j (r.atAnchor u) (.inr ())).Ix,
      X.inheritedCarryTrimInputTransport j m u r ⟨false, .inr (), v⟩ =
        ⟨false, .inr (), i⟩ := by
  have h₀ := X.transport_apply j m u r false ⟨.inr (), v⟩
  have h := sigmaCongrRight_trans_cast_apply (I := fun c p => (X.carryPart j p c).Ix)
    (r.atAnchor_eq_translate_zero u).symm (X.translateCarryChild j u (r.atAnchor 0)) (.inr ()) v
  exact ⟨_, h₀.trans (congrArg (Sigma.mk false) h)⟩

private theorem nonCarry_mass_carry (X : Item5PrimitivePrefix D)
    (j : ℕ) (p : Item5RemainderSlot) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (X.addressRemainder j p).Ix) :
    trimOccurrenceMass (X.nonCarryTrimInput j p) F w W (X.carryEmbed j p v) = 0 := by
  apply ite_eq_right
  intro h
  obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp h
  exact hnot (Finset.mem_map_of_mem _ ((X.carryEmbed_mem_select j p F v).mp hmem))

private theorem nonCarry_mass_of_wick (X : Item5PrimitivePrefix D)
    (j : ℕ) (p : Item5RemainderSlot) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (X.addressFieldRows j p (X.addressRemainder j)).Ix) :
    trimOccurrenceMass (X.nonCarryTrimInput j p) F w W ⟨true, v⟩ =
      trimOccurrenceMass (X.addressFieldRows j p (X.addressRemainder j)) F w W v := by
  have hnot : (⟨true, v⟩ : (X.addressField j p (X.addressRemainder j)).Ix) ∉
      (X.inheritedCarryTrimInput j p).select F := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hb : false = true := congrArg Sigma.fst hi
    cases hb
  have he : trimOccurrenceMass (X.nonCarryTrimInput j p) F w W ⟨true, v⟩ =
      trimOccurrenceMass (X.addressField j p (X.addressRemainder j)) F w W ⟨true, v⟩ := by
    let a : (X.addressField j p (X.addressRemainder j)).Ix := ⟨true, v⟩
    have hs : a ∈ (X.nonCarryTrimInput j p).select F ↔
        a ∈ (X.addressField j p (X.addressRemainder j)).select F :=
      Finset.mem_sdiff.trans (and_iff_left hnot)
    unfold trimOccurrenceMass
    by_cases h : a ∈ (X.addressField j p (X.addressRemainder j)).select F
    · exact (ite_eq_left (hs.mpr h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (hs.not.mpr h)).trans (ite_eq_right h).symm
  exact he.trans (Item5CenteredAddress.bindUniv_occurrenceMass (X.fieldPart j p) F w W ⟨true, v⟩)

private theorem positive_word_ne_nil {m : ℕ} (r : Item5RelativeSourceSlot m) (u : Pt) :
    (r.atAnchor u).word ≠ [] := by
  intro h
  have hlen : (r.atAnchor u).word.length = m + 1 := List.length_ofFn
  rw [h] at hlen
  exact Nat.succ_ne_zero m hlen.symm

private theorem nonCarry_mass_local (X : Item5PrimitivePrefix D)
    (j : ℕ) (p : Item5RemainderSlot) (hp : p.word ≠ []) (F : Item5Cutoff)
    (τ : ℝ) (keep : List (Option ℕ) → Prop) (W : ENNReal)
    (v : (X.carryPart j p (.inr ())).Ix) :
    trimOccurrenceMass (X.nonCarryTrimInput j p) F (Item5AddressFamily.allSegmentsWeight D τ keep)
      W ⟨false, .inr (), v⟩ =
      W * (‖X.positiveLocal j p‖ₑ * (if keep [] then 1 else 0)) := by
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let a : (X.addressField j p (X.addressRemainder j)).Ix := ⟨false, .inr (), v⟩
  have hnot : a ∉ (X.inheritedCarryTrimInput j p).select F := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hc : (Sum.inl () : Item5CarryPart) = .inr () :=
      congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj hi).2)
    cases hc
  have he : trimOccurrenceMass (X.nonCarryTrimInput j p) F w W a =
      trimOccurrenceMass (X.addressField j p (X.addressRemainder j)) F w W a := by
    have hs : a ∈ (X.nonCarryTrimInput j p).select F ↔
        a ∈ (X.addressField j p (X.addressRemainder j)).select F :=
      Finset.mem_sdiff.trans (and_iff_left hnot)
    unfold trimOccurrenceMass
    by_cases h : a ∈ (X.addressField j p (X.addressRemainder j)).select F
    · exact (ite_eq_left (hs.mpr h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (hs.not.mpr h)).trans (ite_eq_right h).symm
  have hpart := Item5CenteredAddress.bindUniv_occurrenceMass (X.fieldPart j p) F w W a
  have hc := Item5CenteredAddress.bindUniv_occurrenceMass (X.carryPart j p) F w W
    ⟨.inr (), v⟩
  have hf : X.carryPart j p (.inr ()) = Item5AddressFamily.single (X.positiveLocal j p) := by
    unfold carryPart
    exact ite_eq_right (fun h => hp h.1)
  have hm := Item5CenteredAddress.occurrenceMass_cast hf F w W v
  have hsingle (i : Unit) :
      trimOccurrenceMass (Item5AddressFamily.single (X.positiveLocal j p)) F w W i =
        W * (‖X.positiveLocal j p‖ₑ * (if keep [] then 1 else 0)) := by
    have hmem : i ∈ (Item5AddressFamily.single (X.positiveLocal j p)).select F :=
      Finset.mem_univ i
    have hw : w [] [] [] = if keep [] then 1 else 0 := by
      by_cases hk : keep [] <;> simp [w, Item5AddressFamily.allSegmentsWeight, hk]
    unfold trimOccurrenceMass
    exact (ite_eq_left hmem).trans (congrArg (fun z => W * (‖X.positiveLocal j p‖ₑ * z)) hw)
  exact he.trans (hpart.trans (hc.trans (hm.trans (hsingle _))))

private theorem carryLocal_eq_single (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (hp : p.word ≠ []) :
    X.carryPart j p (.inr ()) = Item5AddressFamily.single (X.positiveLocal j p) := by
  unfold carryPart
  exact ite_eq_right (fun h => hp h.1)

/-- On the original positive trim cutoff the complement of the normalized
carry consists of the prescribed singleton local and the complete Wick
rows. The local contribution is zero under any tag requiring an
ordinary endpoint. -/
theorem nonCarryTrimInput_env_of_wick_and_sourceActivity (X : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b C : ℝ} (hb : 0 ≤ b) (hΓ : ∀ e v w, ‖X.source j e v w‖ ≤ C) {wick : ENNReal} :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Env (item5RelativeOccurrenceRow (fun p => X.addressFieldRows j p (X.addressRemainder j))
      (X.unchangedWickTransport j m) F w κ b s t) wick →
    Env (item5RelativeOccurrenceRow (X.nonCarryTrimInput j)
      (X.inheritedCarryTrimInputTransport j m) F w κ b s t)
      ((if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) + wick) := by
  intro s t w hwick
  let localCap := if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
    (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0
  let caps (c : Bool) := if c then wick else localCap
  let B := X.nonCarryTrimInput j
  let pull := X.inheritedCarryTrimInputTransport j m
  let R := Item5RelativeSourceSlot m
  let I (r : R) (c : Bool) := (X.fieldPart j (r.atAnchor 0) c).Ix
  let out : Pt → (Σ r, Σ c, I r c) → ENNReal := item5RelativeOccurrenceRow B pull F w κ b s t
  change Env out (caps false + caps true)
  refine @Env.of_boolFibres Pt R I out caps (fun c => ?_)
  cases c with
  | true =>
    refine hwick.of_le (fun u ⟨r, v⟩ => ?_) le_rfl
    have hL := relativeOccurrenceRow_trimOccurrenceMass B pull F w κ b s t u r ⟨true, v⟩
    have hR := relativeOccurrenceRow_trimOccurrenceMass
      (fun p => X.addressFieldRows j p (X.addressRemainder j))
      (X.unchangedWickTransport j m) F w κ b s t u r v
    have h := X.transport_apply j m u r true v
    have he : trimOccurrenceMass (B (r.atAnchor u)) F w (r.weight κ b s t u)
        (pull u r ⟨true, v⟩) = trimOccurrenceMass (B (r.atAnchor u)) F w (r.weight κ b s t u)
          ⟨true, X.unchangedWickTransport j m u r v⟩ :=
      congrArg (trimOccurrenceMass (B (r.atAnchor u)) F w (r.weight κ b s t u)) h
    have hw := X.nonCarry_mass_of_wick j (r.atAnchor u) F w (r.weight κ b s t u)
      (X.unchangedWickTransport j m u r v)
    have hMass := he.trans hw
    dsimp only [out]
    exact (hL.trans (hMass.trans hR.symm)).le
  | false =>
    let loc (u : Pt) (r : R) :=
      r.weight κ b s t u * (‖X.positiveLocal j (r.atAnchor u)‖ₑ * (if keep [] then 1 else 0))
    have hl : Env loc localCap := by
      by_cases hk : keep []
      · have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        have ht : t = s / 2 := infraredScale_succ D.shell j
        simp only [localCap, hk, and_true]
        refine (item5_relativePreparedLocal_env_of_activity
          (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j) m κ b s C hΓ).of_le ?_ le_rfl
        intro u r
        change r.weight κ b s t u * (‖X.positiveLocal j (r.atAnchor u)‖ₑ * _) ≤ _
        simp only [hk, ite_true, mul_one, ht]
        apply mul_le_mul_left
        have hd : (0 : ℝ) ≤ -engineeringDimension (r.1 + 2) (m + 1) +
            (jetWordOrder r.2.2 : ℝ) := by
          unfold engineeringDimension
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) r.1, Nat.cast_nonneg (α := ℝ) m,
            Nat.cast_nonneg (α := ℝ) (jetWordOrder r.2.2)]
        simpa only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
          r.weight_halve_le_of_le_exponent u κ b s 0 hb hs hd
      · refine ⟨fun _ => 0, fun u r => ?_, by simp [localCap, hk]⟩
        simp [loc, hk]
    let localIx (r : R) : (X.carryPart j (r.atAnchor 0) (.inr ())).Ix :=
      (Equiv.cast (congrArg Item5AddressFamily.Ix
        (X.carryLocal_eq_single j (r.atAnchor 0) (positive_word_ne_nil r 0)))).symm ()
    let embed (r : R) : Σ r, I r false := ⟨r, .inr (), localIx r⟩
    refine hl.fiber embed ?_
    rintro u ⟨r, c, v⟩
    cases c with
    | inl k =>
      cases k
      change trimOccurrenceMass (B (r.atAnchor u)) F w (r.weight κ b s t u)
        (pull u r (X.carryEmbed j (r.atAnchor 0) v)) ≤ _
      rw [X.carryEmbed_transport j m u r v, X.nonCarry_mass_carry]
      exact zero_le
    | inr k =>
      cases k
      change trimOccurrenceMass (B (r.atAnchor u)) F w (r.weight κ b s t u)
        (pull u r ⟨false, .inr (), v⟩) ≤ _
      obtain ⟨i, hi⟩ := X.transport_apply_local j m u r v
      rw [hi, X.nonCarry_mass_local j (r.atAnchor u) (positive_word_ne_nil r u)]
      have hv : localIx r = v := by
        apply (Equiv.cast (congrArg Item5AddressFamily.Ix
          (X.carryLocal_eq_single j (r.atAnchor 0) (positive_word_ne_nil r 0)))).injective
        exact Subsingleton.elim (α := Unit) _ _
      have he : embed r = ⟨r, .inr (), v⟩ :=
        congrArg (fun i => (⟨r, .inr (), i⟩ : Σ r, I r false)) hv
      exact ENNReal.le_tsum (f := fun i : {i // embed i = ⟨r, .inr (), v⟩} => loc u i.val)
        ⟨r, he⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
