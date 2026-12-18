-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveProductionEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedCarryColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedInput
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalRow
import Mathlib.Tactic

/-! # Pretrim source carry at the production occurrence indices -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceCarry_pretrimWeight_le {m : ℕ} (r : Item5RelativeSourceSlot m)
    (ζ : ℂ) (κ b s : ℝ) (u : Pt) (hb : 0 ≤ b) (hs : 0 < s)
    (hζ : ‖ζ⁻¹‖ ≤ 2) :
    r.weight κ b s (s / 2) u * ‖ζ⁻¹ ^ ((r.1 + 2) / 2)‖ₑ ≤
      2 * r.weight κ b s s u := by
  let n := r.1 + 2
  let a := jetWordOrder r.2.2
  let d := -engineeringDimension n (m + 1)
  let e := d + (a : ℝ)
  let p := item5TranslateSourcePlacement n m 0 u r.2.1
  let L := Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val))))
  let W := b ^ n / (n.factorial : ℝ)
  have hN : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show n / 2 * 2 ≤ n by omega)
  have hd : ((n / 2 : ℕ) : ℝ) - e ≤ 1 := by
    dsimp only [e, d, engineeringDimension]
    push_cast
    linarith only [hN, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) a]
  have hn : (2 : ℝ) ^ (-e) * ‖ζ⁻¹ ^ (n / 2)‖ ≤ 2 := by
    rw [norm_pow]
    calc
      _ ≤ (2 : ℝ) ^ (-e) * (2 : ℝ) ^ (n / 2 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ _) (by positivity)
      _ = (2 : ℝ) ^ (((n / 2 : ℕ) : ℝ) - e) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
      _ = 2 := Real.rpow_one _
  have heval (t : ℝ) (ht : 0 < t) :
      r.weight κ b s t u = ENNReal.ofReal (W * t ^ e * L) := by
    change ENNReal.ofReal (W * t ^ d * t ^ a * L) = _
    rw [← Real.rpow_natCast t a, mul_assoc W, ← Real.rpow_add ht]
  rw [heval (s / 2) (by positivity), heval s hs, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.div_rpow hs.le (by norm_num), div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = (W * s ^ e * L) * ((2 : ℝ) ^ (-e) * ‖ζ⁻¹ ^ (n / 2)‖) := by ring
    _ ≤ (W * s ^ e * L) * 2 := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

namespace Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

/-- Assemble the untouched sourced field envelope on the full production
carrier. The predecessor and remaining occurrences partition the
original cutoff, including coincident spatial labels. -/
theorem addressField_production_env_of_predecessor_and_wick (X : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b C : ℝ} (hb : 0 ≤ b) (hζ : ‖(1 + (X.history j).2)⁻¹‖ ≤ 2)
    (hSource : ∀ e v w, ‖X.source j e v w‖ ≤ C) {prior wick : ENNReal} :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let P := X.addressRemainder j
    let A (p : Item5RemainderSlot) := X.addressField j p P
    let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
      (X.translateField j u (X.translateRemainder u j) (r.atAnchor 0)).trans
        (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
    Env (item5RelativeOccurrenceRow P (D.item5PositiveAddressTransport.remainder X j m)
      F w κ b s s) prior →
    Env (item5RelativeOccurrenceRow (fun p => X.addressFieldRows j p P)
      (X.fieldRowsTransport j m) F w κ b s t) wick →
    Env (item5RelativeOccurrenceRow A (T m) F w κ b s t)
      (2 * prior + ((if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) + wick)) := by
  intro s t w P A T hPrior hWick
  let U := X.inheritedCarryTrimInputTransport j m
  let R := D.item5PositiveAddressTransport.remainder X j m
  let I := Σ r : Item5RelativeSourceSlot m, (P (r.atAnchor 0)).Ix
  let J := Σ r : Item5RelativeSourceSlot m, (X.inheritedCarryTrimInput j (r.atAnchor 0)).Ix
  let embed (v : I) : J :=
    ⟨v.1, X.carryEmbed j (v.1.atAnchor 0) v.2⟩
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hCarry :
      Env (item5RelativeOccurrenceRow (X.inheritedCarryTrimInput j) U F w κ b s t)
        (2 * prior) := by
    obtain ⟨B, hB, hsum⟩ := hPrior
    classical
    let M (i : I) := 2 * B i
    refine ⟨fun v => ∑' i : {i // embed i = v}, M i.val, ?_, ?_⟩
    · rintro u ⟨r, v⟩
      let p := r.atAnchor u
      let a := U u r v
      by_cases ha : a ∈ (X.inheritedCarryTrimInput j p).select F
      · obtain ⟨i, hi, hai⟩ := Finset.mem_map.mp (show
          a ∈ ((P p).select F).map (X.carryEmbed j p) from ha)
        let i₀ := (R u r).symm i
        have hi₀ : R u r i₀ = i := (R u r).apply_symm_apply i
        have hv : X.carryEmbed j (r.atAnchor 0) i₀ = v := by
          apply (U u r).injective
          change X.inheritedCarryTrimInputTransport j m u r
            (X.carryEmbed j (r.atAnchor 0) i₀) = a
          rw [X.carryEmbed_transport j m u r i₀, hi₀]
          exact hai
        have hrow := relativeOccurrenceRow_trimOccurrenceMass
          (X.inheritedCarryTrimInput j) U F w κ b s t u r v
        have hP := relativeOccurrenceRow_trimOccurrenceMass P R F w κ b s s u r i₀
        have hWeight := sourceCarry_pretrimWeight_le r (1 + (X.history j).2) κ b s u hb hs hζ
        have ht : t = s / 2 := infraredScale_succ D.shell j
        rw [← ht] at hWeight
        let W := r.weight κ b s t u
        let e := ‖(P p).coefficient i‖ₑ * w ((P p).ordinaryEndpoints i)
          ((P p).wickLinks i) ((P p).endpointLinks i)
        have hFull : trimOccurrenceMass (X.inheritedCarryTrimInput j p) F w W
            (X.carryEmbed j p i) = trimOccurrenceMass (A p) F w W (X.carryEmbed j p i) := by
          unfold trimOccurrenceMass
          have hmem : X.carryEmbed j p i ∈ (X.inheritedCarryTrimInput j p).select F :=
            Finset.mem_map_of_mem _ hi
          exact (ite_eq_left hmem).trans
            (ite_eq_left ((X.carryEmbed_mem_select j p F i).mpr hi)).symm
        have hparts := (Item5CenteredAddress.bindUniv_occurrenceMass (X.fieldPart j p)
          F w W ⟨false, .inl (), i⟩).trans
          (Item5CenteredAddress.bindUniv_occurrenceMass (X.carryPart j p)
            F w W ⟨.inl (), i⟩)
        change trimOccurrenceMass (A p) F w W (X.carryEmbed j p i) =
          trimOccurrenceMass (X.carryPart j p (.inl ())) F w W i at hparts
        have hScale : trimOccurrenceMass (X.carryPart j p (.inl ())) F w W i =
            (W * ‖(1 + (X.history j).2)⁻¹ ^ ((r.1 + 2) / 2)‖ₑ) * e := by
          change trimOccurrenceMass ((P p).scale
            ((1 + (X.history j).2)⁻¹ ^ ((r.1 + 2) / 2))) F w W i = _
          rw [trimOccurrenceMass_scale]
          unfold trimOccurrenceMass
          rw [ite_eq_left hi]
          change ‖(1 + (X.history j).2)⁻¹ ^ ((r.1 + 2) / 2)‖ₑ * (W * e) = _
          ac_rfl
        have hOld : item5RelativeOccurrenceRow P R F w κ b s s u ⟨r, i₀⟩ =
            r.weight κ b s s u * e := by
          rw [hP, hi₀]
          unfold trimOccurrenceMass
          rw [ite_eq_left hi]
        have hChange := congrArg (trimOccurrenceMass (X.inheritedCarryTrimInput j p) F w W) hai
        calc
          _ = (W * ‖(1 + (X.history j).2)⁻¹ ^ ((r.1 + 2) / 2)‖ₑ) * e :=
            hrow.trans (hChange.symm.trans (hFull.trans (hparts.trans hScale)))
          _ ≤ (2 * r.weight κ b s s u) * e := mul_le_mul' hWeight le_rfl
          _ = 2 * item5RelativeOccurrenceRow P R F w κ b s s u ⟨r, i₀⟩ := by
            rw [hOld, mul_assoc]
          _ ≤ M ⟨r, i₀⟩ := mul_le_mul' le_rfl (hB u _)
          _ ≤ _ := ENNReal.le_tsum (f := fun i : {i // embed i = ⟨r, v⟩} => M i.val)
            ⟨⟨r, i₀⟩, congrArg (Sigma.mk r) hv⟩
      · rw [relativeOccurrenceRow_trimOccurrenceMass]
        exact (ite_eq_right ha).trans_le zero_le
    · calc
        _ = ∑' v : Σ j : J, {i // embed i = j}, M v.2.val := (ENNReal.tsum_sigma' _).symm
        _ = ∑' i : I, M i := (Equiv.sigmaFiberEquiv embed).tsum_eq M
        _ ≤ 2 * prior := ENNReal.tsum_mul_left.trans_le (mul_le_mul' le_rfl hsum)
  have hOther := X.nonCarryTrimInput_env_of_wick_and_sourceActivity j m F τ keep hb hSource
    (show Env (item5RelativeOccurrenceRow (m := m) (fun p => X.addressFieldRows j p P)
      (X.unchangedWickTransport j m) F w κ b s t) wick
      from hWick)
  have hpoint (u : Pt) (r : Item5RelativeSourceSlot m) (i : (A (r.atAnchor 0)).Ix) :
      item5RelativeOccurrenceRow A (T m) F w κ b s t u ⟨r, i⟩ ≤
        item5RelativeOccurrenceRow (X.inheritedCarryTrimInput j) U F w κ b s t u ⟨r, i⟩ +
        item5RelativeOccurrenceRow (X.nonCarryTrimInput j) U F w κ b s t u ⟨r, i⟩ := by
    let p := r.atAnchor u
    let a := T m u r i
    let W := r.weight κ b s t u
    have h := ite_mem_eq_add_sdiff ((A p).select F) ((X.inheritedCarryTrimInput j p).select F)
      a (X.inheritedCarryTrimInput_select_subset j p F)
      (W * (‖(A p).coefficient a‖ₑ * w ((A p).ordinaryEndpoints a)
        ((A p).wickLinks a) ((A p).endpointLinks a)))
    exact (relativeOccurrenceRow_trimOccurrenceMass A (T m) F w κ b s t u r i).trans_le
      (h.trans_le (add_le_add
        (relativeOccurrenceRow_trimOccurrenceMass (X.inheritedCarryTrimInput j) U
          F w κ b s t u r i).symm.le
        (relativeOccurrenceRow_trimOccurrenceMass (X.nonCarryTrimInput j) U
          F w κ b s t u r i).symm.le))
  exact (hCarry.add hOther).of_le (fun u ⟨r, i⟩ => hpoint u r i) le_rfl

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
