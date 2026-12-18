-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionFieldCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstTrim

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalBirth
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedStep
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm
import Mathlib.Tactic

/-! # Ordinary untrimmed occurrence mass for production exhaustion -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

private theorem weight_pretrim_normalize_le (i : Item5OrdinaryRow) (ζ : ℂ)
    (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (hζ : ‖ζ⁻¹‖ ≤ 2) :
    i.weight κ b s (s / 2) * ‖ζ⁻¹ ^ ((i.1 + 1) / 2)‖ₑ ≤
      4 * i.weight κ b s s := by
  let n := i.1 + 1
  let a := jetWordOrder i.2.1
  let d := (n : ℝ) / 2 - 2
  let e := d + (a : ℝ)
  let W := b ^ n
  let L := Real.exp (κ * wickSpatialLength (wickSpatialSites s i.2.2.val))
  have hN : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (by exact_mod_cast (show n / 2 * 2 ≤ n by omega))
  have hd : ((n / 2 : ℕ) : ℝ) - e ≤ 2 := by
    dsimp only [e, d]
    linarith only [hN, Nat.cast_nonneg (α := ℝ) a]
  have hn : (2 : ℝ) ^ (-e) * ‖ζ⁻¹ ^ (n / 2)‖ ≤ 4 := by
    rw [norm_pow]
    calc
      _ ≤ (2 : ℝ) ^ (-e) * (2 : ℝ) ^ (n / 2 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ _) (by positivity)
      _ = (2 : ℝ) ^ (((n / 2 : ℕ) : ℝ) - e) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
      _ = 4 := by norm_num
  let f := ((n.factorial : ℕ) : ENNReal)⁻¹
  have heval (t : ℝ) (ht : 0 < t) :
      i.weight κ b s t = f * ENNReal.ofReal (W * t ^ e * L) := by
    change ENNReal.ofReal (W * t ^ d) * f * ENNReal.ofReal (t ^ a * L) = _
    calc
      _ = f * (ENNReal.ofReal (W * t ^ d) * ENNReal.ofReal (t ^ a * L)) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast t a, Real.rpow_add ht]
        congr 2
        ring
  rw [heval (s / 2) (by positivity), heval s hs, ← ofReal_norm]
  calc
    _ = f * ENNReal.ofReal ((W * (s / 2) ^ e * L) * ‖ζ⁻¹ ^ (n / 2)‖) := by
      change (f * ENNReal.ofReal (W * (s / 2) ^ e * L)) *
        ENNReal.ofReal ‖ζ⁻¹ ^ (n / 2)‖ = _
      rw [ENNReal.ofReal_mul (show 0 ≤ W * (s / 2) ^ e * L by positivity), mul_assoc]
    _ ≤ f * ENNReal.ofReal (4 * (W * s ^ e * L)) := by
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      rw [Real.div_rpow hs.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = (W * s ^ e * L) * ((2 : ℝ) ^ (-e) * ‖ζ⁻¹ ^ (n / 2)‖) := by ring
        _ ≤ (W * s ^ e * L) * 4 := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = _ := by ring
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      ac_rfl

end Item5OrdinaryRow

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem ordinaryLocalCarry_mass_lt_top (X : Item5PrimitivePrefix D)
    (j : ℕ) (keep : List (Option ℕ) → Prop) {κ b : ℝ}
    (hb : 0 ≤ b)
    (hζ : ‖(1 + (X.history j).2)⁻¹‖ ≤ 2) :
    Item5OrdinaryRow.mass (X.ordinaryLocalCarryMass j keep) κ b
      (infraredScale D.shell j) (infraredScale D.shell (j + 1)) < ⊤ := by
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [infraredScale_succ]
  refine (Item5OrdinaryRow.mass_pretrim_le_twice _ κ b s hb hs).trans_lt
    (ENNReal.mul_lt_top (by simp) ?_)
  by_cases hc : j = 0 ∨ ¬ keep [some j]
  · simp [ordinaryLocalCarryMass, hc, Item5OrdinaryRow.mass]
  have hj : j ≠ 0 := fun h => hc (.inl h)
  let H : Hist j := fun k => X.history k.val
  let c := (X.history j).1
  let ζ := 1 + (X.history j).2
  let Q := jetLocalQuartic D.p c.2.2
  let L : JetLocalCoefficients := ⟨c.1, c.2.1, 0⟩
  have hsub : (((D.oldLocal H).add (JetKernel.zero D.p)).add
      ((D.kin j (KernelChart.z H)).smul (-1))) = D.embed j L := by
    unfold KernelChart.oldLocal
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero, c, H, L]
  have hp : (Item5CenteredState.localState D).prepared H (X.source j) [] =
      (((D.embed j L).normalize ζ).add Q).value := by
    simp only [Item5CenteredState.prepared, Item5CenteredState.ordinaryInput,
      ite_eq_right hj, Item5CenteredState.localState, KernelChart.sourceInput]
    change (D.input H ((D.oldLocal H).add (JetKernel.zero D.p))).value = _
    simp only [KernelChart.input, hsub, hj, ite_false]
    rfl
  have hv : X.ordinaryLocalCarryMass j keep = fun r =>
      ‖r.read (((D.embed j L).normalize ζ).add Q)‖ₑ := by
    funext r
    unfold ordinaryLocalCarryMass
    rw [ite_eq_right hc]
    exact congrArg (fun f => ‖f (r.1 + 1) r.2.1 r.2.2.val‖ₑ) hp
  rw [hv, Item5OrdinaryRow.mass_read]
  have hFinite (v : JetLocalCoefficients) :
      wickJoinedNormAt (D.embed j v) κ b s < ⊤ := by
    apply (wickJoinedNormAt_le_normAt_of_degree_le_four _ _ _ _ hs.le
      (item4_embed_le_four D j v)).trans_lt
    cases hD : D.loc with
    | taylor =>
      exact (show (D.embed j v).normAt κ b s ≤ _ by
        simpa only [KernelChart.embed, hD] using
          (JetKernel.localize_normAt_le D.p κ b s hs v)).trans_lt ENNReal.ofReal_lt_top
    | sine =>
      obtain ⟨K, _, hK⟩ := D.sineEmbed_normAt_le_at_scale hD j κ b
      exact (hK v).trans_lt ENNReal.ofReal_lt_top
  apply (wickJoinedNormAt_add_le _ _ _ _ _).trans_lt
  apply ENNReal.add_lt_top.mpr
  refine ⟨?_, (wickJoinedNormAt_jetLocalQuartic_le D.p _ κ b s hs).trans_lt ENNReal.ofReal_lt_top⟩
  rw [← Item5OrdinaryRow.mass_read]
  refine lt_of_le_of_lt (b := Item5OrdinaryRow.mass
    (fun r => 4 * ‖r.read (D.embed j L)‖ₑ) κ b s s) ?_ ?_
  · apply Item5OrdinaryRow.mass_mono _ κ b s s
    intro r
    by_cases hr : 4 < r.1 + 1
    · simp [Item5OrdinaryRow.read, JetKernel.normalize, item4_embed_le_four D j L _ hr]
    · change ‖ζ⁻¹ ^ ((r.1 + 1) / 2) * r.read (D.embed j L)‖ₑ ≤ _
      rw [enorm_mul]
      apply mul_le_mul_left
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, norm_pow]
      apply ENNReal.ofReal_le_ofReal
      exact (pow_le_pow_left₀ (norm_nonneg ζ⁻¹) hζ _).trans
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (r.1 + 1) / 2 ≤ 2 by omega)).trans_eq
          (by norm_num))
  · rw [Item5OrdinaryRow.mass_mul, Item5OrdinaryRow.mass_read]
    exact ENNReal.mul_lt_top (by simp) (hFinite L)

/-- The ordinary production pretrim norm is uniformly finite over the
cutoffs once the ordinary predecessor and complete Wick sums have finite
bounds. The prescribed local is estimated at the actual visited shell. -/
theorem addressField_ordinary_pretrim_le_of_wick (X : Item5PrimitivePrefix D)
    (j : ℕ) {κ b τ : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hz₀ : (X.history 0).2 = 0) (hζ : ‖(1 + (X.history j).2)⁻¹‖ ≤ 2)
    (O W : ENNReal) (hO : O < ⊤) (hW : W < ⊤) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (∀ F : Item5Cutoff, Item5OrdinaryRow.mass
      (fun r => (X.addressRemainder j r.slot).cutoffMass F weight) κ b s s ≤ O) →
    (∀ F : Item5Cutoff, Item5OrdinaryRow.mass
      (fun r => (X.addressFieldRows j r.slot (X.addressRemainder j)).cutoffMass F weight)
      κ b s t ≤ W) →
    ∃ cap : ENNReal, cap < ⊤ ∧ ∀ F : Item5Cutoff, Item5OrdinaryRow.mass
      (fun r => (X.addressField j r.slot (X.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
      κ b s t ≤ cap := by
  intro s t weight hOrd hWick
  let L := Item5OrdinaryRow.mass (X.ordinaryLocalCarryMass j (fun _ => True)) κ b s t
  have hL : L < ⊤ := ordinaryLocalCarry_mass_lt_top X j _ hb hζ
  refine ⟨4 * O + (L + W), ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) hO, ENNReal.add_lt_top.mpr ⟨hL, hW⟩⟩, fun F => ?_⟩
  refine (Item5OrdinaryRow.mass_mono
    (B := fun r => (X.addressField j r.slot (X.addressRemainder j)).cutoffMass F weight)
    (fun r => ?_) κ b s t).trans ?_
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_right
    simp only [weight, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  · have he := funext (X.addressField_ordinary_cutoffMass_eq j F τ (fun _ => True) hz₀)
    rw [he, Item5OrdinaryRow.mass_add, Item5OrdinaryRow.mass_add]
    apply add_le_add _ (add_le_add le_rfl (hWick F))
    refine le_trans (b := 4 * Item5OrdinaryRow.mass
      (fun r => (X.addressRemainder j r.slot).cutoffMass F weight) κ b s s) ?_
      (mul_le_mul' le_rfl (hOrd F))
    unfold Item5OrdinaryRow.mass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    by_cases hr : r.1 = 0
    · simp [hr]
    · simp only [ite_eq_right hr, Item5AddressFamily.cutoffMass_scale, ← mul_assoc]
      rw [show t = s / 2 from infraredScale_succ D.shell j]
      exact mul_le_mul_left (Item5OrdinaryRow.weight_pretrim_normalize_le r _ κ b s hb
        (div_pos D.shell.dStar.property (by positivity)) hζ) _

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
