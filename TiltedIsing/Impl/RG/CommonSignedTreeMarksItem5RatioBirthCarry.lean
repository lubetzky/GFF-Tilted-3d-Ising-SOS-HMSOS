-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthRequest
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # Incoming ratio births in the positive identity carry -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem ratioCarry_count_le (k : ℕ) :
    (k : ℝ) * (2 / 3 : ℝ) ^ k ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> norm_num
    · rw [Nat.cast_succ, pow_succ]
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_not_gt hk
      calc
        _ = ((k + 1 : ℝ) * (2 / 3)) * (2 / 3 : ℝ) ^ k := by ring
        _ ≤ (k : ℝ) * (2 / 3 : ℝ) ^ k := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 1 := ih

/-- Keep the incoming spatial weight while changing the engineering and
jet weights to the half scale. -/
theorem Item5RelativeSourceSlot.weight_halve_le_of_le_exponent {m : ℕ}
    (r : Item5RelativeSourceSlot m) (u : Pt) (κ b s d : ℝ) (hb : 0 ≤ b) (hs : 0 < s)
    (hd : d ≤ -engineeringDimension (r.1 + 2) (m + 1) + (jetWordOrder r.2.2 : ℝ)) :
    r.weight κ b s (s / 2) u ≤ ENNReal.ofReal ((2 : ℝ) ^ (-d)) * r.weight κ b s s u := by
  let n := r.1 + 2
  let a := jetWordOrder r.2.2
  let D := -engineeringDimension n (m + 1) + (a : ℝ)
  let p := item5TranslateSourcePlacement n m 0 u r.2.1
  let W := b ^ n / (n.factorial : ℝ)
  let L := Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val))))
  have heval (t : ℝ) (ht : 0 < t) :
      r.weight κ b s t u = ENNReal.ofReal (W * t ^ D * L) := by
    change ENNReal.ofReal (W * t ^ (-engineeringDimension n (m + 1)) * t ^ a * L) = _
    rw [← Real.rpow_natCast t a, mul_assoc W, ← Real.rpow_add ht]
  have ht : (s / 2) ^ D = (2 : ℝ) ^ (-D) * s ^ D := by
    rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_inv_mul]
  have hw : 0 ≤ W := by dsimp [W]; positivity
  rw [heval (s / 2) (by positivity), heval s hs, ← ENNReal.ofReal_mul (by positivity), ht]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2 : ℝ) ^ (-D) * (W * s ^ D * L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hd)) (by positivity)

private theorem Item5RelativeSourceSlot.weight_halveCarry_le {m : ℕ}
    (r : Item5RelativeSourceSlot m) (u : Pt) (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) :
    r.weight κ b s (s / 2) u ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - (((r.1 + 2) / 2 : ℕ) : ℝ))) * r.weight κ b s s u := by
  let n := r.1 + 2
  let k : ℕ := n / 2
  let a := jetWordOrder r.2.2
  have hk : (k : ℝ) * 2 ≤ n := by exact_mod_cast (Nat.div_mul_le_self n 2)
  have hD : (k : ℝ) - 1 ≤ -engineeringDimension n (m + 1) + (a : ℝ) := by
    unfold engineeringDimension
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) m]
  have he : -((k : ℝ) - 1) = 1 - (k : ℝ) := by ring
  simpa only [he] using r.weight_halve_le_of_le_exponent u κ b s ((k : ℝ) - 1) hb hs hD

private theorem Item5CarryMark.ratioOccurrenceMass_eq
    {D : KernelChart} {j : ℕ} (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (s : Item5RemainderSlot) (old marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (k : Fin (s.degree / 2)) (v : (old s).Ix) :
    let z := item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
      (fun _ => (1 + KernelChart.z K)⁻¹) k
    Item5RemainderSlot.trimOccurrenceMass (addressFamily (D := D) H K Γ Γ' s old marked)
        F w W ⟨.inr (.inl k), v⟩ =
      ‖z‖ₑ * Item5RemainderSlot.trimOccurrenceMass (old s) F w W v := by
  intro z
  let A : Item5CarryMark s → Item5AddressFamily
    | .inl _ => (marked s).scale ((1 + KernelChart.z K)⁻¹ ^ (s.degree / 2))
    | .inr (.inl i) => (old s).scale (item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z K)⁻¹) i)
    | .inr (.inr _) => Item5AddressFamily.single
        ((Item5CenteredState.localState D).prepared K Γ' s.word s.degree s.legs s.positions -
          (Item5CenteredState.localState D).prepared H Γ s.word s.degree s.legs s.positions)
  let S := Item5AddressFamily.bind (fun _ => Finset.univ) A
  let a : S.Ix := ⟨.inr (.inl k), v⟩
  change Item5RemainderSlot.trimOccurrenceMass S F w W a = _
  have hmem : a ∈ S.select F ↔ v ∈ (old s).select F := by
    change (⟨.inr (.inl k), v⟩ : Σ i, (A i).Ix) ∈
        (Finset.univ : Finset (Item5CarryMark s)).sigma (fun i => (A i).select F) ↔ _
    exact ⟨fun hv => (Finset.mem_sigma.mp hv).2,
      fun hv => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hv⟩⟩
  unfold Item5RemainderSlot.trimOccurrenceMass
  by_cases hv : v ∈ (old s).select F
  · rw [ite_eq_left (hmem.mpr hv), ite_eq_left hv]
    change W * (‖z * (old s).coefficient v‖ₑ * _) = ‖z‖ₑ * (W * (‖(old s).coefficient v‖ₑ * _))
    rw [enorm_mul]
    ac_rfl
  · rw [ite_eq_right (hmem.not.mpr hv), ite_eq_right hv, mul_zero]

private theorem ratioCarry_single_le {k : ℕ} (i : Fin k) {x y : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hIx : ‖x⁻¹‖ ≤ 4 / 3) (hIy : ‖y⁻¹‖ ≤ 4 / 3) :
    ‖item5ProductMark (fun _ => x⁻¹) (fun _ => y⁻¹) i‖ ≤ (4 / 3 : ℝ) ^ (k + 1) * ‖y - x‖ := by
  have hdiff : ‖y⁻¹ - x⁻¹‖ ≤ (4 / 3 : ℝ) ^ 2 * ‖y - x‖ := by
    simpa only [pow_one, Nat.reduceAdd, Nat.cast_one, one_mul] using
      item5_norm_invPower_sub_le hy hx (by norm_num : (0 : ℝ) ≤ 4 / 3) hIy hIx 1
  have hprod :
      ‖∏ j ∈ Finset.univ.erase i, if j < i then y⁻¹ else x⁻¹‖ ≤ (4 / 3 : ℝ) ^ (k - 1) := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, (4 / 3 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => by split <;> assumption)
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
  rw [item5ProductMark, norm_mul]
  refine (mul_le_mul hprod hdiff (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← pow_add]
  congr 2
  have hk := i.isLt
  omega

/-- The original positive ratio carry, summed over its marked inverse
factors and predecessor occurrences, has a translation-uniform bound.
The outgoing engineering weight pays the number of marked slots. The
same cutoff and segment function occur on both sides, so the tagged
bound is inherited from the old remainder even at zero activity. -/
theorem Item5PrimitivePrefix.ratioCarry_env_of_predecessor
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b : ℝ} (hb : 0 ≤ b) {cap : ENNReal}
    (hX : 1 + (X.history j).2 ≠ 0) (hY : 1 + (Y.history j).2 ≠ 0)
    (hIX : ‖(1 + (X.history j).2)⁻¹‖ ≤ 4 / 3)
    (hIY : ‖(1 + (Y.history j).2)⁻¹‖ ≤ 4 / 3) :
    let s := infraredScale D.shell j
    let A := X.addressRemainder j
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let pull := D.item5PositiveAddressTransport.remainder X j m
    Env (item5RelativeOccurrenceRow A pull F w κ b s s) cap →
    Env (fun u (v : Σ r : Item5RelativeSourceSlot m, Fin ((r.1 + 2) / 2) × (A (r.atAnchor 0)).Ix) =>
      let slot := v.1.atAnchor u
      let C := Item5CarryMark.addressFamily (D := D) H K (X.source j) (Y.source j) slot
        A (X.addressRemainderChange Y j)
      Item5RemainderSlot.trimOccurrenceMass C F w (v.1.weight κ b s (s / 2) u)
        ⟨.inr (.inl v.2.1), pull u v.1 v.2.2⟩)
      (ENNReal.ofReal (3 * ‖(Y.history j).2 - (X.history j).2‖) * cap) := by
  intro s A H K pull h
  obtain ⟨B, hB, hsum⟩ := h
  let d := ‖(Y.history j).2 - (X.history j).2‖
  let P (k : ℕ) := ENNReal.ofReal ((2 : ℝ) ^ (1 - (k : ℝ)) * (4 / 3 : ℝ) ^ (k + 1) * d)
  refine ⟨fun v => P ((v.1.1 + 2) / 2) * B ⟨v.1, v.2.2⟩, ?_, ?_⟩
  · rintro u ⟨r, k, v⟩
    let slot := r.atAnchor u
    let i := pull u r v
    let z := item5ProductMark (fun _ => (1 + (X.history j).2)⁻¹)
      (fun _ => (1 + (Y.history j).2)⁻¹) k
    have hz : ‖z‖ₑ ≤ ENNReal.ofReal ((4 / 3 : ℝ) ^ ((r.1 + 2) / 2 + 1) * d) := by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa only [z, d, add_sub_add_left_eq_sub] using ratioCarry_single_le k hX hY hIX hIY
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hw := r.weight_halveCarry_le u κ b s hb hs
    let C := Item5CarryMark.addressFamily (D := D) H K (X.source j) (Y.source j) slot
      A (X.addressRemainderChange Y j)
    change Item5RemainderSlot.trimOccurrenceMass C F w (r.weight κ b s (s / 2) u)
      ⟨.inr (.inl k), i⟩ ≤ P ((r.1 + 2) / 2) * B ⟨r, v⟩
    have he := Item5CarryMark.ratioOccurrenceMass_eq (D := D) H K (X.source j) (Y.source j) slot A
      (X.addressRemainderChange Y j) F w (r.weight κ b s (s / 2) u) k i
    rw [he]
    refine le_trans ?_ (mul_le_mul_right (hB u ⟨r, v⟩) _)
    change ‖z‖ₑ * Item5RemainderSlot.trimOccurrenceMass (A slot) F w _ i ≤
      P ((r.1 + 2) / 2) * item5RelativeOccurrenceRow A pull F w κ b s s u ⟨r, v⟩
    change ‖z‖ₑ * (if i ∈ (A slot).select F then r.weight κ b s (s / 2) u *
        (‖(A slot).coefficient i‖ₑ * w ((A slot).ordinaryEndpoints i)
          ((A slot).wickLinks i) ((A slot).endpointLinks i)) else 0) ≤
      P ((r.1 + 2) / 2) * (if i ∈ (A slot).select F then r.weight κ b s s u *
        (‖(A slot).coefficient i‖ₑ * w ((A slot).ordinaryEndpoints i)
          ((A slot).wickLinks i) ((A slot).endpointLinks i)) else 0)
    by_cases hi : i ∈ (A slot).select F
    · simp only [hi, ite_true]
      calc
          _ ≤ ENNReal.ofReal ((4 / 3 : ℝ) ^ ((r.1 + 2) / 2 + 1) * d) *
                ((ENNReal.ofReal ((2 : ℝ) ^ (1 - (((r.1 + 2) / 2 : ℕ) : ℝ))) * r.weight κ b s s u) * _) :=
            mul_le_mul' hz (mul_le_mul_left hw _)
          _ = _ := by
            let k₀ := (r.1 + 2) / 2
            have he : P k₀ = ENNReal.ofReal ((2 : ℝ) ^ (1 - (k₀ : ℝ))) *
                ENNReal.ofReal ((4 / 3 : ℝ) ^ (k₀ + 1) * d) := by
              unfold P
              rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
            rw [he]
            dsimp only [k₀]
            ac_rfl
    · simp only [hi, ite_false, mul_zero, le_refl]
  · rw [ENNReal.tsum_sigma' (f := fun v : Σ r : Item5RelativeSourceSlot m,
        Fin ((r.1 + 2) / 2) × (A (r.atAnchor 0)).Ix =>
          P ((v.1.1 + 2) / 2) * B ⟨v.1, v.2.2⟩)]
    have hprice (k : ℕ) : (k : ENNReal) * P k ≤ ENNReal.ofReal (3 * d) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have he : (2 : ℝ) ^ (1 - (k : ℝ)) * (4 / 3 : ℝ) ^ (k + 1) =
          (8 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast, pow_succ, div_eq_mul_inv,
          ← inv_pow, show (2 / 3 : ℝ) = (4 / 3 : ℝ) * 2⁻¹ by norm_num, mul_pow]
        ring
      rw [he]
      calc
        _ = (8 / 3 * ((k : ℝ) * (2 / 3 : ℝ) ^ k)) * d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [ratioCarry_count_le k]) (norm_nonneg _)
    have htotal : (∑' r : Item5RelativeSourceSlot m, ∑' v, B ⟨r, v⟩) ≤ cap :=
      (ENNReal.tsum_sigma' (f := B)).symm.trans_le hsum
    refine le_trans ?_ (mul_le_mul_right htotal _)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    rw [ENNReal.tsum_prod (f := fun (_ : Fin ((r.1 + 2) / 2)) v => P ((r.1 + 2) / 2) * B ⟨r, v⟩)]
    simp only [ENNReal.tsum_mul_left, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_left (hprice _) _

end TiltedIsing.Impl.RG.Packet3
