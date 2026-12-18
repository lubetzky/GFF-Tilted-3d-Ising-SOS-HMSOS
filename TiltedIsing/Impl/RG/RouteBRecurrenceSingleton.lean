-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceScaleGap
import Mathlib.Tactic

/-! # Singleton words in the two-cap recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem testedSingleton_le_of_occurrenceEnvelope
    {G : KernelChart} {κ τ b s B K : ℝ}
    (A : Fin 1 → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (hs : 0 < s) (hb : 0 ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hMass : (∑' e, ‖A 0 e‖ₑ) ≤ ENNReal.ofReal (B * K))
    (U : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot 0),
      (U (r.atAnchor 0)).Ix ≃ (U (r.atAnchor u)).Ix)
    (c : ENNReal)
    (hEnv : Env (item5RelativeOccurrenceRow U pull F
      (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)) κ b s s) c) :
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) U)
      A κ b s ≤ ENNReal.ofReal (B * (K * s)) * c := by
  let V := packet9RemainderCutoffKernel G F τ (fun _ => True) U
  have hpin (u : Pt) : item5SourceAddressMassAtPin
      (fun v => ‖V v.word v.degree v.legs v.positions‖ₑ) κ b s s 0 u ≤ c := by
    simp only [V, packet9RemainderCutoffKernel_enorm]
    exact item5SourceAddressMassAtPin_le_of_occurrenceEnvelope U pull F _ κ b s s u hEnv
  have h := packet9_testedCoverMass_le_of_pinMass V A hs hb 1 c
    (fun i => Fin.elim0 i) hpin
  norm_num at h
  refine h.trans ?_
  rw [← mul_assoc B K s, ENNReal.ofReal_mul (mul_nonneg hB hK)]
  exact mul_le_mul_left (mul_le_mul_left hMass _) _

private theorem singletonSide_le_of_commonPredecessors
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Y : Item5PrescribedExpansion G) (n : ℕ) (F : Item5Cutoff)
    {δ Q B K : ℝ} {gain : ℕ → ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 n)
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 n)
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q gain n)
    (A : Fin 1 → CoefficientRgEdge → ℂ) (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hMass : (∑' e, ‖A 0 e‖ₑ) ≤ ENNReal.ofReal (B * K)) (p : ℕ) :
    packet9RouteBTailIncomingMass Y P A F κ b τ n (some p) ≤
      ENNReal.ofReal (B * S * (K * infraredScale G.shell n)) := by
  let s := infraredScale G.shell n
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have noTags (U : Item5PrescribedExpansion G) :
      U.OrdinaryEndpointBudget κWide (2 * b) n ∅ 1 := by
    simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
  have hside (birth : Option ℕ) (hj : birth.getD 0 ≤ n) (Z : Item5PrimitivePrefix G)
      (hZ : Z = birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Y.toPrimitive) ∨
        Z = P.toPrimitive.replaceBefore Y.toPrimitive (birth.elim 0 Nat.succ)) :
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (Z.addressRemainder n)) A κ b s ≤ ENNReal.ofReal (B * S * (K * s)) := by
    have hEnv := ((hCommon P Y n F ∅ hδ hδε zero_le_one le_rfl hP hY hD
      (noTags P) (noTags Y) birth n hj le_rfl false).2.2.1 Z hZ).2
    have hEnv' : Env (item5RelativeOccurrenceRow (Z.addressRemainder n)
        (G.item5PositiveAddressTransport.remainder Z n 0) F
        (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)) κ b s s)
        (ENNReal.ofReal S) := by
      simpa only [Bool.false_eq_true, false_implies, ite_false, zero_mul,
        Real.rpow_zero, one_pow, mul_one, one_mul] using hEnv
    refine (testedSingleton_le_of_occurrenceEnvelope A F hs hb hB hK hMass _ _ _ hEnv').trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  cases p with
  | zero => exact hside none (Nat.zero_le _) P.toPrimitive (Or.inl rfl)
  | succ p =>
    cases ht : min p n with
    | zero =>
      simpa only [packet9RouteBTailIncomingMass, ht] using
        hside none (Nat.zero_le _) (P.toPrimitive.replaceBefore Y.toPrimitive 0) (Or.inr rfl)
    | succ t =>
      have hj : t ≤ n := by have := min_le_right p n; omega
      simpa only [packet9RouteBTailIncomingMass, ht] using
        hside (some t) hj (P.toPrimitive.replaceBefore Y.toPrimitive (t + 1)) (Or.inr rfl)

/-- A singleton can fill either old channel directly. One summed
source test leaves a full factor of the outgoing scale. The marked
channel also keeps the geometric gain from the common predecessors. -/
theorem packet9RouteB_singleton_le_twoCapFee
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Y : Item5PrescribedExpansion G) (J l : ℕ) (F : Item5Cutoff)
    {δ Q B K θ α side cap : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hQ : 0 ≤ Q)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J + l + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J + l + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q
      (fun t => Q * decay (1 / 32) ^ t) (J + l + 1))
    (A : Fin 1 → CoefficientRgEdge → ℂ) (hb : 0 ≤ b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hMass : (∑' e, ‖A 0 e‖ₑ) ≤ ENNReal.ofReal (B * K))
    (hObs : K * infraredScale G.shell J ≤ 2)
    (hSide : B * S ≤ (decay (1 / 4) - α) * side / 2)
    (hCap : B * E *
      (Q * (1 + (1 - decay (3 / 4) / decay (1 / 32))⁻¹) * 2 ^ (1 / 32 : ℝ)) ≤
        (decay (1 / 4) - α) * cap / 2) (t : Option ℕ) :
    packet9RouteBTailIncomingMass Y P A F κ b τ (J + (l + 1)) t ≤
      ENNReal.ofReal ((decay (1 / 4) - α) *
        (packet9RouteBSubwordWeight G.shell θ J 0 t * (if t.isNone then cap else side) *
          decay (1 / 4) ^ l) / 2) := by
  let d := decay (1 / 4)
  let j := J + l
  let s := infraredScale G.shell (j + 1)
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hScale : K * s ≤ d ^ l := by
    have h₁ : (2 : ℝ)⁻¹ ≤ d := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
        (by norm_num : (-1 : ℝ) ≤ -(1 / 4))
      simpa only [d, decay, Real.rpow_neg_one] using h
    have hEq : K * s = (K * infraredScale G.shell J / 2) * ((2 : ℝ)⁻¹) ^ l := by
      unfold s j
      rw [show J + l + 1 = J + (l + 1) by omega, infraredScale_add_eq, pow_succ, inv_pow]
      field_simp
    rw [hEq]
    exact (mul_le_mul_of_nonneg_right (by linarith : K * infraredScale G.shell J / 2 ≤ 1)
      (by positivity)).trans (by simpa only [one_mul] using pow_le_pow_left₀ (by positivity) h₁ l)
  have hJ : (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ)) ≤ (2 : ℝ) ^ (-(1 / 32 : ℝ) * J) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_add_right J (l + 1)) (by norm_num)
  rw [← Nat.add_assoc]
  cases t with
  | some p =>
    refine (singletonSide_le_of_commonPredecessors hCommon P Y (j + 1) F hδ hδε hP hY hD
      A hb hB hK hMass p).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [packet9RouteBSubwordWeight, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero,
      Option.isNone_some, Bool.false_eq_true, ite_false, one_mul]
    calc
      B * S * (K * s) ≤ ((d - α) * side / 2) * d ^ l :=
        mul_le_mul hSide hScale (by positivity) (le_trans (mul_nonneg hB hS) hSide)
      _ = _ := by ring
  | none =>
    refine (packet9RouteB_markedIncoming_le_of_commonPredecessors hCommon P Y j F
      hδ hδε hQ hP hY hD A hb hE (by positivity : 0 ≤ B * (K * s)) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · exact testedSingleton_le_of_occurrenceEnvelope A F hs hb hB hK hMass
    · let g := Q * (1 + (1 - decay (3 / 4) / decay (1 / 32))⁻¹) * 2 ^ (1 / 32 : ℝ)
      have hd : decay (3 / 4) < decay (1 / 32) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have hgap := sub_nonneg.mpr ((div_lt_one (decay_pos _)).mpr hd).le
      have hg : 0 ≤ g := by unfold g; positivity
      simp only [packet9RouteBSubwordWeight, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero,
        Option.isNone_none, ↓reduceIte, one_mul]
      calc
        _ = (B * E * g) * ((K * s) * (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ))) := by ring
        _ ≤ ((d - α) * cap / 2) * (d ^ l * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)) := by
          apply mul_le_mul hCap (mul_le_mul hScale hJ (by positivity) (pow_nonneg (decay_pos _).le _))
            (by positivity)
          exact le_trans (by positivity : 0 ≤ B * E * g) hCap
        _ = _ := by ring

end TiltedIsing.Impl.RG.Weak51
end
