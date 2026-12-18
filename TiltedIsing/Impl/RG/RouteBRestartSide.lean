-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTestedPredecessor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors

import TiltedIsing.Impl.RG.SampledSourceMass
import TiltedIsing.Impl.RG.EdgeProfileRepresentation
import Mathlib.Tactic

/-! # The unmarked tested predecessor at an observation restart -/

public section

open Classical TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The absolute occurrence envelope of either cursor's incoming
remainder gives a tested restart mass. The estimate uses the
predecessor's spatial cover directly and preserves its segment charge. -/
theorem packet9_testedRestartSide_le_of_occurrenceEnvelope
    {D : KernelChart} {m : ℕ} (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    (F : Item5Cutoff) (C : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m), (C (r.atAnchor 0)).Ix ≃ (C (r.atAnchor u)).Ix)
    {κ τ b s B : ℝ} (keep : List (Option ℕ) → Prop)
    (hs : 0 < s) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hObs : 1 ≤ ((k : ℕ) : ℝ) * s) (hObs' : ((k : ℕ) : ℝ) * s < 2)
    (hMass : (∑' e, ‖packet9LatticeProfiles a k 0 e‖) ≤ B * ((k : ℕ) : ℝ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / ((k : ℕ) : ℝ))
    {cap : ENNReal}
    (hEnv : Env (item5RelativeOccurrenceRow C pull F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap) :
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ keep C)
      (packet9LatticeProfiles a k) κ b s ≤ ENNReal.ofReal (2 * B ^ (m + 1)) * cap := by
  let A := packet9LatticeProfiles a k
  let K := ((k : ℕ) : ℝ)
  let d := 2 - ((m + 1 : ℕ) : ℝ)
  let U := packet9RemainderCutoffKernel D F τ keep C
  have hK : 0 < K := by dsimp [K]; exact_mod_cast k.pos
  have hP (i : Fin m) (e : CoefficientRgEdge) : ‖A i.succ e‖ₑ ≤ ENNReal.ofReal (B * s) := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine (hPoint i.succ e).trans ((div_le_iff₀ hK).mpr ?_)
    calc
      B = B * 1 := (mul_one B).symm
      _ ≤ B * (K * s) := mul_le_mul_of_nonneg_left hObs hB
      _ = B * s * K := by ring
  have hpin : ∀ y, item5SourceAddressMassAtPin
      (fun v => ‖U v.word v.degree v.legs v.positions‖ₑ) κ b s s m y ≤ cap := by
    intro y
    simp only [U, packet9RemainderCutoffKernel_enorm]
    exact item5SourceAddressMassAtPin_le_of_occurrenceEnvelope C pull F _ κ b s s y hEnv
  have hL1 : (∑' e, ‖A 0 e‖ₑ) ≤ ENNReal.ofReal (2 * B / s) := by
    simp only [← ofReal_norm]
    have hsum : Summable (fun e => ‖A 0 e‖) := packet9_latticeProfile_summable (a 0) k
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
    apply ENNReal.ofReal_le_ofReal
    refine hMass.trans ((le_div_iff₀ hs).mpr ?_)
    calc
      B * K * s = B * (K * s) := mul_assoc _ _ _
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left hObs'.le hB
      _ = 2 * B := mul_comm _ _
  have hpow : s ^ m * s ^ d = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    have hd : (m : ℝ) + d = 1 := by unfold d; push_cast; ring
    rw [hd, Real.rpow_one]
  have hcost : (2 * B / s) * (B * s) ^ m * s ^ d = 2 * B ^ (m + 1) := by
    rw [mul_pow, pow_succ]
    calc
      _ = (2 * B * B ^ m) * ((s ^ m * s ^ d) / s) := by ring
      _ = _ := by rw [hpow, div_self hs.ne', mul_one]; ring
  refine (packet9_testedCoverMass_le_of_pinMass U A hs hb _ cap hP hpin).trans ?_
  apply mul_le_mul_left
  refine (mul_le_mul_left (mul_le_mul_left hL1 _) _).trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_nonneg hB hs.le), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hcost]

/-- At the common observation restart, either incoming cursor has a
uniform tested cutoff remainder on the same allocated source subword.
The reserve is the one of Item 5's common marked and unmarked
predecessors. The chronological switch is retained in the cursor. -/
theorem packet9_restartSide_of_commonPredecessors
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    {m q : ℕ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q E ET S ST)
    (P Y : Item5PrescribedExpansion G) (j : ℕ) (F : Item5Cutoff)
    {δ Q B : ℝ} {activity : ℕ → ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 j)
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 j)
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q activity j)
    (birth : Option ℕ) (hbirth : birth.getD 0 ≤ j)
    (a : Fin m → EdgeSourceProfiles) (slots : Fin (q + 1) ↪ Fin m) (k : ℕ+)
    (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hMass : (∑' e, ‖packet9LatticeProfiles a k (slots 0) e‖) ≤ B * ((k : ℕ) : ℝ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / ((k : ℕ) : ℝ)) :
    let s := infraredScale G.shell j
    let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Y.toPrimitive)
    let new := P.toPrimitive.replaceBefore Y.toPrimitive (birth.elim 0 Nat.succ)
    1 ≤ ((k : ℕ) : ℝ) * s → ((k : ℕ) : ℝ) * s < 2 →
    ∀ Z : Item5PrimitivePrefix G, Z = old ∨ Z = new →
      packet9TestedPositiveCoverMass
        (packet9RemainderCutoffKernel G F τ (fun _ => True) (Z.addressRemainder j))
        (packet9LatticeProfiles (a ∘ slots) k) κ b s ≤ ENNReal.ofReal (2 * B ^ (q + 1) * S) := by
  intro s old new hObs hObs' Z hZ
  have noTags (U : Item5PrescribedExpansion G) : U.OrdinaryEndpointBudget κWide (2 * b) j ∅ 1 := by
    simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
  have hEnvelope := ((hCommon P Y j F ∅ hδ hδε zero_le_one le_rfl hP hY hD
    (noTags P) (noTags Y) birth j hbirth le_rfl false).2.2.1 Z hZ).2
  have hEnv : Env (item5RelativeOccurrenceRow (Z.addressRemainder j)
      (G.item5PositiveAddressTransport.remainder Z j q) F
      (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)) κ b s s) (ENNReal.ofReal S) := by
    simpa only [Bool.false_eq_true, false_implies, ite_false, zero_mul, Real.rpow_zero, one_pow, mul_one,
      one_mul] using hEnvelope
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  refine (packet9_testedRestartSide_le_of_occurrenceEnvelope (a ∘ slots) k F (Z.addressRemainder j)
    (G.item5PositiveAddressTransport.remainder Z j q) (fun _ => True) hs hb hB hObs hObs'
    hMass (fun i => hPoint (slots i)) hEnv).trans_eq ?_
  exact (ENNReal.ofReal_mul (by positivity)).symm

end TiltedIsing.Impl.RG.Weak51
end
