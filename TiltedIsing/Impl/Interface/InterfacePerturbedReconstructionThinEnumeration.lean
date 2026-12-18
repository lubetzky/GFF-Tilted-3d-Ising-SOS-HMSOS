-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusPatternCount
import TiltedIsing.Impl.RG.MarkedActivitySize
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Rooted enumeration for thin perturbed-interface groups -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped ENNReal

/-- The enumeration, once the sum over groups with each pattern has
been bounded. The rooted pattern count applies directly on the quotient, including
noncontractible patterns. The pattern mass may already include a sum over histories. -/
theorem interfacePerturbedThinEnumeration_le_of_patternMass {L : AddSubgroup HexCoord}
    [Finite (QuotientHexVertex L)] (x : QuotientHexVertex L) (s : ℕ) (A : ℝ)
    (hA : 2 * max (Real.log 729) (Real.log 2) ≤ A)
    (P : Finset (Finset (Sym2 (QuotientHexVertex L)))) (mass : _ → ℝ)
    (hroot : ∀ p ∈ P, p ∈ TorusPatterns.rootedLozengePatterns x p.card)
    (hsize : ∀ p ∈ P, s ≤ p.card)
    (hmass : ∀ p ∈ P, mass p ≤ Real.exp (-A * p.card)) :
    ∑ p ∈ P, mass p ≤ 2 * Real.exp (-(A / 2) * s) := by
  classical
  let q := Real.exp (-A)
  let r := (729 : ℝ) * q
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hr : 0 ≤ r := by positivity
  have hlog : Real.log 729 ≤ A / 2 := by
    linarith [(le_max_left (Real.log 729) (Real.log 2))]
  have hlog₂ : Real.log 2 ≤ A / 2 := by
    linarith [(le_max_right (Real.log 729) (Real.log 2))]
  have hre : r ≤ Real.exp (-(A / 2)) := by
    dsimp [r, q]
    conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 729)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhalf : r ≤ 1 / 2 := by
    refine hre.trans ?_
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hcount (m : ℕ) :
      ((((P.filter (fun p => mass p ≠ 0)).filter (fun p => p.card = m)).card : ℕ) : ℝ)
        ≤ (729 : ℝ) ^ m := by
    let Q := (P.filter (fun p => mass p ≠ 0)).filter (fun p => p.card = m)
    have hsubset : (Q : Set _) ⊆ TorusPatterns.rootedLozengePatterns x m := by
      intro p hp
      have hp' : p ∈ Q := hp
      obtain ⟨hpP, hpm⟩ := Finset.mem_filter.mp hp'
      rw [← hpm]
      exact hroot p (Finset.mem_filter.mp hpP).1
    have hfin : (TorusPatterns.rootedLozengePatterns x m).Finite := Set.toFinite _
    have hcard := (Set.ncard_le_ncard hsubset hfin).trans
      (TorusPatterns.rootedPatternCount_bound m x)
    exact_mod_cast (show Q.card ≤ 729 ^ m by simpa using hcard)
  have hbound : ∑ p ∈ P, mass p ≤ r ^ s / (1 - r) :=
    TiltedIsing.Impl.RG.markedSize_sum_le_of_fiberBounds P Finset.card mass s 729 q
      (by norm_num) hq (show r < 1 by linarith)
      (fun p hp _ => hsize p hp)
      (fun p hp => (hmass p hp).trans_eq (by dsimp [q]; rw [← Real.exp_nat_mul]; ring_nf))
      hcount
  have hden : 0 < 1 - r := by linarith
  refine hbound.trans ((div_le_iff₀ hden).mpr ?_)
  have hpow : r ^ s ≤ Real.exp (-(A / 2) * s) := by
    calc
      _ ≤ Real.exp (-(A / 2)) ^ s := pow_le_pow_left₀ hr hre _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  refine hpow.trans ?_
  calc
    _ = Real.exp (-(A / 2) * s) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(A / 2) * s) * (2 * (1 - r)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    _ = _ := by ring

/-- Reserve half of the shifted inverse temperature to pay the thin-group energy
floor. The remaining sum is over the same states at half temperature,
so the geometric classification stays fixed. -/
theorem interfacePerturbedThinEnergySplit_of_energyFloor {Group : Type*}
    (E : Group → ℝ) (m : ℕ) (β ε d B : ℝ) (ht : ε ≤ β)
    (hE : ∀ G, d * m / B ≤ E G) :
    (∑' G, ENNReal.ofReal (Real.exp (2 * ε * m - (β - ε) * E G))) ≤
      ENNReal.ofReal (Real.exp (2 * ε * m - (β - ε) / 2 * (d * m / B))) *
        ∑' G, ENNReal.ofReal (Real.exp (-((β - ε) / 2) * E G)) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun G => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hE G) (show 0 ≤ (β - ε) / 2 by linarith)
  linarith only [h]

end TiltedIsing.Impl.Interface
