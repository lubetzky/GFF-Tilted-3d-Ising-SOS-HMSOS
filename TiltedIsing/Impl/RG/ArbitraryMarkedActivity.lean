-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ArbitraryMarkedCollections

/-! # Arbitrary-envelope rooted activity estimates

The size summation in the proof of Lemma 4.12 [`lem:marked-union-envelopes`] depends only on the stated
coefficient bounds and rooted counts, retaining the physical tile carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance arbitraryMarkedActivityTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance arbitraryMarkedActivityVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

theorem arbitraryMarkedRootActivity_le_of_coefficientBounds {n Θ₁ Θ₂ : ℕ+}
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (ct cf : Finset (PeriodicTile n Θ₁ Θ₂) → NNReal)
    (A B C₀ ε ζ : ℝ) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hεζ : 4 * ε ≤ ζ)
    (hthinHalf : C₀ * Real.exp (-A / 2) ≤ 1 / 2)
    (hthinA : C₀ * Real.exp (-A / 2) ≤ Real.exp (-A / 3))
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hct : ∀ P ∈ periodicMarkedPatterns ρ,
      (ct P : ℝ) ≤ Real.exp (-A * P.card))
    (hcf : ∀ P ∈ periodicMarkedPatterns ρ,
      (cf P : ℝ) ≤ Real.exp (ε * P.card))
    (hfatSize : ∀ P ∈ periodicMarkedPatterns ρ, cf P ≠ 0 → B ≤ P.card)
    (htcount : ∀ s : ℕ,
      (((periodicMarkedPatterns ρ).filter (fun P =>
        v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ ct P ≠ 0 ∧ P.card = s)).card : ℝ) ≤ C₀ ^ s)
    (hfcount : ∀ s : ℕ,
      (((periodicMarkedPatterns ρ).filter (fun P =>
        v ∈ periodicPatternSupport n Θ₁ Θ₂ P ∧ cf P ≠ 0 ∧ P.card = s)).card : ℝ) ≤
          Real.exp (ε * s)) :
    (∑ P ∈ (periodicMarkedPatterns ρ).filter
      (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P),
      ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ)) * Real.exp (-ζ * P.card)) ≤
      2 * Real.exp (-A / 3) + 4 * ζ⁻¹ * Real.exp (-ζ * B / 2) := by
  let S := (periodicMarkedPatterns ρ).filter
    (fun P => v ∈ periodicPatternSupport n Θ₁ Θ₂ P)
  let wt := fun P => (ct P : ℝ) * Real.exp (A * P.card / 2) * Real.exp (-ζ * P.card)
  let wf := fun P => (cf P : ℝ) * Real.exp (-ζ * P.card)
  have hwt (P) : wt P ≠ 0 ↔ ct P ≠ 0 := by
    simp [wt, mul_ne_zero_iff, Real.exp_ne_zero]
  have hwf (P) : wf P ≠ 0 ↔ cf P ≠ 0 := by
    simp [wf, mul_ne_zero_iff, Real.exp_ne_zero]
  have htsize (P) (hP : P ∈ S) (_ : wt P ≠ 0) : 1 ≤ P.card := by
    have hne := periodicMarkedPatterns_nonempty ρ (Finset.mem_filter.mp hP).1
    exact Finset.card_pos.mpr hne
  have hfsize (P) (hP : P ∈ S) (hn : wf P ≠ 0) : B ≤ P.card :=
    hfatSize P (Finset.mem_filter.mp hP).1 ((hwf P).mp hn)
  have htweight (P) (hP : P ∈ S) : wt P ≤ Real.exp (-A / 2) ^ P.card := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hct P (Finset.mem_filter.mp hP).1)
        (Real.exp_nonneg (A * P.card / 2))) (Real.exp_nonneg (-ζ * P.card))
    have hdamp : -ζ * (P.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hζ.le) (Nat.cast_nonneg _)
    apply hh.trans
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith
  have hfweight (P) (hP : P ∈ S) : wf P ≤ Real.exp (ε - ζ) ^ P.card := by
    have hh := mul_le_mul_of_nonneg_right (hcf P (Finset.mem_filter.mp hP).1)
      (Real.exp_nonneg (-ζ * P.card))
    apply hh.trans_eq
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have htcard (s : ℕ) :
      (((S.filter (fun P => wt P ≠ 0)).filter (fun P => P.card = s)).card : ℝ) ≤ C₀ ^ s := by
    convert htcount s using 1
    congr 2
    ext P
    simp only [S, Finset.mem_filter, hwt]
    tauto
  have hfcard (s : ℕ) :
      (((S.filter (fun P => wf P ≠ 0)).filter (fun P => P.card = s)).card : ℝ) ≤ Real.exp ε ^ s := by
    rw [← Real.exp_nat_mul]
    convert hfcount s using 1
    · congr 2
      ext P
      simp only [S, Finset.mem_filter, hwf]
      tauto
    · rw [mul_comm]
  have hb := markedSize_activitySum_le_of_bounds S Finset.card wt wf A B C₀ ε ζ
    hC₀ hB hε hζ hζ1 hεζ hthinHalf hthinA htsize hfsize htweight hfweight htcard hfcard
  convert hb using 1
  apply Finset.sum_congr rfl
  intro P _
  dsimp [wt,wf]
  ring

end
end TiltedIsing.Impl.RG
end
