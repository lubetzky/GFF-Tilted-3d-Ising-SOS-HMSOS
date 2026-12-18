-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.Impl.RG.MarkedActivitySize

/-! # Rooted activity bounds on the unrestricted RG torus carrier

The summation carrier here is the whole type `RGTorusPattern T`: every
nonempty connected partial matching is included, with no reference-tiling
filter. This is the unrestricted activity estimate needed before the
marked-union decomposition and six-class geometry are applied.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

local instance unrestrictedTorusPatternEq (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _

/-- The damped, thin-enhanced activity sum at a root over every connected
partial matching of the quotient honeycomb. -/
noncomputable def unrestrictedTorusRootActivity {T : RGTorusShape}
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (ct cf : RGTorusPattern T → ℝ) (A ζ : ℝ) : ℝ :=
  ∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
    (fun P => root ∈ rgTorusPatternSupport P),
      (ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P) *
        Real.exp (-ζ * (rgTorusPatternSize P : ℝ))

/-- Rooted size summation for arbitrary nonnegative envelopes on the full
connected partial-matching carrier. The hypotheses give their coefficient
bounds, fat minimum size and rooted counts; none restricts a pattern to a
reference tiling. -/
theorem unrestrictedTorusRootActivity_le_of_envelopeBounds
    {T : RGTorusShape}
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (ct cf : RGTorusPattern T → ℝ)
    (A B C₀ ε ζ : ℝ)
    (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hεζ : 4 * ε ≤ ζ)
    (hthinHalf : C₀ * Real.exp (-A / 2) ≤ 1 / 2)
    (hthinA : C₀ * Real.exp (-A / 2) ≤ Real.exp (-A / 3))
    (hct : ∀ P, ct P ≤ Real.exp (-A * (rgTorusPatternSize P : ℝ)))
    (hcf : ∀ P, cf P ≤ Real.exp (ε * (rgTorusPatternSize P : ℝ)))
    (hfatSize : ∀ P, cf P ≠ 0 → B ≤ (rgTorusPatternSize P : ℝ))
    (htcount : ∀ m : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
        root ∈ rgTorusPatternSupport P ∧ ct P ≠ 0 ∧ rgTorusPatternSize P = m)).card : ℝ)
        ≤ C₀ ^ m)
    (hfcount : ∀ m : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
        root ∈ rgTorusPatternSupport P ∧ cf P ≠ 0 ∧ rgTorusPatternSize P = m)).card : ℝ)
        ≤ Real.exp (ε * m)) :
    unrestrictedTorusRootActivity root ct cf A ζ ≤
      2 * Real.exp (-A / 3) + 4 * ζ⁻¹ * Real.exp (-ζ * B / 2) := by
  classical
  let S := (Finset.univ : Finset (RGTorusPattern T)).filter
    (fun P => root ∈ rgTorusPatternSupport P)
  let wt := fun P => ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) *
    Real.exp (-ζ * (rgTorusPatternSize P : ℝ))
  let wf := fun P => cf P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))
  have hwt (P) : wt P ≠ 0 ↔ ct P ≠ 0 := by
    simp [wt, mul_ne_zero_iff, Real.exp_ne_zero]
  have hwf (P) : wf P ≠ 0 ↔ cf P ≠ 0 := by
    simp [wf, mul_ne_zero_iff, Real.exp_ne_zero]
  have htsize (P) (hP : P ∈ S) (_ : wt P ≠ 0) :
      1 ≤ rgTorusPatternSize P := by
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (Finset.card_pos.mpr P.2.1))
  have hfsize (P) (_hP : P ∈ S) (hn : wf P ≠ 0) :
      B ≤ (rgTorusPatternSize P : ℝ) := hfatSize P ((hwf P).mp hn)
  have htweight (P) (_hP : P ∈ S) : wt P ≤
      Real.exp (-A / 2) ^ rgTorusPatternSize P := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hct P)
        (Real.exp_nonneg (A * (rgTorusPatternSize P : ℝ) / 2)))
      (Real.exp_nonneg (-ζ * (rgTorusPatternSize P : ℝ)))
    have hdamp : -ζ * (rgTorusPatternSize P : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hζ.le) (Nat.cast_nonneg _)
    apply hh.trans
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hfweight (P) (_hP : P ∈ S) : wf P ≤
      Real.exp (ε - ζ) ^ rgTorusPatternSize P := by
    have hh := mul_le_mul_of_nonneg_right (hcf P)
      (Real.exp_nonneg (-ζ * (rgTorusPatternSize P : ℝ)))
    apply hh.trans_eq
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have htcard (m : ℕ) :
      (((S.filter (fun P => wt P ≠ 0)).filter
        (fun P => rgTorusPatternSize P = m)).card : ℝ) ≤ C₀ ^ m := by
    convert htcount m using 1
    congr 2
    ext P
    simp only [S, Finset.mem_filter, hwt]
    tauto
  have hfcard (m : ℕ) :
      (((S.filter (fun P => wf P ≠ 0)).filter
        (fun P => rgTorusPatternSize P = m)).card : ℝ) ≤ Real.exp ε ^ m := by
    rw [← Real.exp_nat_mul]
    convert hfcount m using 1
    · congr 2
      ext P
      simp only [S, Finset.mem_filter, hwf]
      tauto
    · rw [mul_comm]
  have hb := markedSize_activitySum_le_of_bounds S rgTorusPatternSize wt wf
    A B C₀ ε ζ hC₀ hB hε hζ hζ1 hεζ hthinHalf hthinA htsize hfsize
    htweight hfweight htcard hfcard
  unfold unrestrictedTorusRootActivity
  convert hb using 1
  apply Finset.sum_congr rfl
  intro P _
  dsimp [wt, wf]
  ring

end
end TiltedIsing.Impl.RG
end

/-!
## Unrestricted rooted activity

`unrestrictedTorusRootActivity_le_of_envelopeBounds` is the Lean statement
above. Its carrier is `RGTorusPattern T`, whose elements are, by definition,
nonempty connected partial matchings. The coefficient bounds, fat size
condition, and rooted counts quantify over every `P : RGTorusPattern T`;
there is no reference tiling or `periodicMarkedPatterns` premise. The
conclusion is the two geometric-series tails from the thin and fat
rooted-count estimates.
-/
