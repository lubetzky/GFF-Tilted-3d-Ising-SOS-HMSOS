-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesWindowSeries
public import TiltedIsing.Impl.RG.FirstTreesPatchCumulant
import Mathlib.Tactic

/-! # Actual all-order transformed-input cumulants in a finite window

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The series below consists of the actual complex
Gaussian Berezin cumulants of the complete transformed input vertices,
with their logarithmic factorials. Envelope estimates yield actual
absolute convergence and a single volume factor, including the constant
coefficient. These are helpers, not the final source-node declaration.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge

/-- All orders and all tuples of original inputs. Input tuples are
ordered; their multiplicities are paid by the logarithmic factorial. -/
abbrev FirstTreeInputTupleIndex (P : Type*) := Σ r : ℕ, Fin (r+1) → P

/-- Connected coefficient at one actual input tuple. The selected
matrix, coefficient and external vectors are those of each input. -/
noncomputable def firstTreeWindowCumulant {P : Type*} {d : ℕ}
    (D : FirstIntegrationCutoff) (n t : P → ℕ)
    (S : ∀ p, SelectedPatchSupport (n p) (t p)) (coefficient : P → ℂ)
    (external : ∀ p, Fin (n p) × Bool → GeneratorSpace d)
    (i : FirstTreeInputTupleIndex P) : Algebra d :=
  firstTreePatchCumulant (fun v => S (i.2 v)) D (coefficient ∘ i.2)
    (fun x => external (i.2 x.1.1) (x.1.2,x.2))

/-- The true logarithmic summand, with 1/(r+1)!, at a prescribed
external monomial. -/
noncomputable def firstTreeWindowCumulantSummand {P : Type*} {d : ℕ}
    (D : FirstIntegrationCutoff) (n t : P → ℕ)
    (S : ∀ p, SelectedPatchSupport (n p) (t p)) (coefficient : P → ℂ)
    (external : ∀ p, Fin (n p) × Bool → GeneratorSpace d)
    (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) : ℂ :=
  (monomialBasis d).coord U (firstTreeWindowCumulant D n t S coefficient external i) /
    ((i.1+1).factorial : ℂ)

/-- The all-order complex effective coefficient is the actual cumulant
series, rather than a positive tree majorant. -/
noncomputable def firstTreeWindowEffectiveCoefficient {P : Type*} {d : ℕ}
    (D : FirstIntegrationCutoff) (n t : P → ℕ)
    (S : ∀ p, SelectedPatchSupport (n p) (t p)) (coefficient : P → ℂ)
    (external : ∀ p, Fin (n p) × Bool → GeneratorSpace d)
    (U : Finset (Fin (2*d))) : ℂ :=
  ∑' i, firstTreeWindowCumulantSummand D n t S coefficient external i U

/-- The exact factorial cannot lose an extra input-rooting factor. -/
theorem firstTreeCumulant_factorial_bound {d : ℕ} (X : Algebra d) (r : ℕ) :
    (∑ U : Finset (Fin (2*d)),
      ENNReal.ofReal ‖(monomialBasis d).coord U X / ((r+1).factorial : ℂ)‖) ≤
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U X‖) /
      (r.factorial : ℝ≥0∞) := by
  simp only [norm_div,Complex.norm_natCast,ENNReal.ofReal_div_of_pos
    (show (0:ℝ) < (r+1).factorial by positivity),ENNReal.ofReal_natCast]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast Nat.factorial_le (Nat.le_succ r)

/-- A finite estimate on the actual connected cumulants gives the full
absolute cumulant series, retaining all external coefficients and the
exact logarithmic factorial. This comparison has no summability premise. -/
theorem firstTreeWindowCumulant_absolute_le_of_envelopes {P : Type*} {d : ℕ}
    (D : FirstIntegrationCutoff) (n t : P → ℕ)
    (S : ∀ p, SelectedPatchSupport (n p) (t p)) (coefficient : P → ℂ)
    (external : ∀ p, Fin (n p) × Bool → GeneratorSpace d)
    (activity : P → ℝ≥0∞) (k : HexVertex → HexVertex → ℝ≥0∞)
    (hfinite : ∀ i : FirstTreeInputTupleIndex P,
      (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U (firstTreeWindowCumulant D n t S coefficient external i)‖) ≤
      (∏ v, activity (i.2 v)) *
        ∑ T : {T : Finset (ForestPair (Fin (i.1+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin i.1, firstTreeSupportEdge k
            (firstTreePatchSupport (S (i.2 (firstTreeLabelledParent T j))))
            (firstTreePatchSupport (S (i.2 j.succ)))) :
    (∑' i : FirstTreeInputTupleIndex P, ∑ U : Finset (Fin (2*d)),
      ENNReal.ofReal ‖firstTreeWindowCumulantSummand D n t S coefficient external i U‖) ≤
      firstTreeWindowPatternSeries (fun p => firstTreePatchSupport (S p)) activity k := by
  unfold firstTreeWindowPatternSeries
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro r
  change (∑' p : Fin (r+1) → P, _) ≤ _
  calc
    _ ≤ ∑' p : Fin (r+1) → P,
        ((∏ v, activity (p v)) *
          ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge k
              (firstTreePatchSupport (S (p (firstTreeLabelledParent T j))))
              (firstTreePatchSupport (S (p j.succ)))) / (r.factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro p
      exact (firstTreeCumulant_factorial_bound
        (firstTreeWindowCumulant D n t S coefficient external ⟨r,p⟩) r).trans
          (ENNReal.div_le_div_right (hfinite ⟨r,p⟩) _)
    _ = _ := by
      simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,Finset.mul_sum]
      rw [ENNReal.tsum_comm]
      simp only [tsum_fintype,firstTreePatternUnrootedTerm]

end TiltedIsing.Impl.RG
