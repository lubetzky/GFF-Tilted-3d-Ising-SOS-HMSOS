-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # Paying independent external-versus-integrated choices after overcount

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Once the endpoint choices have
been relaxed to the complete input supports, integrated occurrences
carry padded Gram norms. Summing their external-versus-integrated
choices has the same small ordinary loss and an exceptional constant
depending on the fixed cutoff parameters.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Padding only the integrated choice costs at most one exponential
external factor compared with padding the completed choice. -/
theorem firstTreePaddedChoice_le (e g : ℝ) (he : 0 ≤ e) :
    e + max 1 g ≤ Real.exp e * max 1 (e+g) := by
  let M := max 1 (e+g)
  have hM : 1 ≤ M := le_max_left _ _
  have hg : max 1 g ≤ M := max_le hM ((le_add_of_nonneg_left he).trans (le_max_right _ _))
  calc
    e+max 1 g ≤ e+M := by linarith
    _ ≤ (1+e)*M := by nlinarith
    _ ≤ Real.exp e*M := mul_le_mul_of_nonneg_right
      (by simpa only [add_comm] using Real.add_one_le_exp e) (by linarith)

/-- The complete finite choice sum after independently overcounting tree
endpoints. Every original occurrence still chooses one of its actual
external cost and its padded integrated Gram cost. -/
@[expose] noncomputable def firstTreePaddedChoiceEnvelope {n : ℕ}
    (we wg be bg : Fin n → ℝ) : ℝ :=
  firstNodeOccurrenceEnvelope we (fun i => max 1 (wg i)) be (fun i => max 1 (bg i))

/-- The padded choice sum differs from the node envelope by
an explicit exponential of the external costs. Thus ordinary legs
cost only `O(√d)` in the exponent; exceptional costs occur only at
the exceptional occurrences. -/
theorem firstTreePaddedChoiceEnvelope_le {n : ℕ}
    (we wg be bg : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ we i) (hb : ∀ i, 0 ≤ be i) :
    firstTreePaddedChoiceEnvelope we wg be bg ≤
      Real.exp ((∑ i, we i)+(∑ i, be i)) * firstNodeCompletedEnvelope we wg be bg := by
  unfold firstTreePaddedChoiceEnvelope
  rw [firstNodeOccurrenceEnvelope, firstNodeChoiceSum_eq, firstNodeChoiceSum_eq]
  have hwhite : (∏ i : Fin n, (we i+max 1 (wg i))) ≤
      (∏ i : Fin n, (Real.exp (we i)*max 1 (we i+wg i))) :=
    Finset.prod_le_prod₀ (fun i hi => add_nonneg (hw i) (by positivity))
      (fun i hi => firstTreePaddedChoice_le (we i) (wg i) (hw i))
  have hblack : (∏ i : Fin n, (be i+max 1 (bg i))) ≤
      (∏ i : Fin n, (Real.exp (be i)*max 1 (be i+bg i))) :=
    Finset.prod_le_prod₀ (fun i hi => add_nonneg (hb i) (by positivity))
      (fun i hi => firstTreePaddedChoice_le (be i) (bg i) (hb i))
  apply (mul_le_mul hwhite hblack
    (Finset.prod_nonneg (fun i hi => add_nonneg (hb i) (by positivity)))
    (Finset.prod_nonneg (fun i hi => mul_nonneg (Real.exp_pos _).le (by positivity)))).trans_eq
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Real.exp_sum, ← Real.exp_sum, Real.exp_add, firstNodeCompletedEnvelope]
  ring

end TiltedIsing.Impl.RG
