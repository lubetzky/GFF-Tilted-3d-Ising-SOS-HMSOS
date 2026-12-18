-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTaylor
import Mathlib.Tactic

/-! # Sum the first-change terms on a common disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- Each ordered series has its own planar comparison. The assembled
physical source derivative averages the comparisons over the original
label permutations, including repetitions. -/
theorem physicalAllWordSplit_hasSum_of_ordered_defect_sums
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m+1) → E) → Type}
    (c : (m : ℕ) → (w : Fin (m+1) → E) → I m w → ℂ)
    {B L R : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 < R)
    (hPacking : (L * E.card) * E.card * R ≤ 1/2)
    (hMass : ∀ m w, Summable (fun i => ‖c m w i‖) ∧ (∑' i, ‖c m w i‖) ≤ B*L^(m+1))
    (m : ℕ) (w : Fin (m+1) → E)
    (torus plane : (Fin (m+1) → E) → ℂ)
    (hSym : ∀ π : Equiv.Perm (Fin (m+1)), torus (w ∘ π) = torus w)
    (hs : ∀ e, HasSum (c m e) (torus e - plane e)) :
    let row (i : Σ n, Σ v, I n v) (X : CoefficientRgFiniteSource E) :=
      c i.1 i.2.1 i.2.2 * ∏ j, X (i.2.1 j)
    let read (i : Σ n, Σ v, I n v) := coefficientRgSourceTaylorReadout (row i) w
    let P := (((m+1).factorial : ℂ)⁻¹) * ∑ π : Equiv.Perm (Fin (m+1)), plane (w ∘ π)
    (∀ X ∈ Metric.ball 0 R, Summable (fun i => ‖row i X‖) ∧ (∑' i, ‖row i X‖) ≤ 2*B) ∧
    Summable (fun i => ‖read i‖) ∧ (∑' i, ‖read i‖) ≤ B*(L*E.card)^(m+1) ∧
    HasSum read (torus w-P) ∧
    coefficientRgSourceTaylorReadout (fun X => ∑' i, row i X) w = torus w-P := by
  classical
  intro row read P
  have h := sourceMonomialSeries_wordTaylor_of_jointMajorant c hB hL hR hPacking hMass
    m w (fun u => torus u-plane u) hs
  have he : (((m+1).factorial : ℂ)⁻¹) * ∑ π : Equiv.Perm (Fin (m+1)), (torus (w ∘ π)-plane (w ∘ π)) =
      torus w-P := by
    have hn : ((m+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [P, hSym, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  simpa only [he] using h

end TiltedIsing.Impl.RG.Packet3

