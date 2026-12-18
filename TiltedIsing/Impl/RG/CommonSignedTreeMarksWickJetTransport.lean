-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickOccurrence
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickJetTransport

import Mathlib.Tactic

/-! # Jet units at a distinguished covariance occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- A fixed row and column change of units factors out of each marked
channel. The differentiated entry carries the factors of its own slots. -/
theorem wickHistoryMarkedOccurrence_scale_slots {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (A B : Fin q → ℂ) (C dC : Matrix (Fin q) (Fin q) ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    wickHistoryMarkedOccurrence d h
        (fun i j => A i * B j * C i j) (fun i j => A i * B j * dC i j) o =
      ((∏ i, A i) * ∏ j, B j) * wickHistoryMarkedOccurrence d h C dC o := by
  let scale (M : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ := fun i j => A i * B j * M i j
  let mark (M : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
    fun i j => if (i, j) = wickMarkPair h.2.val o then M i j else 0
  have he (θ : ℝ) : scale C + (θ : ℂ) • mark (scale dC) = scale (C + (θ : ℂ) • mark dC) := by
    ext i j
    change A i * B j * C i j +
      (θ : ℂ) * (if (i, j) = wickMarkPair h.2.val o then A i * B j * dC i j else 0) =
      A i * B j * (C i j + (θ : ℂ) *
        (if (i, j) = wickMarkPair h.2.val o then dC i j else 0))
    split_ifs <;> ring
  have hscaled := wickHistory_hasDerivAt_markedOccurrence d h (scale C) (scale dC) o
  change HasDerivAt (fun θ : ℝ => renormalizedVertexBBFChannel d
    (scale C + (θ : ℂ) • mark (scale dC)) h.1.val h.2.val) _ 0 at hscaled
  simp_rw [he, show ∀ M, renormalizedVertexBBFChannel d (scale M) h.1.val h.2.val =
      ((∏ i, A i) * ∏ j, B j) * renormalizedVertexBBFChannel d M h.1.val h.2.val
    from wickHistory_channel_scale_slots d h A B] at hscaled
  exact hscaled.unique ((wickHistory_hasDerivAt_markedOccurrence d h C dC o).const_mul _)

/-- The contracted label normalization is the same on the marked and
ordinary entries, with one inverse jet factor per original slot. -/
theorem wickHistoryMarkedOccurrence_jetPairing_of_labels {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (s : ℝ)
    (x y : Fin q → JetLeg × Pt)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    let u := jetWordOrder (fun i => (x i).1) + jetWordOrder (fun j => (y j).1)
    wickHistoryMarkedOccurrence d h
      (fun i j => jetKernelOneStepJetPairing s g (x i) (y j))
      (fun i j => jetKernelOneStepJetPairing s dg (x i) (y j)) o =
      ((s : ℂ) ^ u)⁻¹ * wickHistoryMarkedOccurrence d h
        (fun i j => g (x i) (y j)) (fun i j => dg (x i) (y j)) o := by
  intro u
  let A (i : Fin q) := ((s : ℂ) ^ (x i).1.2.order)⁻¹
  let B (j : Fin q) := ((s : ℂ) ^ (y j).1.2.order)⁻¹
  change wickHistoryMarkedOccurrence d h (fun i j => A i * B j * g (x i) (y j))
    (fun i j => A i * B j * dg (x i) (y j)) o = _
  rw [wickHistoryMarkedOccurrence_scale_slots d h A B
    (fun i j => g (x i) (y j)) (fun i j => dg (x i) (y j)) o]
  dsimp only [A, B]
  simp only [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← mul_inv, ← pow_add, u, jetWordOrder]

end TiltedIsing.Impl.RG.Packet3
