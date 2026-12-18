-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Wick
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial

import Mathlib.Tactic

/-! # The signed finite difference at a complete sine label -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- For one complete label, keep the original Wick occurrences and
their signs, and insert the finite child, line and cofactor telescope.
The children are the fixed coefficients after selecting each signed
sine component and fixing its relative anchor. -/
noncomputable def item5SignedChannelChange {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ) : ℂ :=
  (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
    (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickDifference a h u C C' K K') *
    (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))

private theorem item5_signedChannelChange_eq
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ) :
    item5SignedChannelChange a h C C' K K' =
      (∏ i, K' i) * renormalizedVertexBBFChannel a C' h.1.val h.2.val -
      (∏ i, K i) * renormalizedVertexBBFChannel a C h.1.val h.2.val := by
  have he (B : Matrix (Fin q) (Fin q) ℂ) (L : Fin (r + 1) → ℂ) :
      decoratedChannel a h.1.val h.2.val (fun _ _ => B) (fun _ _ => L) .none =
        (∏ i, L i) * renormalizedVertexBBFChannel a B h.1.val h.2.val := by
    have hm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Matrix.of (fun i j => M i j) = M := rfl
    unfold decoratedChannel bbfProduct bbfSlots renormalizedVertexBBFChannel
    simp only [Sum.elim_inl, Sum.elim_inr, hm, ← jetKernelOneStep_history_covariance_prod,
      integral_const_mul]
    ac_rfl
  rw [← he C K, ← he C' K']
  exact (decoratedChannel_none_sub_eq_item5_wickDifference a h C C' K K').symm

/-- Take the signed displacement sum on both sides of the exact
finite Wick telescope at a complete label. The centered matrices
are formed before taking the modulus of the signed change. This
applies when the two marks lie in the same child as well as when the
allocated source is in a different child. -/
theorem item5_signedChannelChange_sum_displacements
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (axis axis' : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (K K' : Fin (r + 1) → ℂ) :
    let C (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (u v : Fin q → Bool) :
        Matrix (Fin q) (Fin q) ℂ := fun i j =>
      G ((x i).1, sineWickSite (axis i) (x i).2 (u i))
        ((y j).1, sineWickSite (axis' j) (y j).2 (v j))
    let E (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => sineWickCovariance G (axis i) (axis' j) (x i) (y j)
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      ((∏ i, (sineWickWeight (axis i) (u i) : ℂ)) *
        (∏ j, (sineWickWeight (axis' j) (v j) : ℂ))) *
        item5SignedChannelChange a h (C g u v) (C g' u v) K K') =
      item5SignedChannelChange a h (E g) (E g') K K' := by
  intro C E
  let W (u v : Fin q → Bool) :=
    (∏ i, (sineWickWeight (axis i) (u i) : ℂ)) *
      ∏ j, (sineWickWeight (axis' j) (v j) : ℂ)
  have hc (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
      (∑ u, ∑ v, W u v * renormalizedVertexBBFChannel a (C G u v) h.1.val h.2.val) =
        renormalizedVertexBBFChannel a (E G) h.1.val h.2.val :=
    wickHistory_sum_channel a h (fun i u => (sineWickWeight (axis i) u : ℂ))
      (fun j v => (sineWickWeight (axis' j) v : ℂ))
      (fun i j u v => G ((x i).1, sineWickSite (axis i) (x i).2 u)
        ((y j).1, sineWickSite (axis' j) (y j).2 v))
  have hd (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (L : Fin (r + 1) → ℂ) :
      (∑ u, ∑ v, W u v * ((∏ i, L i) *
        renormalizedVertexBBFChannel a (C G u v) h.1.val h.2.val)) =
      (∏ i, L i) * renormalizedVertexBBFChannel a (E G) h.1.val h.2.val := by
    rw [← hc G]
    simp only [Finset.mul_sum, mul_left_comm]
  change (∑ u, ∑ v, W u v * item5SignedChannelChange a h (C g u v) (C g' u v) K K') = _
  simp only [item5_signedChannelChange_eq, mul_sub, Finset.sum_sub_distrib, hd]

end TiltedIsing.Impl.RG.Packet3
