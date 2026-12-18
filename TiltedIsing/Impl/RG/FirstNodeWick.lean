-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeActual
public import TiltedIsing.Impl.RG.SingleNodeWick
import Mathlib.Tactic

/-! # Residual minors are actual Gaussian Berezin expectations

Step 3 of the proof of Proposition 5.12 [`st:first-node`]. The residual determinant convention of the node
estimate is the transpose of the paired-word Wick convention;
the determinant is unchanged by that transpose.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann Dimers

/-- The retained occurrence enumeration as an embedding in the
original occurrence slots. -/
noncomputable def firstNodeRetainedEmbedding {n : ℕ} (S : Finset (Fin n)) :
    Fin Sᶜ.card ↪ Fin n :=
  (firstNodeRetained S).toEmbedding.trans (Function.Embedding.subtype _)

/-- The balanced residual minor is the actual Gaussian expectation,
including the empty word. This is not a definition of expectation as a
determinant: `windowGaussianExpectation` is the Berezin integral. -/
theorem firstNodeCovarianceMinor_eq_gaussian {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X Y : Finset (Fin n))
    (h : Xᶜ.card = Yᶜ.card) :
    firstNodeCovarianceMinor C X Y = windowGaussianExpectation C
      (singleNodeIntegratedInsertion
        ((finCongr h).toEmbedding.trans (firstNodeRetainedEmbedding Y))
        (firstNodeRetainedEmbedding X)) := by
  unfold firstNodeCovarianceMinor
  rw [dif_pos h]
  rw [singleNodeIntegratedInsertion, windowGaussianExpectation_wick]
  rw [← Matrix.det_transpose (Matrix.of fun (i j : Fin Xᶜ.card) =>
    C (firstNodeRetained X i) (firstNodeRetained Y (Fin.cast h j)))]
  congr 1

end TiltedIsing.Impl.RG
