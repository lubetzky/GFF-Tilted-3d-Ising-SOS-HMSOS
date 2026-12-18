-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentSamples

import Mathlib.Tactic

/-! # Disjoint child-word masses for the complete sine labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

variable {r q n : ℕ}

/-- The full Wick word and the tuple of its child label words carry the
same labels. The inverse uses the original occurrence-slot equivalence. -/
@[expose] noncomputable def wickCompleteLabelsEquiv (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) :
    (Fin (q + q + n) → JetLeg) ≃ ((i : Fin (r + 1)) → Fin (d.words i).length → JetLeg) where
  toFun α i j := α (d.wordSlotsEquiv ⟨i, j⟩)
  invFun α j := α (d.wordSlotsEquiv.symm j).1 (d.wordSlotsEquiv.symm j).2
  left_inv α := funext fun j => congrArg α (d.wordSlotsEquiv.apply_symm_apply j)
  right_inv α := by
    funext i j
    change (fun z : (Σ i : Fin (r + 1), Fin (d.words i).length) => α z.1 z.2)
      (d.wordSlotsEquiv.symm (d.wordSlotsEquiv ⟨i, j⟩)) = α i j
    rw [Equiv.symm_apply_apply]

/-- In the complete label sum, charge one selected label slice of each
child's mass. This reindexing incurs no jet or color multiplicity. -/
theorem wickCompleteLabels_sum_product
    {M : Type*} [CommSemiring M]
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (A : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → M) :
    (∑ α : Fin (q + q + n) → JetLeg,
      ∏ i, A i (fun j => α ((d.words i).get j))) =
      ∏ i, ∑ a, A i a := by
  trans ∑ a : (i : Fin (r + 1)) → Fin (d.words i).length → JetLeg, ∏ i, A i (a i)
  · exact (wickCompleteLabelsEquiv d).sum_comp (fun a => ∏ i, A i (a i))
  · exact (Fintype.prod_sum A).symm

/-- The mask that charges only the current child slice of the complete
label word, in addition to the canonical color mask. -/
@[expose] def wickCompleteLabelMask
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (α : Fin (q + q + n) → JetLeg) (i : Fin (r + 1))
    (a : Fin (d.words i).length → JetLeg) : Prop :=
  mask i a ∧ a = wickCompleteLabelsEquiv d α i

/-- Adding the complete-label condition does not change a term on
that label fibre. This permits bounds by a single child label slice
instead of repeatedly charging the entire input mass. -/
theorem wickCompleteLabelMask_inputProduct_of_labels {p : Fin 2 → ℝ × ℝ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (α : Fin (q + q + n) → JetLeg) (K : Fin (r + 1) → JetKernel p)
    (z : Fin (q + q + n) → JetLeg × Pt) (hz : (fun j => (z j).1) = α) :
    jetKernelOneStepInputProduct d (jetKernelOneStepMaskedInput d (wickCompleteLabelMask d mask α) K) z =
      jetKernelOneStepInputProduct d (jetKernelOneStepMaskedInput d mask K) z := by
  rw [jetKernelOneStepInputProduct, jetKernelOneStepInputProduct]
  apply Finset.prod_congr rfl
  intro i _
  have hi : (fun j => (z ((d.words i).get j)).1) = wickCompleteLabelsEquiv d α i := by
    funext j
    exact congrFun hz ((d.words i).get j)
  simp only [jetKernelOneStepMaskedInput, wickCompleteLabelMask, hi, and_true]

/-- The positive sampled mass of a labelled fibre is unchanged by
charging only its permitted child label slices. This equality is
pointwise before summing positions or applying an occurrence count. -/
theorem wickSineLabelledSampleMass_eq_completeLabelMask [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (D : InfraredShellData) (k : ℕ) (κ s : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (q + q + (n + 1)) → JetLeg)
    (j : Fin (n + 1)) (β : JetMultiIndex) :
    wickSineLabelledSampleMass D k κ s d h g mask K L root pivot hpin α j β =
      wickSineLabelledSampleMass D k κ s d h g (wickCompleteLabelMask d mask α)
        K L root pivot hpin α j β := by
  unfold wickSineLabelledSampleMass
  apply tsum_congr
  intro u
  apply tsum_congr
  intro y
  dsimp only
  congr 3
  apply Finset.sum_congr rfl
  intro b _
  let z := ((wickSineSpatialSupportEquiv L root pivot).symm (u.val.1, b, u.val.2)).val.val
  have hz : (fun i => (z i).1) = α := by
    funext i
    dsimp only [z]
    rw [wickSineSpatialSupportEquiv_symm_sites L root pivot u.val.1 b u.val.2]
    exact congrFun u.property i
  rw [wickCompleteLabelMask_inputProduct_of_labels d mask α (fun i => (K i).rescaleJets s) z hz]

end TiltedIsing.Impl.RG.Packet3
