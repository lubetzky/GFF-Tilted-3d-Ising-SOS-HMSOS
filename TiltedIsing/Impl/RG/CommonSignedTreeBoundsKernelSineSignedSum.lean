-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
public import TiltedIsing.Impl.RG.JetKernelTreeRootSeriesIdentities

import Mathlib.Tactic

/-! # Signed reassembly from absolute input and output summability -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

private theorem sine_normalize_one {p} (K : JetKernel p) : K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- Once the outgoing family is absolutely summable, multilinearity
at each datum identifies the sum with the literal integration of the
incoming sum. The size of the raw input norm can depend on the shell. -/
theorem KernelRoots.contract_tsum_of_finiteMass {p}
    (U : KernelRoots p) (g : JetKernelOneStepPairingData p)
    {κ b s t c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hb : 0 < b) (ht : 0 < t)
    (hU : (∑' i, (U.term i).normAt κ b s) < ⊤)
    (hO : (∑' i, ((U.contract g).term i).normAt κ b t) < ⊤) :
    JetKernel.tsum (U.contract g).term =
      (jetKernelCanonicalIntegration (fun _ => g)).integration 0 (JetKernel.tsum U.term) := by
  let O := U.contract g
  let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
  let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
  let V : A → JetKernel p := fun a => O.term (.inr (.inl a))
  let W : B → JetKernel p := fun a => O.term (.inr (.inr a))
  have hsum := jetKernelTree_coefficient_summable_all O.term κ b t hb ht hO
  have hCarry n a x : Summable (fun i => (U.term i).value n a x) :=
    (hsum n a x).comp_injective Sum.inl_injective
  have hSelf n a x : Summable (fun i => (V i).value n a x) :=
    (hsum n a x).comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  have hBranch n a x : Summable (fun i => (W i).value n a x) :=
    (hsum n a x).comp_injective (Sum.inr_injective.comp Sum.inr_injective)
  have hCon n a x : Summable (fun i : A ⊕ B => (Sum.elim V W i).value n a x) := by
    change Summable (fun i : A ⊕ B => (O.term (.inr i)).value n a x)
    exact (hsum n a x).comp_injective Sum.inr_injective
  have hV : JetKernel.tsum V =
      (jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 (JetKernel.tsum U.term) := by
    have h := jetKernelTree_selfPart_tsum_of_joint_summable (fun _ => g) 0 κ b s c₁ cΓ
      S hb U.term 1 hU (by
        simpa only [sine_normalize_one, V, O, KernelRoots.contract, Sum.elim_inr, Sum.elim_inl,
          JetKernel.oneStepCanonicalSelf] using hSelf)
    simpa only [sine_normalize_one, V, O, KernelRoots.contract, Sum.elim_inr, Sum.elim_inl,
      JetKernel.oneStepCanonicalSelf] using h
  have hW : JetKernel.tsum W =
      (jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 (JetKernel.tsum U.term) := by
    have he : W = jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration (fun _ => g)) 0 U.term 1 := by
      funext i
      exact (sine_normalize_one (W i)).symm
    rw [he]
    have hh n a x : Summable (fun i =>
        (jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration (fun _ => g)) 0 U.term 1 i).value n a x) :=
      he ▸ hBranch n a x
    exact (jetKernelTree_branchingPart_tsum_of_joint_summable (fun _ => g) 0 κ b s c₁ cΓ
      S hb U.term 1 hU hh).trans (sine_normalize_one _)
  change JetKernel.tsum (Sum.elim U.term (Sum.elim V W)) = _
  rw [jetKernelTree_tsum_sum U.term (Sum.elim V W) hCarry hCon, jetKernelTree_tsum_sum V W hSelf hBranch, hV, hW]
  unfold JetKernelIntegration.integration
  apply JetKernel.ext_value
  funext n a x
  exact (add_assoc _ _ _).symm

end TiltedIsing.Impl.RG.Packet3
