-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksShellChildDifferential

import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedBranchSum
import Mathlib.Tactic

/-! # Grouping the signed endpoint replacements by ordinary shell datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private def item4GroupedChildIx (I M : Type) : PreparedShellGroup → Type
  | .inl _ => M
  | .inr (.inl _) => M
  | .inr (.inr a) => Fin (a.1 + 2) × M × (Fin (a.1 + 1) → I)

private def item4GroupedChildEquiv (I M : Type) :
    ((a : PreparedShellGroup) × item4GroupedChildIx I M a) ≃ EndpointMarkStepIx I M where
  toFun
    | ⟨.inl (), i⟩ => .inl i
    | ⟨.inr (.inl a), i⟩ => .inr (.inl (a, i))
    | ⟨.inr (.inr ⟨r, a⟩), i⟩ => .inr (.inr ⟨r, a, i⟩)
  invFun
    | .inl i => ⟨.inl (), i⟩
    | .inr (.inl (a, i)) => ⟨.inr (.inl a), i⟩
    | .inr (.inr ⟨r, a, i⟩) => ⟨.inr (.inr ⟨r, a⟩), i⟩
  left_inv w := by rcases w with ⟨⟨⟩ | (a | ⟨r, a⟩), i⟩ <;> rfl
  right_inv w := by rcases w with i | (⟨a, i⟩ | ⟨r, a, i⟩) <;> rfl

/-- Collapse the signed child replacements on the same groups used for
differentiating the ordinary series. Each group retains the original
ordered child multiplicities before the signed sum. At shell zero the
distinguished children are the two initial endpoint addresses. -/
theorem KernelRoots.hasSum_groupedChildVariationCoefficient_of_finiteMass
    {p : Fin 2 → ℝ × ℝ} (U : KernelRoots p) {M : Type} (K : M → JetKernel p)
    (Q : JetKernelTreeNormParameters) {g : JetKernelOneStepPairingData p} {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hU : (∑' a, (U.term a).normAt Q.κ Q.ρ Q.s) < ⊤)
    (hK : (∑' a, (K a).normAt Q.κ Q.ρ Q.s) < ⊤)
    (dg : JetKernelOneStepPairingData p) (n : ℕ) (α : Fin (n + 2) → JetLeg)
    (z : Fin (n + 2) → Pt)
    (hMark : Summable (fun a => (U.endpointMarkedContract g K a).value (n + 2) α z)) :
    let V : JetKernelFiniteInputSpace p Q := ⟨JetKernel.tsum U.term,
      (JetKernel.tsum_normAt_le U.term Q.κ Q.ρ Q.s).trans_lt hU⟩
    let W : JetKernelFiniteInputSpace p Q := ⟨JetKernel.tsum K,
      (JetKernel.tsum_normAt_le K Q.κ Q.ρ Q.s).trans_lt hK⟩
    HasSum (groupedShellDifferentialCoefficient Q S dg V W 0 n α z)
      (∑' a, (U.endpointMarkedContract g K a).value (n + 2) α z) := by
  intro V W
  let e := item4GroupedChildEquiv U.Ix M
  let F (a : EndpointMarkStepIx U.Ix M) := (U.endpointMarkedContract g K a).value (n + 2) α z
  let f (a : PreparedShellGroup) (i : item4GroupedChildIx U.Ix M a) := F (e ⟨a, i⟩)
  have hf : Summable (fun w : (a : PreparedShellGroup) × item4GroupedChildIx U.Ix M a =>
      f w.1 w.2) := hMark.comp_injective e.injective
  have hsum (a : PreparedShellGroup) : (∑' i, f a i) =
      groupedShellDifferentialCoefficient Q S dg V W 0 n α z a := by
    rcases a with _ | (a | ⟨r, a⟩)
    · rfl
    · rw [groupedShellDifferentialCoefficient_self, zero_mul, zero_add]
      change (JetKernel.tsum (fun i => JetKernel.oneStepCanonicalSelf g a (K i))).value (n + 2) α z =
        (JetKernel.oneStepCanonicalSelf g a (JetKernel.tsum K)).value (n + 2) α z
      rw [S.self_tsum Q.ρ Q.rho_pos a K hK]
    · rw [groupedShellDifferentialCoefficient_branch, zero_mul, zero_add]
      let fa (i : Fin (r + 2) × M × (Fin (r + 1) → U.Ix)) := f (.inr (.inr ⟨r, a⟩)) i
      have hfa : Summable fa := hf.sigma_factor (.inr (.inr ⟨r, a⟩))
      change (∑' i, fa i) = _
      rw [hfa.tsum_prod, tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      have hi := oneStepColor_markedChildren_tsum_of_finiteMass S Q.rho_pos a i U.term K hU hK
      exact congrArg (fun B : JetKernel p => B.value (n + 2) α z) hi
  have h := hf.sigma.hasSum
  rw [← hf.tsum_sigma] at h
  change HasSum (fun b => ∑' c, f b c) (∑' w, F (e w)) at h
  rw [e.tsum_eq F] at h
  simpa only [hsum] using h

end TiltedIsing.Impl.RG.Packet3
