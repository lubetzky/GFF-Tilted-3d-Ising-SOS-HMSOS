-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Addresses

/-! # Restrict the distinguished birth inside a canonical suffix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The suffixes of selected births are exactly the suffixes whose
distinguished birth passes the selection. The other ordered slots
carry their original indices, including repeated siblings. -/
@[expose] def item4RestrictedSuffixEquiv {k : ℕ} {I : Type} (S : I → Prop) :
    (n : ℕ) → Item4SuffixIx k {i : I // S i} n ≃
      {a : Item4SuffixIx k I n // S (item4BirthOccurrence n a)}
  | 0 => Equiv.refl _
  | n + 1 =>
    let e := item4RestrictedSuffixEquiv S n
    { toFun := fun a =>
        match a with
        | .inl i => ⟨.inl (e i).val, (e i).property⟩
        | .inr (.inl (d, i)) => ⟨.inr (.inl (d, (e i).val)), (e i).property⟩
        | .inr (.inr ⟨r, d, p, i, b⟩) =>
          ⟨.inr (.inr ⟨r, d, p, (e i).val, b⟩), (e i).property⟩
      invFun := fun a => match a with
        | ⟨.inl i, hi⟩ => .inl (e.symm ⟨i, hi⟩)
        | ⟨.inr (.inl (d, i)), hi⟩ => .inr (.inl (d, e.symm ⟨i, hi⟩))
        | ⟨.inr (.inr ⟨r, d, p, i, b⟩), hi⟩ =>
          .inr (.inr ⟨r, d, p, e.symm ⟨i, hi⟩, b⟩)
      left_inv := by
        rintro (i | (⟨d, i⟩ | ⟨r, d, p, i, b⟩))
        all_goals dsimp only; rw [e.symm_apply_apply]
      right_inv := by
        rintro ⟨i | (⟨d, i⟩ | ⟨r, d, p, i, b⟩), hi⟩
        all_goals apply Subtype.ext; dsimp only; rw [e.apply_symm_apply] }

/-- Filtering at birth commutes with actual addressed propagation. -/
theorem KernelChart.item4Propagate_restrict (D : KernelChart) (V : JetKernel D.p)
    (u : ℕ → JetFlowLocalVector × ℂ) (g : ℕ → JetKernelOneStepPairingData D.p)
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) (S : I → Prop) (n : ℕ)
    (a : Item4SuffixIx k {i : I // S i} n) :
    D.item4Propagate V u g k (fun i : {i : I // S i} => K i.val) n a =
      D.item4Propagate V u g k K n ((item4RestrictedSuffixEquiv S n) a).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases a with i | (⟨d, i⟩ | ⟨r, d, p, i, b⟩)
    · simp only [KernelChart.item4Propagate, item4RestrictedSuffixEquiv, Equiv.coe_fn_mk,
        KernelRoots.endpointMarkedContract, Sum.elim_inl, ih] <;> rfl
    · simp only [KernelChart.item4Propagate, item4RestrictedSuffixEquiv, Equiv.coe_fn_mk,
        KernelRoots.endpointMarkedContract, Sum.elim_inr, Sum.elim_inl, ih] <;> rfl
    · let j := k + n + 1
      let H : Hist j := fun i => u i.val
      let R := (D.item4AddressedOut V u g (k + n)).map (D.rem j)
      let U := D.rootInput H (R.insert (D.oldLocal H))
      let norm (L : JetKernel D.p) := (D.rem j L).normalize (1 + KernelChart.z H)
      let K₀ (a : Item4SuffixIx k {i : I // S i} n) :=
        norm (D.item4Propagate V u g k (fun i : {i : I // S i} => K i.val) n a)
      let K₁ (a : Item4SuffixIx k I n) := norm (D.item4Propagate V u g k K n a)
      let i' := ((item4RestrictedSuffixEquiv S n) i).val
      have hchildren : singleMarkChildren U.term K₀ p i b = singleMarkChildren U.term K₁ p i' b := by
        funext l
        refine Fin.succAboveCases p ?_ (fun m => ?_) l
        · simpa only [singleMarkChildren, Fin.insertNth_apply_same] using congrArg norm (ih i)
        · simp only [singleMarkChildren, Fin.insertNth_apply_succAbove]
      exact congrArg (fun f => (JetKernel.oneStepColorContraction (g j) (r + 2) d f).smul
        ((r + 2).factorial : ℂ)⁻¹) hchildren

/-- The selected positive mass can be evaluated by propagating only the
selected birth kernels. No sum over siblings is dropped. -/
theorem KernelChart.item4Propagate_restricted_tsum (D : KernelChart) (V : JetKernel D.p)
    (u : ℕ → JetFlowLocalVector × ℂ) (g : ℕ → JetKernelOneStepPairingData D.p)
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) (S : I → Prop) (n : ℕ)
    (mass : JetKernel D.p → ℝ≥0∞) :
    (∑' a : {a : Item4SuffixIx k I n // S (item4BirthOccurrence n a)},
      mass (D.item4Propagate V u g k K n a.val)) =
    ∑' a, mass (D.item4Propagate V u g k (fun i : {i : I // S i} => K i.val) n a) := by
  rw [← (item4RestrictedSuffixEquiv S n).tsum_eq]
  exact tsum_congr (fun a => congrArg mass (D.item4Propagate_restrict V u g k K S n a).symm)

end TiltedIsing.Impl.RG.Packet3
