-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalIncoming
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # A common complete-word index for measured ordinary and marked children -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The ordinary and mixed finite charts have exactly the same positive
even degrees. The extra last degree of the ordinary chart is odd. -/
@[expose] def hmsosSampledShell_evenOrdinaryDegree (d : ℕ) :
    Fin d ≃ {k : Fin (2 * d) // Even (k.val + 2)} where
  toFun k := by
    refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
    change Even (2 * k.val + 2)
    exact ⟨k.val + 1, by omega⟩
  invFun k := ⟨k.val.val / 2, by have := k.val.isLt; omega⟩
  left_inv k := Fin.ext (by change 2 * k.val / 2 = k.val; omega)
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    obtain ⟨v, hv⟩ := k.property
    change 2 * (k.val.val / 2) = k.val.val
    omega

theorem hmsosSampledShell_evenOrdinaryDegree_length {d : ℕ} (k : Fin d) :
    2 * (k.val + 1) = (hmsosSampledShell_evenOrdinaryDegree d k).val.val + 2 := by
  change 2 * (k.val + 1) = 2 * k.val + 2
  omega

/-- The origin attached to an ordinary child is uniquely the position
of its first field. Replacing its relative coordinates by absolute
coordinates introduces no multiplicity (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_evenOrdinaryWordEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) (d : ℕ) :
    HmsosSampledShellAbsoluteWord Γ d ≃
      {a : FiniteVolumeBBFSiteWordIndex Γ d // Even (a.1.val + 2)} :=
  (Equiv.sigmaCongr (hmsosSampledShell_evenOrdinaryDegree d) fun k =>
    (Equiv.arrowCongr (finCongr (hmsosSampledShell_evenOrdinaryDegree_length k)) (Equiv.refl _)).trans
      (finiteVolumeBBFSiteWordCoordinates Γ _).symm).trans
    (Equiv.subtypeSigmaEquiv _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- On the complete-word equivalence the ordered field list in the
measured ordinary row is precisely the list in the marked row. -/
theorem hmsosSampledShell_evenOrdinaryWordEquiv_word
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (q : HmsosSampledShellAbsoluteWord Γ d) :
    finiteVolumeBBFSiteWord (hmsosSampledShell_evenOrdinaryWordEquiv Γ d q).val = List.ofFn q.2 := by
  let k := q.1
  let a := hmsosSampledShell_evenOrdinaryDegree d k
  let e := finCongr (hmsosSampledShell_evenOrdinaryDegree_length k)
  have h : (hmsosSampledShell_evenOrdinaryWordEquiv Γ d q).val =
      ⟨a.val, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (q.2 ∘ e.symm)⟩ := rfl
  rw [h, finiteVolumeBBFSiteWord, ite_eq_left a.property]
  change List.ofFn (finiteVolumeBBFSiteWordCoordinates Γ _ ((finiteVolumeBBFSiteWordCoordinates Γ _).symm
    (q.2 ∘ e.symm))) = _
  rw [Equiv.apply_symm_apply]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using (hmsosSampledShell_evenOrdinaryDegree_length k).symm
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    congr 1

/-- Enumerate both children by the same absolute complete words,
retaining the extra Boolean that records whether the child is mixed. -/
@[expose] noncomputable def hmsosSampledShell_mixedInputWordEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) (d : ℕ) :
    (Bool × HmsosSampledShellAbsoluteWord Γ d) ≃
      ({a : FiniteVolumeBBFSiteWordIndex Γ d // Even (a.1.val + 2)} ⊕
        HmsosSampledShellAbsoluteWord Γ d) :=
  (Equiv.boolProdEquivSum _).trans
    (Equiv.sumCongr (hmsosSampledShell_evenOrdinaryWordEquiv Γ d) (Equiv.refl _))

end TiltedIsing.Impl.Transfer

end
