-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractionPairing
import Mathlib.Tactic

/-! # Testing the physical contraction at one retained label word -/

public section

namespace TiltedIsing.Impl.RG

/-- The unalternated physical contraction tested at a fixed retained word
gives the complete cumulant sum on that word's assignment fiber. This keeps
the retained word fixed for the half-scale estimates and leaves the exact
datum factorial outside the sum (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrderedContraction_retainedTest_of_summable
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ) :
    let V := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let jet (v : V) (i : Fin n) := (v (sourceRetainedBlock q n i)).1
    let sites (v : V) (i : Fin n) := (v (sourceRetainedBlock q n i)).2
    let F (v : V) := jetKernelOneStepInputProduct a K v *
      (renormalizedVertexCumulant a (fun i j =>
        g (v (sourceBlackBlock q n i)) (v (sourceWhiteBlock q n j))) *
      test (sites v))
    Summable (fun v : {v : V // jet v = α} => F v.val) →
    HasSum (fun x => jetKernelOneStepNormalizedContraction a g K α x * test x)
      (jetKernelOneStepDatumNormalization a * ∑' v : {v : V // jet v = α}, F v.val) := by
  intro V jet sites F hF
  let X := Fin n → ℤ × ℤ
  let Z := Fin (q + q) → JetLeg × (ℤ × ℤ)
  let E : ((Fin n → JetLeg) × X) × Z ≃ V := jetWickExternalEquiv
  have hjet (v : V) : (E.symm v).1.1 = jet v := rfl
  let e : X × Z ≃ {v : V // jet v = α} :=
    { toFun := fun u => ⟨E ((α, u.1), u.2), by rw [← hjet, E.symm_apply_apply]⟩
      invFun := fun v => ((E.symm v.val).1.2, (E.symm v.val).2)
      left_inv := fun u => by simp
      right_inv := fun v => by
        apply Subtype.ext
        have he : ((α, (E.symm v.val).1.2), (E.symm v.val).2) = E.symm v.val :=
          Prod.ext (Prod.ext (v.property.symm.trans (hjet v.val).symm) rfl) rfl
        exact (congrArg E he).trans (E.apply_symm_apply v.val) }
  let f (u : X × Z) := F (jetKernelOneStepOccurrences u.2 α u.1)
  have hf : Summable f := e.summable_iff.mpr hF
  have heq (x : X) :
      jetKernelOneStepNormalizedContraction a g K α x * test x =
      jetKernelOneStepDatumNormalization a * ∑' z, f (x, z) := by
    simp only [jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction,
      mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [f, F, sites, sourceBlackBlock, sourceWhiteBlock, sourceRetainedBlock,
      jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right,
      Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    ac_rfl
  have ht : (∑' v : {v : V // jet v = α}, F v.val) = ∑' u, f u :=
    (e.tsum_eq (fun v => F v.val)).symm
  rw [ht, hf.tsum_prod]
  exact ((hf.prod.hasSum).mul_left (jetKernelOneStepDatumNormalization a)).congr_fun
    (fun x => heq x)

end TiltedIsing.Impl.RG
