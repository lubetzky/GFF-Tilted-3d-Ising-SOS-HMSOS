-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedLowPairing
public import TiltedIsing.Impl.RG.JetKernelOneStepWickFormExpansion
import Mathlib.Tactic

/-! # Complete occurrence coordinates for the physical contracted source -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- A normalized selected contraction tested on retained low fields equals the
complete signed occurrence sum. Absolute convergence of that sum supplies
both the retained-position summability and the exchange of contracted and
retained coordinates (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOrderedContraction_pairing_of_summable
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {R : ℝ} (φ : JetLowFamily R n) :
    let F (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepDatumNormalization a * jetKernelOneStepInputProduct a K v *
        renormalizedVertexCumulant a (fun i j =>
          g (v (sourceBlackBlock q n i)) (v (sourceWhiteBlock q n j))) *
        ∏ i, φ.jetValue i (v (sourceRetainedBlock q n i)).1 (v (sourceRetainedBlock q n i)).2
    Summable (fun v => ‖F v‖) →
      (∀ α, Summable (fun x => jetKernelOneStepNormalizedContraction a g K α x *
        ∏ i, φ.jetValue i (α i) (x i))) ∧
      (∑ α, ∑' x, jetKernelOneStepNormalizedContraction a g K α x *
        ∏ i, φ.jetValue i (α i) (x i)) = ∑' v, F v := by
  intro F hF
  let A := Fin n → JetLeg
  let X := Fin n → ℤ × ℤ
  let Z := Fin (q + q) → JetLeg × (ℤ × ℤ)
  let e : A × X × Z ≃ (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
    (Equiv.prodAssoc A X Z).symm.trans jetWickExternalEquiv
  let f (α : A) (x : X) (z : Z) := F (jetKernelOneStepOccurrences z α x)
  have h : Summable (fun v : A × X × Z => f v.1 v.2.1 v.2.2) :=
    hF.of_norm.comp_injective e.injective
  have hα (α : A) : Summable (fun v : X × Z => f α v.1 v.2) := h.prod_factor α
  have heq (α : A) (x : X) :
      jetKernelOneStepNormalizedContraction a g K α x * ∏ i, φ.jetValue i (α i) (x i) =
        ∑' z, f α x z := by
    simp only [jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction,
      mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [f, F, sourceBlackBlock, sourceWhiteBlock, sourceRetainedBlock,
      jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right,
      Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    ac_rfl
  simp_rw [heq]
  refine ⟨fun α => (hα α).prod, ?_⟩
  rw [← e.tsum_eq]
  change _ = ∑' v : A × X × Z, f v.1 v.2.1 v.2.2
  rw [h.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl fun α _ => (hα α).tsum_prod.symm

/-- Split complete assignments into their full label word and full position
word. This is the grouping used by the localized two-leg estimate. -/
theorem sourceRGCompletePairing_eq_labelSum_of_summable {N : ℕ}
    (F : (Fin N → JetLeg × (ℤ × ℤ)) → ℂ)
    (h : Summable (fun v => ‖F v‖)) :
    (∑' v, F v) = ∑ α : Fin N → JetLeg, ∑' x : Fin N → ℤ × ℤ, F (fun j => (α j, x j)) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => JetLeg)
    (fun _ => ℤ × ℤ)).symm
  have hs : Summable (fun w => F (e w)) := h.of_norm.comp_injective e.injective
  rw [← e.tsum_eq, hs.tsum_prod, tsum_fintype]
  rfl

/-- Summability on each of the finitely many complete label words gives
absolute convergence of the unrestricted occurrence sum. -/
theorem sourceRGCompletePairing_summable_of_labelSums {N : ℕ}
    (F : (Fin N → JetLeg × (ℤ × ℤ)) → ℂ)
    (h : ∀ α : Fin N → JetLeg, Summable (fun x : Fin N → ℤ × ℤ =>
      ‖F (fun j => (α j, x j))‖)) :
    Summable (fun v => ‖F v‖) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => JetLeg)
    (fun _ => ℤ × ℤ)).symm
  have hs : Summable (fun w => ‖F (e w)‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2 ⟨h, Summable.of_finite⟩
  exact e.summable_iff.mp hs

end TiltedIsing.Impl.RG
