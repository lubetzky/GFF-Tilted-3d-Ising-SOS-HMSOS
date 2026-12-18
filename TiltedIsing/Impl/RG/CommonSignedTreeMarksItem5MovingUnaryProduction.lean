-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredPrefix

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaylorWickLimit

/-! # The moving sourced unary row on either chart -/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem subword_fin_one (e : SourceWord) (owner : Fin e.length → Fin 1)
    (i : Fin 1) : subword e owner i = e := by
  unfold subword
  have he : ∀ k, owner k = i := fun _ => Subsingleton.elim _ _
  simp only [List.ofFn_eq_map, List.filterMap_map, he, ite_true, Function.comp_apply,
    List.filterMap_eq_map']
  rw [← List.ofFn_eq_map, List.ofFn_get]

/-- At arity one the entire ordered source word goes to the only child.
For a nonempty word the one selected component is regular, on Taylor
and sine shells alike. The moving centers therefore converge under the
absolute majorant for the actual selected Gaussian row. -/
theorem Item5CenteredState.tendsto_centeredUnary_of_dominated
    {ι : Type*} {L : Filter ι} {q n j : ℕ} {D : KernelChart}
    (VF : ι → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (e : SourceWord) (he : e ≠ [])
    (Z : ι → Finset (Fin (q + q) → JetLeg × Pt)) (hZ : Tendsto Z L atTop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hp : ∀ k l y, Tendsto (fun F => (VF F).prepared H Γ e k l y) L
      (𝓝 (V.prepared H Γ e k l y)))
    (B : (Fin (q + q) → JetLeg × Pt) → ℝ) (hB : Summable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hdom : ∀ᶠ F in L, ∀ z ∈ Z F,
      ‖jetKernelOneStepInputProduct a
          (sourceRGRawMaskedInput a mask (fun _ => (VF F).prepared H Γ e))
          (jetKernelOneStepOccurrences z l x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)‖ ≤ B z) :
    Tendsto (fun F => item5CenteredContraction a mask (Z F) e g (selection D j)
      (fun f _ => (VF F).component H Γ f) l x) L
      (𝓝 (jetKernelOneStepDatumNormalization a *
        jetKernelOneStepContraction a g
          (sourceRGRawMaskedInput a mask (fun _ => V.prepared H Γ e)) l x)) := by
  let K (W : Item5CenteredState D) :=
    sourceRGRawMaskedInput a mask (fun _ => W.prepared H Γ e)
  have hK (i : Fin 1) (a' : Fin (a.words i).length → JetLeg) (y : Fin (a.words i).length → Pt) :
      Tendsto (fun F => K (VF F) i a' y) L (𝓝 (K V i a' y)) := by
    simp only [K, sourceRGRawMaskedInput]
    split
    · exact hp _ _ _
    · exact tendsto_const_nhds
  have hcenter := tendsto_finiteContraction_of_dominated a g Z hZ
    (fun F => K (VF F)) (K V) hK l x B hB hB₀ hdom
  refine ((tendsto_const_nhds (x := jetKernelOneStepDatumNormalization a)).mul hcenter).congr
    fun F => ?_
  have hsel : selection D j e = {.regular} := by
    simp only [selection, he, and_false, ite_false]
  have hreg : (VF F).component H Γ e .regular = ⟨(VF F).prepared H Γ e, none⟩ := by
    simp only [component, he, and_false, ite_false]
  let U : SourceWord → Raw := fun _ => (VF F).prepared H Γ e
  let W : SourceWord → Fin 1 → Item5InputComponent → Item5InputComponent.Value :=
    fun _ _ => (VF F).component H Γ e
  have hW : ∀ f i, W f i .regular = ⟨U f, none⟩ := fun _ _ => hreg
  have hactual :
      item5CenteredContraction a mask (Z F) e g (selection D j)
        (fun f _ => (VF F).component H Γ f) l x =
      item5CenteredContraction a mask (Z F) e g (fun _ => {.regular}) W l x := by
    simp only [item5CenteredContraction, subword_fin_one, hsel, W]
  rw [hactual, regularContraction_eq_finite a heven mask (Z F) e g U W hW l x]
  simp only [subword_fin_one, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one, U, K, Finset.sum_const, Fintype.card_fun,
    one_pow, one_nsmul]
  have hn : (e.length.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e.length
  rw [mul_comm (e.length.factorial : ℂ)⁻¹ (jetKernelOneStepDatumNormalization a),
    mul_assoc, ← mul_assoc (e.length.factorial : ℂ)⁻¹ (e.length.factorial : ℂ),
    inv_mul_cancel₀ hn, one_mul]

end TiltedIsing.Impl.RG.Packet3
