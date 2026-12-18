-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # Normal summation in the marked Wick slot -/

public section

namespace TiltedIsing.Impl.RG

private theorem sourceWick_tsum_comm {X I : Type*} (F : X → I → ℂ)
    (h : Summable fun u : X × I => ‖F u.1 u.2‖) :
    (∑' z, ∑' i, F z i) = ∑' i, ∑' z, F z i := calc
  _ = ∑' u : X × I, F u.1 u.2 := h.of_norm.tsum_prod.symm
  _ = ∑' u : I × X, F u.2 u.1 :=
    ((Equiv.prodComm I X).tsum_eq (fun u : X × I => F u.1 u.2)).symm
  _ = _ := h.of_norm.prod_symm.tsum_prod

/-- A normally summed expansion of one marked raw slot commutes
with the signed contraction and its output alternation. The joint
absolute sum is over the actual labelled internal configurations
and the expansion index, separately for each output permutation
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_update_tsum_of_signedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (root : Fin r)
    (K : Fin r → SourceRGRawKernel) {I : Type*} (U : I → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let a := d.family
    let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let W (Y : SourceRGRawKernel) := Function.update K root Y
    let T (π : Equiv.Perm (Fin d.external)) (z : Z) (Y : SourceRGRawKernel) :=
      jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask (W Y))
        (jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g.value z)
    (∀ π, Summable fun v : Z × I => ‖T π v.1 (U v.2)‖) →
    let V : SourceRGRawKernel := fun n b y => ∑' i, U i n b y
    sourceRGRawColorContraction g r d (W V) d.external α x =
      ∑' i, sourceRGRawColorContraction g r d (W (U i)) d.external α x := by
  classical
  intro a Z W T hT V
  have hlin (π : Equiv.Perm (Fin d.external)) (z : Z) : T π z V = ∑' i, T π z (U i) := by
    let y := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
    let b (j : Fin r) := fun l => (y ((a.words j).get l)).1
    let w (j : Fin r) := fun l => (y ((a.words j).get l)).2
    let f (Y : SourceRGRawKernel) (j : Fin r) :=
      sourceRGRawMaskedInput a d.mask (W Y) j (b j) (w j)
    let c := renormalizedVertexCumulant a (jetKernelOneStepCovariance g.value z)
    let c' := (∏ j ∈ Finset.univ.erase root, f V j) * c
    have hfun (Y : SourceRGRawKernel) : T π z Y = f Y root * c' := by
      change (∏ j, f Y j) * c = _
      rw [← Finset.mul_prod_erase Finset.univ (f Y) (Finset.mem_univ root), mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      simp only [f, sourceRGRawMaskedInput, W, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hf : f V root = ∑' i, f (U i) root := by
      by_cases h : d.mask root (b root)
      · simp only [f, W, sourceRGRawMaskedInput, ite_eq_left h, Function.update_self, V]
      · simp only [f, sourceRGRawMaskedInput, ite_eq_right h, tsum_zero]
    simp_rw [hfun]
    rw [hf, tsum_mul_right]
  let C (π : Equiv.Perm (Fin d.external)) (i : I) := ∑' z : Z, T π z (U i)
  have hC π : Summable (C π) := ((hT π).of_norm.prod_symm).prod
  have hsum π : (∑' z : Z, T π z V) = ∑' i, C π i := by
    simp_rw [hlin]
    exact sourceWick_tsum_comm (fun z i => T π z (U i)) (hT π)
  let B (π : Equiv.Perm (Fin d.external)) :=
    (Equiv.Perm.sign π : ℂ) * jetKernelOneStepDatumNormalization a
  let f (Y : SourceRGRawKernel) := sourceRGRawColorContraction g r d (W Y) d.external α x
  have hf (Y : SourceRGRawKernel) : f Y = (d.external.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin d.external), B π * ∑' z : Z, T π z Y := by
    change sourceRGRawSector
      (jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value
        (sourceRGRawMaskedInput a d.mask (W Y))) d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
      jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
    simp only [B, T, mul_assoc]
    rfl
  change f V = ∑' i, f (U i)
  simp_rw [hf, hsum]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => (hC π).mul_left (B π))]
  simp_rw [tsum_mul_left]

end TiltedIsing.Impl.RG
