-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

/-! # Scalar factors in the marked Wick slot -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying one marked input by a scalar multiplies every signed
contraction by that scalar. The same assertion holds at the level
of the defining series, since a scalar commutes with its sum. -/
theorem sourceRGRawColorContraction_update_mul
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (root : Fin r)
    (K : Fin r → SourceRGRawKernel) (U : SourceRGRawKernel) (c : ℂ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawColorContraction g r d (Function.update K root (fun m b y => c * U m b y)) n α x =
      c * sourceRGRawColorContraction g r d (Function.update K root U) n α x := by
  by_cases hn : n = d.external
  · subst n
    let a : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + d.external) := d.family
    let A (L : SourceRGRawKernel) := sourceRGRawMaskedInput a d.mask (Function.update K root L)
    let U' : SourceRGRawKernel := fun m b y => c * U m b y
    have hprod (y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
        jetKernelOneStepInputProduct a (A U') y =
          c * jetKernelOneStepInputProduct a (A U) y := by
      let F (L : SourceRGRawKernel) (i : Fin r) :=
        A L i (fun l => (y ((a.words i).get l)).1)
          (fun l => (y ((a.words i).get l)).2)
      change (∏ i, F U' i) = c * ∏ i, F U i
      rw [← Finset.mul_prod_erase _ (F U') (Finset.mem_univ root),
        ← Finset.mul_prod_erase _ (F U) (Finset.mem_univ root)]
      have hr : F U' root = c * F U root := by
        simp only [F, A, sourceRGRawMaskedInput, Function.update_self, U']
        split
        · rfl
        · exact (mul_zero c).symm
      rw [hr, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun i hi => by
        simp only [F, A, sourceRGRawMaskedInput, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hc (β : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
        jetKernelOneStepContraction (q := d.pairs) (n := d.external) a g.value (A U') β y =
          c * jetKernelOneStepContraction (q := d.pairs) (n := d.external) a g.value (A U) β y := by
      unfold jetKernelOneStepContraction
      simp only [hprod, mul_assoc, tsum_mul_left]
    change sourceRGRawSector (n := d.external) (jetKernelOneStepAlternatingContraction
      a g.value (A U')) d.external α x =
      c * sourceRGRawSector (n := d.external) (jetKernelOneStepAlternatingContraction
        a g.value (A U)) d.external α x
    rw [sourceRGRawSector, dite_eq_left rfl, sourceRGRawSector, dite_eq_left rfl]
    change jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
      a g.value (A U') α x = c * jetKernelOneStepAlternatingContraction a g.value (A U) α x
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
      jetKernelOneStepNormalizedContraction
    simp only [hc, mul_left_comm _ c, ← Finset.mul_sum]
  · have hz W : sourceRGRawColorContraction g r d W n α x = 0 := dite_eq_right hn
    simp only [hz, mul_zero]

end TiltedIsing.Impl.RG
