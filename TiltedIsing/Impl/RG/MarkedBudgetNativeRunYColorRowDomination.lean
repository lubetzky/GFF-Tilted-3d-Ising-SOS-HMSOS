-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceColorCount
import Mathlib.Tactic

/-! # Absolute domination of the signed ordered colour datum -/

public section

namespace TiltedIsing.Impl.RG

/-- The rescaled positive row for the dominating inputs bounds the actual
signed masked datum. The finite retained permutation average is kept on
the original labels. -/
theorem sourceRGRawColorContraction_jetNorm_le_of_dominatedColorRows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (U K : Fin (r + 1) → SourceRGRawKernel)
    (hUK : ∀ i α x, ‖U i (d.family.words i).length α x‖ ≤ ‖K i (d.family.words i).length α x‖)
    (hK : ∀ α x, Summable (jetKernelOneStepKernelMajorant d.family
      (sourceRGRescaledPairing g s).value
      (fun i β y => (s : ℂ) ^ jetWordOrder β * sourceRGRawMaskedInput d.family d.mask K i β y)
      (Real.sqrt (cΓ * s)) α x)) (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    s ^ jetWordOrder α * ‖sourceRGRawColorContraction g (r + 1) d U d.external α x‖ ≤
      sourceRGRescaledColorRowMass g s cΓ d K α x := by
  classical
  let := G.normedGroup
  let := G.innerSpace
  let g' := sourceRGRescaledPairing g s
  let R := Real.sqrt (cΓ * s)
  let A := sourceRGRawMaskedInput d.family d.mask U
  let A' (i : Fin (r + 1)) (β : Fin (d.family.words i).length → JetLeg)
      (y : Fin (d.family.words i).length → ℤ × ℤ) := (s : ℂ) ^ jetWordOrder β * A i β y
  let K' (i : Fin (r + 1)) (β : Fin (d.family.words i).length → JetLeg)
      (y : Fin (d.family.words i).length → ℤ × ℤ) :=
    (s : ℂ) ^ jetWordOrder β * sourceRGRawMaskedInput d.family d.mask K i β y
  have hPoint (i) (β) (y) : ‖A' i β y‖ ≤ ‖K' i β y‖ := by
    simp only [A', K', norm_mul, A, sourceRGRawMaskedInput]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    split_ifs with h
    · exact hUK i β y
    · rfl
  have hCmp (β : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) z :
      jetKernelOneStepKernelMajorant d.family g'.value A' R β y z ≤
        jetKernelOneStepKernelMajorant d.family g'.value K' R β y z := by
    unfold jetKernelOneStepKernelMajorant
    apply mul_le_mul_of_nonneg_right _ (by unfold jetKernelOneStepWickMajorant R; positivity)
    unfold jetKernelOneStepInputProduct
    rw [norm_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hPoint i _ _)
  have hGram := jetKernelOneStep_concrete_gram s cΓ G.scale_pos g.value G.left G.right
    G.gram G.left_bound G.right_bound
  have hEven (i) : Even (d.family.words i).length := (d.length i).symm ▸ d.even i
  have hRow (π : Equiv.Perm (Fin d.external)) :
      ‖jetKernelOneStepContraction d.family g'.value A' (α ∘ π) (x ∘ π)‖ ≤
        ∑' z, jetKernelOneStepKernelMajorant d.family g'.value K' R (α ∘ π) (x ∘ π) z := by
    have hh : Summable (jetKernelOneStepKernelMajorant d.family g'.value K' R (α ∘ π) (x ∘ π)) :=
      hK _ _
    have hA := hh.of_nonneg_of_le
      (fun z => by unfold jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant R; positivity)
      (hCmp (α ∘ π) (x ∘ π))
    have h := jetKernelOneStepContraction_le_majorant_of_summable (n := d.external)
      (q := d.pairs) d.family hEven g'.value
      (jetKernelOneStepRescaledVector s (fun l => l.1.2.order) G.left)
      (jetKernelOneStepRescaledVector s (fun l => l.1.2.order) G.right)
      R (Real.sqrt_nonneg _) hGram.1 hGram.2.1 hGram.2.2 A' (α ∘ π) (x ∘ π) hA
    exact h.2.trans (hA.tsum_le_tsum (hCmp (α ∘ π) (x ∘ π)) hh)
  have hRaw : sourceRGRawColorContraction g (r + 1) d U d.external α x =
      jetKernelOneStepAlternatingContraction d.family g.value A α x := by
    change sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction d.family g.value A) d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    rfl
  have hScale : ‖jetKernelOneStepAlternatingContraction (n := d.external) (q := d.pairs)
      d.family g'.value A' α x‖ =
      s ^ jetWordOrder α * ‖sourceRGRawColorContraction g (r + 1) d U d.external α x‖ := by
    have h := sourceRGAlternatingContraction_rescaleJets (n := d.external) (q := d.pairs)
      d.family hEven g.value A G.scale_pos α x
    calc
      _ = ‖(s : ℂ) ^ jetWordOrder α *
          jetKernelOneStepAlternatingContraction (n := d.external) (q := d.pairs) d.family g.value A α x‖ :=
        congrArg (fun z : ℂ => ‖z‖) h
      _ = _ := by
        rw [hRaw]
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos]
        rfl
  rw [← hScale]
  let t := (d.external.factorial : ℝ)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hSign (π : Equiv.Perm (Fin d.external)) : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  change t * ‖∑ π : Equiv.Perm (Fin d.external), _‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht).trans ?_
  change t * (∑ π : Equiv.Perm (Fin d.external), ‖(Equiv.Perm.sign π : ℂ) *
    jetKernelOneStepNormalizedContraction d.family g'.value A' (α ∘ π) (x ∘ π)‖) ≤ _
  simp only [jetKernelOneStepNormalizedContraction]
  simp_rw [norm_mul, hSign, one_mul]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun π _ => hRow π) (norm_nonneg _)) ht).trans_eq ?_
  unfold sourceRGRescaledColorRowMass sourceRGAlternatingMarkedRowMass
  change t * (‖jetKernelOneStepDatumNormalization d.family‖ * _) =
    ‖jetKernelOneStepDatumNormalization d.family‖ * (t * _)
  dsimp only [g', K', R]
  exact mul_left_comm _ _ _

end TiltedIsing.Impl.RG
