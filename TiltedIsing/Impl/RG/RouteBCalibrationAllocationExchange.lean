-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexSymbols
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity

/-! # Signed exchange for all the children of an allocation -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Independently summed incoming children commute with the signed contraction
when the native complete occurrence majorant is summable jointly in the child
indices and Wick positions. The exterior permutation and its sign stay in the
same order as in the native colour contraction. -/
theorem sourceRGRawColorContraction_tsum_children_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    {I : Fin r → Type*} (V : (i : Fin r) → I i → SourceRGRawKernel)
    (hChild : ∀ i (a : Fin (d.family.words i).length → JetLeg) x,
      Summable (fun u => ‖V i u (d.family.words i).length a x‖))
    (R : ℝ)
    (hGram : ∀ z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ),
      let C := jetKernelOneStepCovariance g.value z
      ‖renormalizedVertexCumulant d.family C‖ ≤ jetKernelOneStepWickMajorant d.family C R)
    (hMass : Summable (fun z : (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
        ((i : Fin r) → I i) =>
      jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external) d.family g.value (sourceRGRawMaskedInput d.family d.mask
        (fun i => V i (z.2 i))) R (fun _ _ => 1) z.1))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    sourceRGRawColorContraction g r d (fun i n a y => ∑' u, V i u n a y) d.external α x =
      ∑' u : (i : Fin r) → I i, sourceRGRawColorContraction g r d
        (fun i => V i (u i)) d.external α x := by
  classical
  let a := d.family
  let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let J := (i : Fin r) → I i
  let U (u : J) := fun i => V i (u i)
  let W : Fin r → SourceRGRawKernel := fun i k b y => ∑' u, V i u k b y
  let Y := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
  let y (π : Equiv.Perm (Fin d.external)) (z : Z) : Y :=
    jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
  let T (π : Equiv.Perm (Fin d.external)) (z : Z) (K : Fin r → SourceRGRawKernel) :=
    jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask K) (y π z) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g.value z)
  have hT (π : Equiv.Perm (Fin d.external)) :
      Summable (fun v : Z × J => ‖T π v.1 (U v.2)‖) := by
    let pack (v : Z × J) : Y × J := (y π v.1, v.2)
    have hPack : Function.Injective pack := by
      intro v w h
      refine Prod.ext (funext fun j => ?_) (congrArg (fun v : Y × J => v.2) h)
      have hv := congrFun (congrArg (fun v : Y × J => v.1) h) (Fin.castAdd d.external j)
      simpa only [pack, y, jetKernelOneStepOccurrences, Fin.append_left] using hv
    refine (hMass.comp_injective hPack).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro v
    simp only [T, Function.comp_apply, pack, U, jetKernelOneStepCompleteMajorant, one_mul, norm_mul,
      y, jetKernelOneStepOccurrences, Fin.append_left]
    exact mul_le_mul_of_nonneg_left (hGram v.1) (norm_nonneg _)
  have hlin (π : Equiv.Perm (Fin d.external)) (z : Z) : T π z W = ∑' u, T π z (U u) := by
    let b (i : Fin r) (l : Fin (a.words i).length) := (y π z ((a.words i).get l)).1
    let w (i : Fin r) (l : Fin (a.words i).length) := (y π z ((a.words i).get l)).2
    let f i (u : I i) := sourceRGRawMaskedInput a d.mask (fun _ => V i u) i (b i) (w i)
    have hf i : Summable (fun u => ‖f i u‖) := by
      by_cases h : d.mask i (b i)
      · simpa only [f, sourceRGRawMaskedInput, ite_eq_left h] using hChild i (b i) (w i)
      · simp [f, sourceRGRawMaskedInput, h]
    have hread i : sourceRGRawMaskedInput a d.mask W i (b i) (w i) = ∑' u, f i u := by
      by_cases h : d.mask i (b i)
      · simp only [f, sourceRGRawMaskedInput, ite_eq_left h, W]
      · simp [f, sourceRGRawMaskedInput, h]
    have hprod (u : J) : jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a d.mask (U u))
        (y π z) = ∏ i, f i (u i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [sourceRGRawMaskedInput, U, f, b, w]
    simp only [T, hprod, tsum_mul_right]
    rw [reference_tsum_fin_prod I f hf]
    change (∏ i, sourceRGRawMaskedInput a d.mask W i (b i) (w i)) * _ = _
    simp only [hread]
  let C (π : Equiv.Perm (Fin d.external)) (u : J) := ∑' z : Z, T π z (U u)
  have hC π : Summable (C π) := ((hT π).of_norm.prod_symm).prod
  have hsum π : (∑' z : Z, T π z W) = ∑' u, C π u := by
    simp_rw [hlin]
    exact sourceWick_tsum_comm (fun z u => T π z (U u)) (hT π)
  let B (π : Equiv.Perm (Fin d.external)) :=
    (Equiv.Perm.sign π : ℂ) * jetKernelOneStepDatumNormalization a
  let f (K : Fin r → SourceRGRawKernel) := sourceRGRawColorContraction g r d K d.external α x
  have hf (K : Fin r → SourceRGRawKernel) : f K = (d.external.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin d.external), B π * ∑' z : Z, T π z K := by
    change sourceRGRawSector
      (jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value
        (sourceRGRawMaskedInput a d.mask K)) d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
      jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
    simp only [B, T, mul_assoc]
    rfl
  change f W = ∑' u, f (U u)
  simp_rw [hf, hsum]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => (hC π).mul_left (B π))]
  simp_rw [tsum_mul_left]

end TiltedIsing.Impl.RG
end
