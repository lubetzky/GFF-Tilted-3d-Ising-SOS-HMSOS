-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling
import Mathlib.Tactic

/-! # Exact carry of the sampled source remainder

The first trim replaces zero jets by the signed Taylor rows. Each
row has one derivative. At later identity vertices the zero-jet
part is already zero, and there is no new sampler cost.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceTaylorOutput_ne_zeroWord (i : TaylorRow) :
    (taylorOutput i).1 ≠ zeroWord := by
  intro h
  have he := congrArg wordOrder h
  have hu : wordOrder (taylorOutput i).1 = 1 :=
    sourceBilinearUnit_order i.2.1 i.2.2.1
  rw [hu, zeroWord_order] at he
  omega

/-- The fixed source trim sends the zero derivative word to zero
at each position. This is an identity on the spatial representative. -/
theorem item5_sourceTrim_zeroWord [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ) (x : Fin 2 → Pt) :
    sourceBilinearSpatialRemainder D k K (fun _ => JetMultiIndex.zero) x = 0 := by
  suffices h : ∀ i : remainderOutput ⁻¹' {(zeroWord, x)},
      remainderCoefficient D k K i = 0 by
    change (∑' i : remainderOutput ⁻¹' {(zeroWord, x)}, remainderCoefficient D k K i) = 0
    simp only [h, tsum_zero]
  rintro ⟨i, hi⟩
  change remainderOutput i = (zeroWord, x) at hi
  cases i with
  | inl y =>
    change y = (zeroWord, x) at hi
    subst y
    simp [remainderCoefficient, carried]
  | inr y =>
    exact False.elim (sourceTaylorOutput_ne_zeroWord y (congrArg Prod.fst hi))

/-- Once a source bilinear has no zero derivative word, a later sampler
acts as the identity on all its coefficients. No repeated one-shell
sampler constant enters along a carry chain. -/
theorem item5_sourceTrim_eq_self_of_zeroWord [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (hK : ∀ x, K (fun _ => JetMultiIndex.zero) x = 0) :
    sourceBilinearSpatialRemainder D k K = K := by
  funext m x
  by_cases h : m = zeroWord
  · subst m
    exact (item5_sourceTrim_zeroWord D k K x).trans (hK x).symm
  unfold sourceBilinearSpatialRemainder
  let a : remainderOutput ⁻¹' {(m, x)} := ⟨.inl (m, x), rfl⟩
  rw [tsum_eq_single a]
  · simp [a, remainderCoefficient, carried, h]
  rintro ⟨i, hi⟩ hia
  change remainderOutput i = (m, x) at hi
  cases i with
  | inl y =>
    change y = (m, x) at hi
    subst y
    exact False.elim (hia rfl)
  | inr y =>
    simp only [remainderCoefficient, Sum.elim_inr, taylorCoefficient]
    rw [show K zeroWord y.1 = 0 from hK y.1, zero_mul]

private theorem sourceBilinearAlternating_eq_self_of_antisymmetric (K : SourceBilinearKernel)
    (hK : ∀ a m x (π : Equiv.Perm (Fin 2)), K (a ∘ π) (m ∘ π) (x ∘ π) =
      (Equiv.Perm.sign π : ℂ) * K a m x) :
    sourceBilinearAlternating K = K := by
  funext a m x
  have hs (π : Equiv.Perm (Fin 2)) :
      (Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign π : ℂ) = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]
  change (((2 : ℕ).factorial : ℂ))⁻¹ * (∑ π : Equiv.Perm (Fin 2),
    (Equiv.Perm.sign π : ℂ) * K (a ∘ π) (m ∘ π) (x ∘ π)) = K a m x
  simp only [hK, ← mul_assoc, hs, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_two]
  ring

/-- The full production projection, including exterior antisymmetry,
is idempotent across shells on a lone carried positive-source bilinear. -/
theorem KernelChart.item5_sourceR_bilinear_carry (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell)
    (k k' : ℕ) (e : CoefficientRgEdge) (K : Raw) :
    bilinear e (D.sourceR (k' + 1) e (D.sourceR (k + 1) e K)) =
      bilinear e (D.sourceR (k + 1) e K) := by
  rw [D.sourceGraph A hS hD k', D.sourceGraph A hS hD k]
  let R := sourceBilinearF54Remainder A (k + 1) (bilinear e K)
  have hzero (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
      R a (fun _ => JetMultiIndex.zero) x = 0 := by
    simp only [R, sourceBilinearF54Remainder, sourceBilinearAlternating,
      jetKernelOneStepAlternating, Function.comp_apply, item5_sourceTrim_zeroWord,
      mul_zero, Finset.sum_const_zero]
  change sourceBilinearAlternating (fun a =>
    @sourceBilinearSpatialRemainder (jetF54SamplingKernel A) A.shell (k' + 1) (R a)) = R
  have htrim : (fun a =>
      @sourceBilinearSpatialRemainder (jetF54SamplingKernel A) A.shell (k' + 1) (R a)) = R :=
    funext fun a => @item5_sourceTrim_eq_self_of_zeroWord (jetF54SamplingKernel A)
      A.shell (k' + 1) (R a) (hzero a)
  rw [htrim]
  apply sourceBilinearAlternating_eq_self_of_antisymmetric
  intro a m x π
  apply sourceBilinearAlternating_comp

end TiltedIsing.Impl.RG.Packet3
