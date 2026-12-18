-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
public import TiltedIsing.Impl.RG.JetKernelOneStepCovariance
public import TiltedIsing.Impl.RG.JetKernel
import Mathlib.Tactic

/-!
# Exact row transport through the signed contraction

Rescaled generators `Ψ(α,m,x)s⁻|m|`. The covariance
and the full child coefficients are changed together. The proof uses
the actual Berezin cumulant's replica determinants, keeping their signs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Row and column factors pass through the entire signed cumulant.
No nonzero or distinctness condition on covariance entries is needed. -/
theorem jetKernelOneStep_cumulant_row_column
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) (u v : Fin q → ℂ) :
    renormalizedVertexCumulant a (fun i j => u i * v j * C i j) =
      ((∏ i, u i) * ∏ j, v j) * renormalizedVertexCumulant a C := by
  have hrep : gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
      (fun i j => u i * v j * C i j) =
      ((∏ i, u i) * ∏ j, v j) *
        gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex C := by
    unfold gaussianReplicaConnectedMoment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    have hm : gaussianReplicaMatrix P a.blackVertex a.whiteVertex
        (fun i j => u i * v j * C i j) =
        fun i j => u i * (v j * gaussianReplicaMatrix P a.blackVertex a.whiteVertex C i j) := by
      ext i j
      simp only [gaussianReplicaMatrix]
      split_ifs <;> ring
    have hd := Matrix.det_mul_column u
      (fun i j : Fin q => v j * gaussianReplicaMatrix P a.blackVertex a.whiteVertex C i j)
    have hd' := Matrix.det_mul_row v (gaussianReplicaMatrix P a.blackVertex a.whiteVertex C)
    dsimp only [Matrix.of] at hd hd'
    rw [hm]
    exact (congrArg (fun z : ℂ => (wickPartitionCoefficient P : ℝ) • z)
      (hd.trans (congrArg (fun z : ℂ => (∏ i, u i) * z) hd'))).trans (by
        simp only [Algebra.smul_def]; ring)
  unfold renormalizedVertexCumulant
  rw [a.physical_cumulant id id (renormalizedExternalVectors n)
      (fun i j => u i * v j * C i j) heven,
    a.physical_cumulant id id (renormalizedExternalVectors n) C heven]
  simp only [Matrix.submatrix_id_id]
  change (Grassmann.monomialBasis n).coord _
      ((a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
        (fun i j => u i * v j * C i j)) • _) = _
  rw [hrep]
  simp only [map_smul, smul_eq_mul]
  change _ = ((∏ i, u i) * ∏ j, v j) *
    (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex C *
      ((Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))))
  ring

/-- `t` rescales each generator and is nonzero on the
whole label carrier. Each complete input receives its product of field
factors; each covariance receives the two inverse factors. The signed
output receives exactly the product of its retained field factors.
The statement applies to infinite sums without exchanging their order. -/
theorem jetKernelOneStepContraction_row_transport
    {L X : Type*} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (t : L → ℂ) (ht : ∀ l, t l ≠ 0)
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a
      (fun l m => (t l.1)⁻¹ * (t m.1)⁻¹ * g l m)
      (fun i β y => (∏ j, t (β j)) * K i β y) α x =
      (∏ j, t (α j)) * jetKernelOneStepContraction a g K α x := by
  unfold jetKernelOneStepContraction
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  have hp : jetKernelOneStepInputProduct a
      (fun i β y => (∏ j, t (β j)) * K i β y)
      (jetKernelOneStepOccurrences z α x) =
      (((∏ i : Fin q, t (z (Fin.castAdd q i)).1) *
        ∏ i : Fin q, t (z (Fin.natAdd q i)).1) * ∏ j, t (α j)) *
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) := by
    simp only [jetKernelOneStepInputProduct, Finset.prod_mul_distrib]
    rw [jetKernelOneStep_prod_occurrences a
      (fun j => t (jetKernelOneStepOccurrences z α x j).1)]
    simp only [jetKernelOneStepOccurrences, Fin.prod_univ_add,
      Fin.append_left, Fin.append_right]
  have hc := jetKernelOneStep_cumulant_row_column a heven
    (jetKernelOneStepCovariance g z)
    (fun i => (t (z (Fin.castAdd q i)).1)⁻¹)
    (fun j => (t (z (Fin.natAdd q j)).1)⁻¹)
  change _ = _ at hc
  change jetKernelOneStepInputProduct a _ _ *
    renormalizedVertexCumulant a
      (fun i j => (t (z (Fin.castAdd q i)).1)⁻¹ *
        (t (z (Fin.natAdd q j)).1)⁻¹ *
        jetKernelOneStepCovariance g z i j) = _
  rw [hp, hc]
  simp only [Finset.prod_inv_distrib]
  have hb : (∏ i : Fin q, t (z (Fin.castAdd q i)).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ht _)
  have hw : (∏ i : Fin q, t (z (Fin.natAdd q i)).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ht _)
  field_simp

/-- The actual jet powers transport through the normalized coefficient,
including its original factorial conversion and all Wick signs. -/
theorem jetKernelOneStepNormalizedContraction_jet_transport
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (s : ℝ) (hs : 0 < s) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepNormalizedContraction a
      (fun l m => ((s : ℂ) ^ l.1.2.order)⁻¹ *
        ((s : ℂ) ^ m.1.2.order)⁻¹ * g l m)
      (fun i β y => (s : ℂ) ^ jetWordOrder β * K i β y) α x =
      (s : ℂ) ^ jetWordOrder α * jetKernelOneStepNormalizedContraction a g K α x := by
  have ht : ∀ l : JetLeg, (s : ℂ) ^ l.2.order ≠ 0 := fun l =>
    pow_ne_zero _ (by exact_mod_cast hs.ne')
  unfold jetKernelOneStepNormalizedContraction
  change jetKernelOneStepDatumNormalization a * _ = _
  rw [show (fun i β y => (s : ℂ) ^ jetWordOrder β * K i β y) =
      (fun i β y => (∏ j, (s : ℂ) ^ (β j).2.order) * K i β y) from by
        funext i β y; simp only [Finset.prod_pow_eq_pow_sum, jetWordOrder]]
  rw [jetKernelOneStepContraction_row_transport a heven g K
    (fun l => (s : ℂ) ^ l.2.order) ht α x]
  simp only [Finset.prod_pow_eq_pow_sum, jetWordOrder]
  ring

end TiltedIsing.Impl.RG
