-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import all TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import all TiltedIsing.Impl.RG.ReferenceUVGaussianParity
import TiltedIsing.Impl.RG.ReferenceUVPartitionDerivatives
import TiltedIsing.Impl.RG.ReferenceUVFormalTraceProductCoefficients
import Mathlib.Tactic

/-! # Mixed insertion in the retained Gaussian log -/

public section

open MvPowerSeries

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open Grassmann TiltedIsing.Impl.Reference.Packet7R1

/-- Differentiating in a product insertion splits into the connected
mixed derivative and the product of the two separate log derivatives.
The integration retains the full exterior algebra of the probes. -/
theorem wardGaussianLog_pderiv_productSlot
    {m n : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (X : V → GaussianExternalAlgebra m n) (hX : ∀ i, parityMap _ (X i) = X i)
    (g p q : V) (hproduct : X g = X p * X q) :
    let W := referenceUV_formalSourceLog (referenceUV_gaussianPartitionSeries C X hX)
    pderiv g W = pderiv p (pderiv q W) + pderiv p W * pderiv q W := by
  classical
  intro W
  let i : Fin (2*m) ⊕ Fin (2*n) ≃ Fin (2*(m+n)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 2 m n).symm)
  let e : (GeneratorSpace m × GeneratorSpace n) ≃ₗ[ℂ] GeneratorSpace (m+n) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (2*m)) (Fin (2*n)) ℂ ℂ).symm.trans
      (LinearEquiv.piCongrLeft ℂ (fun _ => ℂ) i)
  let f := ExteriorAlgebra.map e.toLinearMap
  let v := ExteriorAlgebra.map e.symm.toLinearMap
  have hvf (T : GaussianExternalAlgebra m n) : v (f T) = T := by
    change (v.comp f) T = T
    have hid : v.comp f = AlgHom.id ℂ _ := by
      refine ExteriorAlgebra.hom_ext (LinearMap.ext fun u => ?_)
      simp [f, v]
    rw [hid]
    rfl
  have hE (a : Algebra.even (m+n)) : GrassmannEven (externalCovarianceFunctional C (v a.val)) := by
    apply externalCovarianceFunctional_even
    rw [show parityMap _ (v a.val) = v (parityMap _ a.val) from parityMap_exteriorMap _ _,
      (grassmannEven_iff_parityMap _).mp a.property]
  let E : Algebra.even (m+n) →ₗ[ℂ] Algebra.even n :=
    { toFun := fun a => ⟨externalCovarianceFunctional C (v a.val), hE a⟩
      map_add' := fun a b => Subtype.ext (by simp only [Subalgebra.coe_add, map_add])
      map_smul' := fun c a => Subtype.ext (by simp only [Subalgebra.coe_smul, map_smul, RingHom.id_apply]) }
  let A (k : V) : Algebra.even (m+n) := ⟨f (X k),
    (grassmannEven_iff_parityMap _).mpr ((parityMap_exteriorMap e.toLinearMap _).trans (congrArg f (hX k)))⟩
  let Z₀ := referenceUV_gaussianPartitionSeries C X hX
  have hpartEq : Z₀ = referenceUV_exponentialPartition E A := by
    ext a : 1
    apply Subtype.ext
    let B (k : V) := (((a k).factorial : ℂ)⁻¹) • A k ^ (a k)
    change externalCovarianceFunctional C (((a.support.sort (· ≤ ·)).map
      (fun k => ((a k).factorial : ℂ)⁻¹ • X k ^ (a k))).prod) =
        externalCovarianceFunctional C (v ((∏ k, B k : Algebra.even (m+n)) : Algebra (m+n)))
    have hB (k : V) : ((a k).factorial : ℂ)⁻¹ • X k ^ (a k) =
        (v.comp (Algebra.even (m+n)).val) (B k) := by
      simp only [B, map_smul, map_pow, AlgHom.comp_apply, Subalgebra.val_apply, A, hvf]
    simp only [hB]
    rw [show (fun k => (v.comp (Algebra.even (m+n)).val) (B k)) =
      (v.comp (Algebra.even (m+n)).val) ∘ B from rfl, ← List.map_map, ← map_list_prod]
    change (externalCovarianceFunctional C ∘ (v.comp (Algebra.even (m+n)).val))
      (((a.support.sort (· ≤ ·)).map B).prod) =
      (externalCovarianceFunctional C ∘ (v.comp (Algebra.even (m+n)).val)) (∏ k, B k)
    apply congrArg (externalCovarianceFunctional C ∘ (v.comp (Algebra.even (m+n)).val))
    rw [← List.prod_toFinset B (a.support.sort_nodup (· ≤ ·)), Finset.sort_toFinset]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro k _ hk
    simp [B, Finsupp.notMem_support_iff.mp hk]
  have hconst : Z₀.constantCoeff = 1 := gaussianPartition_constantCoeff C X hX
  obtain ⟨Z, hZ⟩ := isUnit_iff_constantCoeff.mpr (hconst.symm ▸ isUnit_one)
  have hprod : A g = ∑ _i ∈ ({()} : Finset Unit), (1 : ℂ) • (A p * A q) := by
    apply Subtype.ext
    simp only [Finset.sum_singleton, one_smul, Subalgebra.coe_mul, A, hproduct, map_mul]
  have hpart := referenceUV_exponentialPartition_interactionDerivative E A g
    ({()} : Finset Unit) (fun _ => p) (fun _ => q) (fun _ => 1) hprod
  rw [← hpartEq] at hpart
  have hder (k : V) : pderiv k W = referenceUV_logDerivative Z k := by
    change pderiv k (referenceUV_formalSourceLog Z₀) = _
    rw [← hZ]
    exact referenceUV_pderiv_formalSourceLog Z (hZ.symm ▸ hconst) k
  rw [hder g, hder q, hder p, ← referenceUV_mixed_logDerivative, referenceUV_logDerivative, hZ]
  simpa only [Finset.sum_singleton, one_smul] using
    congrArg (fun F => (↑Z⁻¹ : MvPowerSeries V (Algebra.even n)) * F) hpart

end TiltedIsing.Impl.RG.Weak51.WardMerger
