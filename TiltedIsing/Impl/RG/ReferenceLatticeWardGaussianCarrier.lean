-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianExponential
public import TiltedIsing.Impl.RG.ReferenceLatticeWardAuxiliarySource
import TiltedIsing.Impl.RG.TruncatedExpectationGaussianExternal
import Mathlib.Tactic

/-! # Ordinary Gaussian integral of the finite Ward generating functional -/

public section

open MeasureTheory TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The finite Grassmann auxiliary insertion at a sample of the two real Gaussian families. -/
@[expose] noncomputable def referenceLatticeWardSampleInsertion (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (s : (ℤ × ℤ) → ℝ) (α : ℂ) (x : ReferenceLatticeWardGaussianCoordinate D → ℝ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ∑ i, (x i : ℂ) • bilinearForm _ (referenceLatticeWardAuxiliaryMatrix D V s α i)

private theorem referenceLattice_integral_gaussian_bilinearSource
    {ι : Type*} [Fintype ι] {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (hK : K.det ≠ 0)
    (M : ι → Matrix (Fin d) (Fin d) ℂ) (S : Algebra d)
    (hS₁ : GrassmannEven S) (hS₂ : grassmannScalarPart d S = 0) :
    let a (i : ι) : Algebra.even d := ⟨bilinearForm d (M i), bilinearForm_even (M i)⟩
    let f := fun x : ι → ℝ => gaussianExpectation K hK
      (IsNilpotent.exp ((∑ i, (x i : ℂ) • bilinearForm d (M i)) + S))
    Integrable f (referenceLatticeWardGaussianMeasure ι) ∧
      (∫ x, f x ∂referenceLatticeWardGaussianMeasure ι) =
        gaussianExpectation K hK
          ((↑(∏ i, ∑ k ∈ Finset.range (d + 1),
            referenceDensityGaussianMomentWeight k • a i ^ (2 * k)) : Algebra d) *
            IsNilpotent.exp S) := by
  classical
  intro a f
  let G := gaussianExpectationLinearMap K hK
  let L : Algebra.even d →ₗ[ℂ] ℂ :=
    G.comp ((LinearMap.mulRight ℂ (IsNilpotent.exp S)).comp (Algebra.even d).val.toLinearMap)
  have ha (i : ι) : a i ^ (2 * (d + 1)) = 0 := by
    apply Subtype.ext
    change (bilinearForm d (M i)) ^ (2 * (d + 1)) = 0
    exact pow_eq_zero_of_le (by omega) (bilinearForm_pow_eq_zero (M i))
  have hcompare (x : ι → ℝ) : L (IsNilpotent.exp (∑ i, (x i : ℂ) • a i)) = f x := by
    let X : Algebra.even d := ∑ i, (x i : ℂ) • a i
    let Y : Algebra d := ∑ i, (x i : ℂ) • bilinearForm d (M i)
    have hX : (Algebra.even d).val X = Y := by
      change (Algebra.even d).val (∑ i, (x i : ℂ) • a i) = _
      simp only [map_sum, map_smul]
      rfl
    have hnil : IsNilpotent X := isNilpotent_sum fun i _ =>
      IsNilpotent.smul ⟨_, ha i⟩ _
    have hnilS := grassmannEven_zeroScalar_isNilpotent S hS₁ hS₂
    have hcomm : Commute Y S := by
      rw [← hX]
      exact GrassmannEven.commute X.property S
    change G ((Algebra.even d).val (IsNilpotent.exp X) * IsNilpotent.exp S) =
      gaussianExpectation K hK (IsNilpotent.exp (Y + S))
    rw [hnil.map_exp (Algebra.even d).val, hX,
      ← IsNilpotent.exp_add_of_commute hcomm (hX ▸ hnil.map (Algebra.even d).val) hnilS]
    exact gaussianExpectationLinearMap_apply _ _ _
  have hf : (fun x => L (IsNilpotent.exp (∑ i, (x i : ℂ) • a i))) = f := funext hcompare
  have h := referenceLatticeWardGaussian_integral_exp L a (d + 1) ha
  dsimp only at h
  have hInt := congrArg (fun u => ∫ x, u x ∂referenceLatticeWardGaussianMeasure ι) hf
  refine ⟨hf ▸ h.1, hInt.symm.trans (h.2.trans ?_)⟩
  exact gaussianExpectationLinearMap_apply _ _ _

/-- The actual oriented carrier partition is the ordinary finite Gaussian average of the
free Grassmann generating functional with the auxiliary source added. -/
theorem referenceLatticeCarrierPartition_eq_integral_auxiliarySource
    (D : ReferenceLatticeCarrierDatum) (V : ℝ) (hV : 0 ≤ V) (hDV : D.volume = (V : ℂ))
    (s : (ℤ × ℤ) → ℝ) (hs : ∀ p, 0 ≤ s p) (α : ℂ) (J : ReferenceDensityTorusSource) :
    let f := fun x : ReferenceLatticeWardGaussianCoordinate D → ℝ =>
      gaussianExpectation (referenceLatticeCarrierFullKernel D)
        (referenceLatticeCarrierFullKernelDet_ne_zero D)
        (IsNilpotent.exp (referenceLatticeWardSampleInsertion D V s α x +
          referenceLatticeCarrierSourceInsertion D J))
    Integrable f (referenceLatticeWardGaussianMeasure _) ∧
      referenceLatticeCarrierPartition D (α ^ 2) (fun p => (s p : ℂ)) J =
        ∫ x, f x ∂referenceLatticeWardGaussianMeasure _ := by
  intro f
  let S := referenceLatticeCarrierSourceInsertion D J
  let I := referenceLatticeCarrierInteraction D (α ^ 2) (fun p => (s p : ℂ))
  let M := referenceLatticeWardAuxiliaryMatrix D V s α
  let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
  let a (i : ReferenceLatticeWardGaussianCoordinate D) : Algebra.even d :=
    ⟨bilinearForm d (M i), bilinearForm_even (M i)⟩
  let G := gaussianExpectation (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
  have hS := referenceLatticeCarrierSourceInsertion_even_zeroScalar D J
  have h := referenceLattice_integral_gaussian_bilinearSource (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D) M S hS.1 hS.2
  change Integrable f _ ∧ (∫ x, f x ∂referenceLatticeWardGaussianMeasure _) =
    G ((↑(∏ i, ∑ k ∈ Finset.range (d + 1),
        referenceDensityGaussianMomentWeight k • a i ^ (2 * k)) : Algebra d) * IsNilpotent.exp S) at h
  refine ⟨h.1, ?_⟩
  rw [h.2, ← referenceLatticeWardAuxiliarySource_moment_eq_prod D V s α (d + 1) a (fun _ => rfl),
    referenceLatticeWardAuxiliarySource_moment_eq_exp D V hV hDV s hs,
    referenceLatticeCarrierPartition, grassmannExp_eq_nilpotent_exp]
  change G (IsNilpotent.exp (I + S)) = G (IsNilpotent.exp I * IsNilpotent.exp S)
  have hI := referenceLatticeCarrierInteraction_even_zeroScalar D (α ^ 2) (fun p => (s p : ℂ))
  rw [IsNilpotent.exp_add_of_commute (hI.1.commute S)
    (grassmannEven_zeroScalar_isNilpotent _ hI.1 hI.2)
    (grassmannEven_zeroScalar_isNilpotent S hS.1 hS.2)]

end TiltedIsing.Impl.RG
