-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
public import TiltedIsing.Impl.RG.FirstStepFamilyVectors
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization

/-! # Identifying the planar window with the moving first-step family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The Fourier multiplier supplied by the moving first integration
determines its signed planar external kernel at exactly the selected
torus cutoff, including the factor of two in the radius.
The cutoff's support condition justifies periodization
(Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingFamily_externalKernel_eq_of_multiplier
    {ι : Type*} {C : FirstStepFamilyConstants} (F : FirstStepFamilyData ι C) (member : ι)
    (D : TorusFirstStepCutoff)
    (hm : ∀ k, F.externalMultiplier member k = firstStepFamilyPeriodicExternal
      D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) k) (x : ℤ × ℤ) :
    F.externalKernel member x =
      firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0 x := by
  rw [F.external_fourier, firstStepFamily_periodicExternal_fourier _ D.profile.support
    (mul_pos two_pos D.cutoff.d.property) D.externalSupportInsideFourierBoundary]
  simp only [Fin.val_zero, pow_zero, one_mul]
  exact congrArg (fun f => normalizedFourierInverse f x) (funext hm)

/-- At the same weight, scale and multiplier, the planar window
vector that appears in the signed lifted summand is the actual
moving-family vector. This retains the selected black stencil
on each translated patch (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingFamily_convolutionVector_eq_of_multiplier
    {V ι : Type*} [Fintype V] {n t : V → ℕ} {d : ℕ} {C : FirstStepFamilyConstants}
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (F : FirstStepFamilyData ι C) (member : ι) (D : TorusFirstStepCutoff)
    (hw : F.weights = D.cutoff.weights) (hd : C.scale = D.cutoff.d.1)
    (hm : ∀ k, F.externalMultiplier member k = firstStepFamilyPeriodicExternal
      D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) k)
    (c : ℝ) (site : Fin d → ℤ × ℤ) (l : FirstTreePatchLabel n) :
    firstStepFamilyPatchConvolutionVector S F member c site l =
      firstTreePatchConvolutionVector S D.cutoff D.profile.toFun D.cutoff.d.1 c site l := by
  have he := funext (lastMode_movingFamily_externalKernel_eq_of_multiplier F member D hm)
  simp only [firstStepFamilyPatchConvolutionVector, firstTreePatchConvolutionVector,
    he, hw, hd, firstStepFamilyBlackKernel, firstBalanceBlackKernel]

end TiltedIsing.Impl.Transfer
