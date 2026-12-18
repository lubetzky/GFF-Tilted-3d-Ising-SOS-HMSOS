-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
public import TiltedIsing.Impl.Reference.GMT20UVVertexComparison
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge

/-! # All-fast extraction for the C.3 scalar shell -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- Extracting the scalar from the split cumulant puts every field of
each occupied vertex into the fast block, in its original word order.
The covariance and the vertex labels are those of the finite shell. -/
theorem packet7C3WardVacuumCumulant_eq_allFast
    {m : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Fin m → ℂ) (W : V → Alg m) :
    ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (W i)))) =
      ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant (d := 0) (Matrix.diagonal C)
          (fun i => ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace 0))
            (gmt20NativeUVBareColourMap m (W i)))) := by
  let Z : GeneratorSpace m →ₗ[ℂ] GeneratorSpace 0 := 0
  let P := (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap Z
  have hgen : P.comp ((xiGen.prod phiGen).comp shiftGen) =
      (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace 0)).comp (xiGen.comp shiftGen) := by
    apply LinearMap.ext
    intro v
    simp [P, Z]
  have hword (i : V) :
      ExteriorAlgebra.map P (splitAlg (substitute (W i))) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace 0))
          (gmt20NativeUVBareColourMap m (W i)) := by
    simp only [splitAlg, substitute, gmt20NativeUVBareColourMap, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hgen]
  rw [← funext hword, gaussianCovarianceJointCumulant_map_external (Matrix.diagonal C) Z]
  have haug : (ExteriorAlgebra.algebraMapInv : Algebra 0 →ₐ[ℂ] ℂ).comp (ExteriorAlgebra.map Z) =
      (ExteriorAlgebra.algebraMapInv : Algebra m →ₐ[ℂ] ℂ) := by
    ext v
    simp [ExteriorAlgebra.algebraMapInv]
  exact (congrArg (fun f : Algebra m →ₐ[ℂ] ℂ => f _) haug).symm

/-- The all-fast component of an actual retained position probe keeps
its inverse field factor, Fourier phase and chirality mask. -/
theorem packet7C3WardRetainedPositionProbe_allFast
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) :
    xiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β x)) =
      ∑ j : IRPair c L,
        (if decide (j.2 = 1) = β.1 then
          ((T : ℂ)^2)⁻¹ * Complex.exp
            (referenceDensityTorusRawFourierPhase T j.1.val (if β.2 then x else -x))
          else 0) •
        ((if β.2 then -a⁻¹ else a⁻¹) •
          (if β.2 then blackVector (irEquiv c L j) else whiteVector (irEquiv c L j))) := by
  unfold packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg Prod.fst (split_shift_phiIdx (irEquiv c L j) (!β.2))
  change xiGen (shiftGen (Pi.single (phiIdx (irEquiv c L j) (!β.2)) 1)) =
    (if !β.2 then whiteVector (irEquiv c L j) else blackVector (irEquiv c L j)) at h
  rw [h]
  cases β.2 <;> rfl

end TiltedIsing.Impl.Reference
