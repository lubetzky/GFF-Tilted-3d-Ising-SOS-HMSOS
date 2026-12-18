-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularLogPolarization
public import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # Reindexed even source carrier for native two-mark cumulants -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MvPowerSeries TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Reindex the generators of the native two-block carrier as the
generators of the Grassmann carrier with twice as many pairs. -/
@[expose] noncomputable def nativeReceivingTwoBlockGeneratorEquiv (m : ℕ) :
    GeneratorSpace (2*m) ≃ₗ[ℂ] TwoBlock.Gen m where
  toFun f i := f (Fin.cast (by omega) i)
  invFun f i := f (Fin.cast (by omega) i)
  left_inv f := by
    funext i
    congr 1
  right_inv f := by
    funext i
    congr 1
  map_add' f g := by
    funext i
    rfl
  map_smul' c f := by
    funext i
    rfl

/-- The generator reindexing induces an equivalence of the two finite
exterior algebras. -/
@[expose] noncomputable def nativeReceivingTwoBlockSourceEquiv (m : ℕ) :
    Grassmann.Algebra (2*m) ≃ₐ[ℂ] TwoBlock.Alg m where
  toFun := ExteriorAlgebra.map (nativeReceivingTwoBlockGeneratorEquiv m).toLinearMap
  invFun := ExteriorAlgebra.map (nativeReceivingTwoBlockGeneratorEquiv m).symm.toLinearMap
  left_inv := by
    intro x
    have h : (nativeReceivingTwoBlockGeneratorEquiv m).symm.toLinearMap.comp
        (nativeReceivingTwoBlockGeneratorEquiv m).toLinearMap = LinearMap.id := by
      ext i
      simp [nativeReceivingTwoBlockGeneratorEquiv]
    change ((ExteriorAlgebra.map (nativeReceivingTwoBlockGeneratorEquiv m).symm.toLinearMap).comp
      (ExteriorAlgebra.map (nativeReceivingTwoBlockGeneratorEquiv m).toLinearMap)) x = x
    rw [ExteriorAlgebra.map_comp_map, h, ExteriorAlgebra.map_id, AlgHom.id_apply]
  right_inv := by
    intro x
    have h : (nativeReceivingTwoBlockGeneratorEquiv m).toLinearMap.comp
        (nativeReceivingTwoBlockGeneratorEquiv m).symm.toLinearMap = LinearMap.id := by
      ext i
      simp [nativeReceivingTwoBlockGeneratorEquiv]
    change ((ExteriorAlgebra.map (nativeReceivingTwoBlockGeneratorEquiv m).toLinearMap).comp
      (ExteriorAlgebra.map (nativeReceivingTwoBlockGeneratorEquiv m).symm.toLinearMap)) x = x
    rw [ExteriorAlgebra.map_comp_map, h, ExteriorAlgebra.map_id, AlgHom.id_apply]
  map_mul' := by intros; simp
  map_add' := by intros; simp
  commutes' := by intro c; simp

/-- Restrict the actual two-block Gaussian split to its even source
carrier, transporting through the generator reindexing. -/
@[expose] noncomputable def nativeReceivingTwoBlockEvenSplitReindexed (m : ℕ) :
    Grassmann.Algebra.even (2*m) →ₐ[ℂ] GaussianExternalAlgebra m m :=
  TwoBlock.splitAlg.comp ((nativeReceivingTwoBlockSourceEquiv m).toAlgHom.comp
    (Grassmann.Algebra.even (2*m)).val)

/-- The reindexed split of an even native word is parity fixed. -/
theorem nativeReceivingTwoBlockEvenSplitReindexed_even (m : ℕ)
    (x : Grassmann.Algebra.even (2*m)) :
    parityMap _ (nativeReceivingTwoBlockEvenSplitReindexed m x) =
      nativeReceivingTwoBlockEvenSplitReindexed m x := by
  have hequiv (y : Grassmann.Algebra (2*m)) :
      parityMap (TwoBlock.Gen m) (nativeReceivingTwoBlockSourceEquiv m y) =
        nativeReceivingTwoBlockSourceEquiv m (parityMap (GeneratorSpace (2*m)) y) := by
    change parityMap _ (ExteriorAlgebra.map
      (nativeReceivingTwoBlockGeneratorEquiv m).toLinearMap y) = _
    exact parityMap_exteriorMap _ _
  change parityMap _ (TwoBlock.splitAlg (nativeReceivingTwoBlockSourceEquiv m x)) =
    TwoBlock.splitAlg (nativeReceivingTwoBlockSourceEquiv m x)
  unfold TwoBlock.splitAlg
  rw [parityMap_exteriorMap, hequiv]
  have hx : parityMap (GeneratorSpace (2*m)) (x : Grassmann.Algebra (2*m)) = x :=
    (grassmannEven_iff_parityMap _).mp x.property
  rw [hx]

/-- The two-mark source-log coefficient on the reindexed native carrier
is its signed Gaussian covariance cumulant with the ordinary source
repeated `r` times. -/
theorem nativeReceivingTwoMarkLogCoeff_eq_cumulant_reindexed
    (m r : ℕ) (G : Fin m → ℂ)
    (A : Option (Fin 2) → Grassmann.Algebra.even (2*m)) :
    let F : Grassmann.Algebra.even (2*m) →ₐ[ℂ] GaussianExternalAlgebra m m :=
      nativeReceivingTwoBlockEvenSplitReindexed m
    let hF := nativeReceivingTwoBlockEvenSplitReindexed_even m
    let C := Matrix.diagonal G
    let E := packet7C3EvenExpectation C F hF
    let Z := referenceUV_exponentialPartition E A
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) 1 + Finsupp.single (some 1) 1
    (coeff a (referenceUV_formalSourceLog Z)).val =
      (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
        (fun i : Fin (r+2) => F
          (Fin.addCases (fun _ : Fin r => A none) (fun k : Fin 2 => A (some k)) i)) := by
  classical
  intro F hF E Z a
  exact packet7C3_exponentialPartition_log_twoMarks_eq_cumulant
    (Matrix.diagonal G) F hF A r

end TiltedIsing.Impl.Reference.Packet7R1

end
