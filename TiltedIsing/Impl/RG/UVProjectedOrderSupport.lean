-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProjectedSeries
import all TiltedIsing.Impl.RG.UVPhysicalOddField
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import Mathlib.Tactic

/-! # Vanishing coordinates of the projected UV homogeneous orders -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters
open TiltedIsing.Impl.Reference.Packet7R1

private theorem phiProjection_restrictModes (b c L : ℝ) (Z : Alg (irDim b L)) :
    phiProjection (irDim c L) (gmt20NativeRestrictModes b c L Z) =
      gmt20NativeRestrictModes b c L Z := by
  classical
  let R := gmt20NativeRestrictModes b c L
  have h : (phiProjection (irDim c L)).comp R = R := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℂ (Fin (4 * irDim b L))).ext
    intro i
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
    change phiProjection (irDim c L) (R (gen i)) = R (gen i)
    obtain ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩ := gen_cases i
    · obtain ⟨j, rfl⟩ := (irEquiv b L).surjective a
      have hr : R (gen (phiIdx (irEquiv b L j) p)) =
          if hj : j.1.val ∈ irModes c L then gen
            (phiIdx (irEquiv c L (⟨j.1.val, hj⟩, j.2)) p) else 0 := by
        change ExteriorAlgebra.map (nativeUVRestrictGen b c L)
          (ExteriorAlgebra.ι ℂ (Pi.single (phiIdx (irEquiv b L j) p) 1)) = _
        rw [ExteriorAlgebra.map_apply_ι, nativeUVRestrictGen_phi]
        split <;> simp [gen]
      rw [hr]
      split_ifs with hj
      · unfold phiProjection
        rw [torus_gen]
        have hp : InPhiBlock (phiIdx (irEquiv c L (⟨j.1.val, hj⟩, j.2)) p) := by
          change (phiIdx _ _).val < 2 * irDim c L
          cases p <;> simp [phiIdx] <;> omega
        simp [hp]
      · simp
    · have hr : R (gen (xiIdx a p)) = 0 := by
        change ExteriorAlgebra.map (nativeUVRestrictGen b c L)
          (ExteriorAlgebra.ι ℂ (Pi.single (xiIdx a p) 1)) = _
        rw [ExteriorAlgebra.map_apply_ι, single_eq_basisFun, nativeUVRestrictGen,
          Module.Basis.constr_basis, dite_eq_right, map_zero]
        change ¬ 2 * irDim b L + 2 * a.val + (if p then 1 else 0) < 2 * irDim b L
        omega
      rw [hr, map_zero]
  exact DFunLike.congr_fun h Z

/-- At every cutoff and homogeneous order the retained logarithm
has no integrated fields and no odd exterior degree. -/
theorem packet9UV_projectedOrder_eq_zero_of_odd_or_outsidePhi
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) {m : ℕ}
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (z : ℂ × (Fin m → ℂ)) (l : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hS : Odd S.card ∨ ¬ ∀ i ∈ S, InPhiBlock i) :
    let P := packet7C3Parameters D
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    (basis _).coord S (gmt20NativeRestrictModes b c L
      (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)) l)) = 0 := by
  intro P b c
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let X := substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
    gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)
  let V := stepLogCoefficient C X l
  change (basis _).coord S (gmt20NativeRestrictModes b c L V) = 0
  rcases hS with hOdd | hPhi
  · have hX : parityMap _ X = X := by
      unfold X substitute
      rw [Packet7R1.parityMap_exteriorMap]
      unfold gmt20SignedUVSourceTerm
      simp only [map_add, map_sum, map_smul,
        parityMap_nativeUVVertex, packet9UVSourceInsertion_parity]
    apply coord_eq_zero_of_parity_of_odd hOdd
    unfold gmt20NativeRestrictModes
    rw [Packet7R1.parityMap_exteriorMap, parityMap_stepLogCoefficient C hX]
  · exact coord_eq_zero_of_phiProjection_fixed _ (phiProjection_restrictModes b c L V) S hPhi

end TiltedIsing.Impl.RG.Weak51
