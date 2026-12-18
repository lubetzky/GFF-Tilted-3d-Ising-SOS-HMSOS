-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPositiveField
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe

/-! # The finite UV weight already lies in the retained field algebra -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

private theorem restrictModes_apply_gen (b c L : ℝ) (i : Fin (4 * irDim b L)) :
    gmt20NativeRestrictModes b c L (gen i) =
      ExteriorAlgebra.ι ℂ (nativeUVRestrictGen b c L (Pi.single i 1)) := by
  change ExteriorAlgebra.map (nativeUVRestrictGen b c L)
    (ExteriorAlgebra.ι ℂ (Pi.single i 1)) = _
  rw [ExteriorAlgebra.map_apply_ι]

/-- Restricting an already restricted exterior polynomial to the same period and
radius fixes its retained field generators. -/
theorem gmt20NativeRestrictModes_self_comp (b c L : ℝ) :
    (gmt20NativeRestrictModes c c L).comp (gmt20NativeRestrictModes b c L) =
      gmt20NativeRestrictModes b c L := by
  classical
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (4 * irDim b L))).ext
  intro i
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
  change gmt20NativeRestrictModes c c L (gmt20NativeRestrictModes b c L (gen i)) =
    gmt20NativeRestrictModes b c L (gen i)
  obtain ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩ := gen_cases i
  · obtain ⟨v, rfl⟩ := (irEquiv b L).surjective a
    rw [restrictModes_apply_gen, nativeUVRestrictGen_phi]
    by_cases hv : v.1.val ∈ irModes c L
    · rw [dite_eq_left hv]
      change gmt20NativeRestrictModes c c L
        (gen (phiIdx (irEquiv c L (⟨v.1.val, hv⟩, v.2)) p)) = _
      rw [restrictModes_apply_gen, nativeUVRestrictGen_phi, dite_eq_left hv]
    · rw [dite_eq_right hv, map_zero, map_zero]
  · rw [restrictModes_apply_gen, nativeUVRestrictGen, single_eq_basisFun,
      Module.Basis.constr_basis, dite_eq_right]
    · rw [map_zero, map_zero]
    · change ¬ 2 * irDim b L + 2 * a.val + (if p then 1 else 0) < 2 * irDim b L
      omega

/-- The additional scale-zero projection in the dictionary fixes the actual
finite-cutoff sourced weight used. -/
theorem gmt20SignedUVWeight_restrict_self
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (g : ℂ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (L : ℝ) (N : ℤ) (t : Fin m → ℂ) :
    gmt20NativeRestrictModes c c L (gmt20SignedUVWeight P χ c v g J L N t) =
      gmt20SignedUVWeight P χ c v g J L N t := by
  unfold gmt20SignedUVWeight
  rw [← AlgHom.comp_apply, gmt20NativeRestrictModes_self_comp]

end TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The dictionary's projected positive-degree coordinate is the actual 
normalized-log coordinate for every nonempty tested word. -/
theorem packet9UVPositiveField_projectedCoord_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (L : ℝ) (N : ℤ) (t : Fin m → ℂ)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S ≠ ∅) :
    let c := packet7InitialRadius D
    let W := gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile c
      packet7Gaussian g J L N t
    coordV2 S (gmt20NativeRestrictModes c c L W) = (basis _).repr (logNormalized W) S := by
  dsimp only
  rw [gmt20SignedUVWeight_restrict_self, coordV2, ite_eq_right hS]

end TiltedIsing.Impl.RG.Weak51
