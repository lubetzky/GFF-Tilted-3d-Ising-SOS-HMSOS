-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarBallReferenceAlignment
public import TiltedIsing.Impl.Interface.InterfaceReferenceCube

/-! # Reference cubes on a common rooted patch

The joint encoder uses the top occupied cube of each diagonal fibre
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The physical reference cube is given by the rooted matching height. -/
theorem interfaceReferenceCube_eq_rooted_matchingHeight
    {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b) (x : ℤ × ℤ) :
    referenceCube (interfaceReferenceSurface M).1 x =
      diagonalFibrePoint x (matchingHeight (physicalMatchingEquiv n a b M.1) x +
        diagonalTilingRootShift n a b M.1 M.2) := by
  let m := physicalMatchingEquiv n a b M.1
  let k := diagonalTilingRootShift n a b M.1 M.2
  have hM : (interfaceReferenceSurface M).1 = physicalHmsosCubeTranslate (k,k,k)
      (matchingSurface m) := (diagonalTilingVolumeLift_rootingT1 n a b M.1 M.2).2
  have hf (j : ℤ) : (interfaceReferenceSurface M).1 (diagonalFibrePoint x j) = true ↔
      j ≤ matchingHeight m x + k := by
    rw [hM]
    change matchingSurface m (diagonalFibrePoint x j - (k,k,k)) = true ↔ _
    have he : diagonalFibrePoint x j - (k,k,k) = matchingCube x (j-k) := by
      ext <;> simp [diagonalFibrePoint, matchingCube] <;> omega
    rw [he, matchingSurface_diagonal_ends]
    simp only [decide_eq_true_eq]
    omega
  have hs : referenceOccupiedParams (interfaceReferenceSurface M).1 x =
      Set.Iic (matchingHeight m x + k) := by
    ext j
    exact hf j
  unfold referenceCube referenceCubeParam
  rw [hs, csSup_Iic]

/-- Rooted patch agreement identifies the reference cube at every black site
in the connected patch. -/
theorem interfaceReferenceCube_eq_of_rooted_patch
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (N : RootingVolumeTorusTiling n' a' b')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected)
    (hchoice : ∀ v ∈ S, (physicalMatchingEquiv n a b M.1).val v =
      (physicalMatchingEquiv n' a' b' N.1).val v)
    (root : S)
    (hroot : matchingHeight (physicalMatchingEquiv n a b M.1) root.1.1 +
        diagonalTilingRootShift n a b M.1 M.2 =
      matchingHeight (physicalMatchingEquiv n' a' b' N.1) root.1.1 +
        diagonalTilingRootShift n' a' b' N.1 N.2)
    (x : ℤ × ℤ) (hx : blackVertex x ∈ S) :
    referenceCube (interfaceReferenceSurface M).1 x =
      referenceCube (interfaceReferenceSurface N).1 x := by
  rw [interfaceReferenceCube_eq_rooted_matchingHeight, interfaceReferenceCube_eq_rooted_matchingHeight]
  congr 1
  exact interfaceMatchingHeight_eq_on_patch_of_root _ _ S hS hchoice root _ _ hroot
    (blackVertex x) hx

/-- On a connected matching patch, the root-height difference translates the
second physical reference cube to the first at every black site. -/
theorem interfaceReferenceCube_eq_add_of_rooted_patch
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (N : RootingVolumeTorusTiling n' a' b')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected)
    (hchoice : ∀ v ∈ S, (physicalMatchingEquiv n a b M.1).val v =
      (physicalMatchingEquiv n' a' b' N.1).val v)
    (root : S) (J : ℤ)
    (hroot : matchingHeight (physicalMatchingEquiv n a b M.1) root.1.1 +
        diagonalTilingRootShift n a b M.1 M.2 =
      matchingHeight (physicalMatchingEquiv n' a' b' N.1) root.1.1 +
        (diagonalTilingRootShift n' a' b' N.1 N.2 + J))
    (x : ℤ × ℤ) (hx : blackVertex x ∈ S) :
    referenceCube (interfaceReferenceSurface M).1 x =
      referenceCube (interfaceReferenceSurface N).1 x + sosMixedLiftTranslation J := by
  have hh := interfaceMatchingHeight_eq_on_patch_of_root _ _ S hS hchoice root _ _ hroot
    (blackVertex x) hx
  simp only [blackVertex] at hh
  rw [interfaceReferenceCube_eq_rooted_matchingHeight, interfaceReferenceCube_eq_rooted_matchingHeight]
  rw [hh, ← add_assoc]
  simpa [sosMixedLiftTranslation, diagProj, ← Prod.zero_eq_mk] using
    diagonalFibrePoint_add_diagProj x (sosMixedLiftTranslation J)
      (matchingHeight (physicalMatchingEquiv n' a' b' N.1) x +
        diagonalTilingRootShift n' a' b' N.1 N.2)

end
end TiltedIsing.Impl.Interface
