-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceBaseFieldCovariance
public import TiltedIsing.Impl.Transfer.InterfaceHorizontalFaceEvent
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTransportSlopes

/-! # The anchor of the origin and the Palm history in the plane coordinates

Lemma 6.15 [`lem:physical-reconstruction`] (the decoding is translation
covariant and rooted by `phi(0) = 0`), Proposition 6.19 [`prop:physical-interface-law`] (the face-rooted history) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
(the proof of Theorem 6.3 [`thm:interface-gff-complete`]).  The face-rooted history `interfacePalmHistory (M, X)` of a pair is the
unrooted reading translated by the anchor `a` with `H_M(a, a) = a`
(`interfacePalmHistory_eq_translate`).  This file converts the anchor condition
`H_M(a,a) = a`, stated with the volume-window lift `H_M = diagonalTilingVolumeLift`, into the plane
coordinates in which the decoder of the joint-limit carrier works.  On the horizontal-face event, the
torus tiling read in the plane has orientation `2` at the black triangle over the origin; then

* `a = kk + 1` where `kk` is the root shift of the volume lift (`interfaceAnchor_of_root`), so
  `columnHeight phi_M (a, a) = a` for the reference surface `phi_M` of `M`
  (`interfaceReferenceColumnHeight_anchor`);
* the reference component of the face-rooted history is the plane matching surface translated by
  `(1,1,1)`: `c |-> matchingSurface P (c + (1,1,1))` (`interfacePalmHistory_reference_eq`), whose column
  heights are the Palm reference heights `physicalPalmReferenceHeight` of the plane matching.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The column height of the occupied-cube spin field of a height function is the height. -/
theorem interfaceColumnHeight_sosSpin (h : ℤ × ℤ → ℤ) (x : ℤ × ℤ) :
    TiltedIsing.columnHeight (sosSpin h) x = h x := by
  rw [← charge_column_eq_columnHeight]
  change charge (fun j : ℤ => decide (j < h x)) = h x
  exact charge_graphColumn _

/-- The reference surface of a physical tiling is the cube translate by the root shift of the
matching surface of the matching read in the plane (`diagonalTilingVolumeLift_rootingT1`). -/
theorem interfaceReferenceSurface_eq_matchingSurface (N : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    (interfaceReferenceSurface N).1 = physicalInterfaceCubeTranslate
      (diagonalTilingRootShift n Θ₁ Θ₂ N.1 N.2, diagonalTilingRootShift n Θ₁ Θ₂ N.1 N.2,
        diagonalTilingRootShift n Θ₁ Θ₂ N.1 N.2)
      (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ N.1)) :=
  (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ N.1 N.2).2

/-- The volume-window lift is the translated height of the plane matching surface:
`sosSpin H_M = tau_{(kk,kk,kk)} (matchingSurface P)` and `matchingSurface P` is a graph. -/
theorem interfaceVolumeLift_columnHeight (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (z : ℤ × ℤ) :
    TiltedIsing.columnHeight (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) z =
      diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
        (z.1 + diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
          z.2 + diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2) -
        diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 := by
  set kk := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 with hkk
  set H := diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 with hH
  set P := physicalMatchingEquiv n Θ₁ Θ₂ M.1 with hP
  have hspin : sosSpin H = physicalInterfaceCubeTranslate (kk, kk, kk) (matchingSurface P) :=
    diagonalTilingVolumeLift_sosSpin n Θ₁ Θ₂ M
  let h' : ℤ × ℤ → ℤ := fun x => H (x.1 + kk, x.2 + kk) - kk
  have hsurf : matchingSurface P = sosSpin h' := by
    funext c
    have := congrFun hspin (c + (kk, kk, kk))
    simp only [physicalInterfaceCubeTranslate, add_sub_cancel_right] at this
    rw [← this]
    simp only [sosSpin, h', Prod.fst_add, Prod.snd_add]
    apply Bool.decide_congr
    omega
  rw [hsurf, interfaceColumnHeight_sosSpin]

/-- The matching surface of the plane matching of a physical tiling is a graph. -/
theorem interfaceMatchingSurface_isGraph (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    IsGraphConfiguration (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) := by
  set kk := diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 with hkk
  set H := diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 with hH
  set P := physicalMatchingEquiv n Θ₁ Θ₂ M.1 with hP
  have hspin : sosSpin H = physicalInterfaceCubeTranslate (kk, kk, kk) (matchingSurface P) :=
    diagonalTilingVolumeLift_sosSpin n Θ₁ Θ₂ M
  let h' : ℤ × ℤ → ℤ := fun x => H (x.1 + kk, x.2 + kk) - kk
  have hsurf : matchingSurface P = sosSpin h' := by
    funext c
    have := congrFun hspin (c + (kk, kk, kk))
    simp only [physicalInterfaceCubeTranslate, add_sub_cancel_right] at this
    rw [← this]
    simp only [sosSpin, h', Prod.fst_add, Prod.snd_add]
    apply Bool.decide_congr
    omega
  rw [hsurf]
  exact sosSpin_isGraph h'

/-- **The anchor of the origin** (item (4) of the decoder): if the matching of `M`, read in the plane,
has orientation `2` at the black triangle over the origin (the horizontal-face event
`interfaceJointHorizontalFace`), then `a = kk + 1` satisfies `H_M(a, a) = a`, where `kk` is the root
shift of the volume lift `H_M`. -/
theorem interfaceAnchor_of_root (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2) :
    diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2
        (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1, diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1) =
      diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1 := by
  have hgraph := interfaceMatchingSurface_isGraph M
  have hanch := physicalHorizontalAnchor_root
    (toPlaneMatching (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) hgraph hroot
  have h1 := congrArg Prod.fst hanch
  have hcol := interfaceVolumeLift_columnHeight M (1, 1)
  change 1 - TiltedIsing.columnHeight (matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M.1))
    (1, 1) = 0 at h1
  rw [hcol] at h1
  have e : ((1 : ℤ) + diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2,
      (1 : ℤ) + diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2) =
      (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1, diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1) := by
    ext <;> simp [add_comm]
  simp only [e] at h1
  omega

/-- The column height of the reference surface of `M` at the anchor column `(a, a)`, `a = kk + 1`,
equals `a`: the converted form of the anchor condition `H_M(a,a) = a`
(`columnHeight phi_M (a, a) = a`), for a tiling whose plane matching has orientation `2` at the
origin. -/
theorem interfaceReferenceColumnHeight_anchor (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2) :
    TiltedIsing.columnHeight (interfaceReferenceSurface M).1
        (diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1, diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1) =
      diagonalTilingRootShift n Θ₁ Θ₂ M.1 M.2 + 1 := by
  have hocc : (interfaceReferenceSurface M).1 =
      occupiedCubeConfiguration (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2) :=
    diagonalTilingVolumeLift_rootingT1Config_occupied n Θ₁ Θ₂ M.1 M.2
  rw [hocc]
  exact (interfaceColumnHeight_sosSpin _ _).trans (interfaceAnchor_of_root M hroot)

/-- The face-rooted history of a pair whose tiling has the horizontal face over the origin is the
unrooted reading translated by `-(kk+1)(1,1,1)`. -/
theorem interfacePalmHistory_eq_of_root
    (p : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M)
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ p.1.1).val (blackVertex 0) = 2) :
    interfacePalmHistory p = interfaceHistoryTranslateCube
      (-(diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1),
        -(diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1),
        -(diagonalTilingRootShift n Θ₁ Θ₂ p.1.1 p.1.2 + 1)) (interfaceHistoryRead p.2) :=
  interfacePalmHistory_eq_translate p _ (interfaceAnchor_of_root p.1 hroot)

/-- **The reference component of the face-rooted history in plane coordinates**: for a pair whose
plane matching `P` has orientation `2` over the origin, the reference field of
`interfacePalmHistory` is `c |-> matchingSurface P (c + (1,1,1))`, the field whose column heights are
the Palm reference heights `physicalPalmReferenceHeight` (`PhysicalReconstructionTransportSlopes`). -/
theorem interfacePalmHistory_reference_eq
    (p : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M)
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ p.1.1).val (blackVertex 0) = 2) (c : Cube) :
    (interfacePalmHistory p).reference c =
      matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ p.1.1) (c + (1, 1, 1)) := by
  rw [interfacePalmHistory_eq_of_root p hroot]
  change (interfaceReferenceSurface p.1).1 _ = _
  rw [interfaceReferenceSurface_eq_matchingSurface]
  simp only [physicalInterfaceCubeTranslate]
  congr 1
  ext <;> simp [Prod.sub_def, Prod.add_def] <;> ring

/-! ## Statement

Source: Lemma 6.15 [`lem:physical-reconstruction`]; Proposition 6.19 [`prop:physical-interface-law`].
Lean: `interfaceAnchor_of_root`, `interfaceReferenceColumnHeight_anchor`,
`interfacePalmHistory_eq_of_root`, `interfacePalmHistory_reference_eq`.  Quantifiers: all of
`n Θ₁ Θ₂`, the tiling `M` (resp. the pair `p`) free; no perturbation, no `β`.  Premise: the single
hypothesis that the plane matching of `M` has orientation `2` at the black triangle over the origin,
which is the horizontal-face event itself (`interfaceJointHorizontalFace_iff_event`).  Constants: none.
`interfacePalmHistory_reference_eq` identifies the reference component of the face-rooted history
with the explicit plane field `matchingSurface P (. + (1,1,1))`. -/

end

end TiltedIsing.Impl.Transfer

end
