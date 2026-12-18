-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceCouplingDiagonal

/-! # The horizontal-face event of the joint carrier is the horizontal-face event of the diagonal law

Proposition 6.19 [`prop:physical-interface-law`] (the rooted interface law). The joint carrier
(`Transfer/InterfaceJointCarrier.lean`) conditions on `interfaceJointHorizontalFace`, the event that
the reference lozenge anchored at the origin has orientation `2`; the sampling correspondence
(`Transfer/PhysicalInterfaceSamplingStationarity.lean`) conditions on
`physicalInterfaceDiagonalHorizontalFaceEvent`, the event that the diagonal orbit of the history
contains a face-rooted representative. This file proves that the two events coincide on the pairs
`(M, X)` (`interfaceJointHorizontalFace_iff_event`). The proof goes through the volume-window lift
`H_M` of the tiling: both events say that `H_M(k,k) = k` for some `k` (the diagonal through the
origin meets a horizontal face of the reference surface).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

theorem finalHeight_of_strip (J : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂) :
    physicalSosFinalHeight (physicalInterfaceThirdStageHeight J.1) =
      diagonalTilingVolumeLift n Θ₁ Θ₂
        ((physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂ J).1).1
        ((physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂ J).1).2 :=
  physicalSosFinal_eq_selected ((physicalInterfaceDiagonalSosSigmaEquiv n Θ₁ Θ₂ J).1)

theorem orbit_of_strip (J : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂) :
    physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂
      (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂ J) =
      (Quotient.mk _ J.1 : PhysicalInterfaceDiagonalOrbit n Θ₁ Θ₂) := by
  simp only [physicalInterfaceDiagonalHistoryOrbit, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem commonRoot_fst_eq (R : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) R).2.1 = R.1 := by
  have h := ((physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm_apply_apply R)
  exact congrArg Subtype.val h

theorem commonRoot_palm_eq (R : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (((physicalSosPalmSectionEquiv n Θ₁ Θ₂).symm
      (physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) R).1).1 : ℤ × ℤ → ℤ) =
      physicalInterfaceThirdStageHeight R.1 := by
  have : (physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) R).1 =
      physicalSosPalmSectionEquiv n Θ₁ Θ₂ (physicalInterfaceRootThirdStageSos R) := rfl
  rw [this, Equiv.symm_apply_apply]
  rfl

theorem exists_commonRoot_of_faceRooted (I' : UnboundedBubbleFreeInterface n Θ₁ Θ₂)
    (h : physicalSosFinalHeight (physicalInterfaceThirdStageHeight I') 0 = 0) :
    ∃ P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂,
      physicalInterfaceCommonRootEventInterface P = I' := by
  let R := physicalInterfaceRootOf I'
  refine ⟨physicalInterface_commonRootHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) R, ?_⟩
  unfold physicalInterfaceCommonRootEventInterface
  rw [commonRoot_fst_eq R, commonRoot_palm_eq R]
  -- the third-stage height of the root
  have hroot : physicalInterfaceThirdStageHeight R.1 =
      physicalHmsosTranslate (0, 0, -physicalInterfaceRootHeight I')
        (physicalInterfaceThirdStageHeight I') :=
    physicalInterfaceThirdStageHeight_vertical I' _
  have hz : physicalInterfaceRootHeight I' = physicalInterfaceThirdStageHeight I' (0, 0) :=
    physicalInterfaceRootHeight_eq_thirdStage I'
  have hfin : physicalSosFinalHeight (physicalInterfaceThirdStageHeight R.1) 0 =
      - physicalInterfaceRootHeight I' := by
    rw [hroot]
    have := physicalSosFinal_translate
      (⟨physicalInterfaceThirdStageHeight I', physicalInterfaceThirdStageHeight_periodic I'⟩ :
        PhysicalSosHeightClass n Θ₁ Θ₂) (0, 0, -physicalInterfaceRootHeight I')
    rw [show physicalSosFinalHeight (physicalHmsosTranslate (0, 0, -physicalInterfaceRootHeight I')
        (physicalInterfaceThirdStageHeight I')) =
      physicalHmsosTranslate (0, 0, -physicalInterfaceRootHeight I')
        (physicalSosFinalHeight (physicalInterfaceThirdStageHeight I')) from this]
    simp only [physicalHmsosTranslate]
    have h0 : physicalSosFinalHeight (physicalInterfaceThirdStageHeight I') (0, 0) = 0 := h
    simp [h0]
  rw [hfin, neg_neg]
  change physicalInterfaceVerticalAction (physicalInterfaceRootHeight I')
    (physicalInterfaceVerticalAction (-physicalInterfaceRootHeight I') I') = I'
  rw [physicalInterfaceVerticalAction_comp, add_neg_cancel, physicalInterfaceVerticalAction_zero]

theorem sosSpin_isGraph (h : ℤ × ℤ → ℤ) : IsGraphConfiguration (sosSpin h) := by
  intro x z
  have hheight : TiltedIsing.columnHeight (sosSpin h) x = h x := by
    rw [← charge_column_eq_columnHeight]
    change charge (fun j : ℤ => decide (j < h x)) = h x
    exact charge_graphColumn _
  rw [hheight]
  rfl

/-- Forget the periodicity -/
def toPlaneMatching {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching :=
  ⟨P.val, ⟨fun v w h => by
    have h' := (quotientHex_eq_iff _ v w).1 h
    have hv : v = w := by
      rcases v with ⟨a, b⟩; rcases w with ⟨c, d⟩
      simp only at h'
      rcases h' with ⟨h1, h2⟩
      have : a - c = 0 := by simpa using h1
      simp [sub_eq_zero.mp this, h2]
    rw [hv], P.property.2⟩⟩

theorem toPlane_surface {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) :
    matchingSurface (toPlaneMatching P) = matchingSurface P := rfl

theorem toPlane_val {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) :
    (toPlaneMatching P).val = P.val := rfl

theorem baseOrient_eq_two_iff (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2 ↔
      ∃ k : ℤ, diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2 (k, k) = k := by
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
  have hsurf' : matchingSurface (toPlaneMatching P) = sosSpin h' := hsurf
  have hgraph : IsGraphConfiguration (matchingSurface (toPlaneMatching P)) := by
    rw [hsurf']; exact sosSpin_isGraph h'
  have hcol : ∀ z, TiltedIsing.columnHeight (matchingSurface (toPlaneMatching P)) z = h' z := by
    intro z
    rw [hsurf', ← charge_column_eq_columnHeight]
    change charge (fun j : ℤ => decide (j < h' z)) = h' z
    exact charge_graphColumn _
  constructor
  · intro hp
    obtain ⟨z, hz⟩ := physicalHorizontalAnchor_surjective (toPlaneMatching P) hgraph 0 hp
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [physicalHorizontalAnchor, hcol z, Prod.fst_zero, Prod.snd_zero] at h1 h2
    refine ⟨z.1 + kk, ?_⟩
    have : (z.1 + kk, z.1 + kk) = (z.1 + kk, z.2 + kk) := by
      ext <;> simp <;> omega
    rw [this]
    simp only [h'] at h1
    omega
  · rintro ⟨k, hk⟩
    have := physicalHorizontalAnchor_orientation (toPlaneMatching P) hgraph (k - kk, k - kk)
    have hz : physicalHorizontalAnchor (toPlaneMatching P) (k - kk, k - kk) = 0 := by
      simp only [physicalHorizontalAnchor, hcol, h']
      have e : (k - kk + kk, k - kk + kk) = (k, k) := by ext <;> simp
      rw [e, hk]
      ext <;> simp
    rw [hz] at this
    exact this

theorem faceRooted_translate_iff (J : PhysicalInterfaceDiagonalStrip n Θ₁ Θ₂) (k : ℤ) :
    physicalSosFinalHeight (physicalInterfaceThirdStageHeight
        (physicalInterfaceDiagonalAction k J.1)) 0 = 0 ↔
      diagonalTilingVolumeLift n Θ₁ Θ₂
        ((physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂ J).1).1
        ((physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂ J).1).2 (-k, -k) = -k := by
  simp only [physicalInterfaceDiagonalAction, physicalInterfaceThirdStageHeight_cubeTranslate]
  have h1 := physicalSosFinal_translate
    (⟨physicalInterfaceThirdStageHeight J.1, physicalInterfaceThirdStageHeight_periodic J.1⟩ :
      PhysicalSosHeightClass n Θ₁ Θ₂) (k, k, k)
  have h2 : physicalSosFinalHeight (physicalHmsosTranslate (k, k, k)
      (physicalInterfaceThirdStageHeight J.1)) =
      physicalHmsosTranslate (k, k, k) (physicalSosFinalHeight (physicalInterfaceThirdStageHeight J.1)) :=
    h1
  rw [h2, finalHeight_of_strip J]
  simp only [physicalHmsosTranslate]
  constructor <;> intro h <;> simp at h ⊢ <;> omega

theorem horizontalFaceEvent_iff (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    physicalInterfaceDiagonalHorizontalFaceEvent D ↔
      ∃ k : ℤ, diagonalTilingVolumeLift n Θ₁ Θ₂ D.1.1 D.1.2 (k, k) = k := by
  obtain ⟨J, rfl⟩ := (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).surjective D
  unfold physicalInterfaceDiagonalHorizontalFaceEvent
  rw [orbit_of_strip]
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨k, hk⟩ := Quotient.exact hP
    have hh := congrArg physicalInterfaceThirdStageHeight hk
    simp only [physicalInterfaceCommonRootEventInterface_height] at hh
    have hfk : physicalSosFinalHeight (physicalInterfaceThirdStageHeight
        (physicalInterfaceDiagonalAction k J.1)) 0 = 0 := by
      rw [← hk, physicalInterfaceCommonRootEventInterface_height]
      exact P.1.2
    exact ⟨-k, (faceRooted_translate_iff J k).1 hfk⟩
  · rintro ⟨j, hj⟩
    have hfk := (faceRooted_translate_iff J (-j)).2 (by simpa using hj)
    obtain ⟨P, hP⟩ := exists_commonRoot_of_faceRooted _ hfk
    refine ⟨P, ?_⟩
    rw [hP]
    exact Quotient.sound ⟨-j, rfl⟩

/-- **The two horizontal-face events coincide on pairs**: the encoded configuration of `(M, X)` lies
in the horizontal face `interfaceJointHorizontalFace` exactly when the diagonal history of `(M, X)`
has a face-rooted representative in its orbit. -/
theorem interfaceJointHorizontalFace_iff_event {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (p : Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) :
    interfaceJointEncode U β p.1 p.2 ∈ interfaceJointHorizontalFace ↔
      physicalInterfaceDiagonalHorizontalFaceEvent (interfacePairEquiv n Θ₁ Θ₂ p) := by
  rw [horizontalFaceEvent_iff]
  exact baseOrient_eq_two_iff p.1

/-! ## Statement

Source: Proposition 6.19 [`prop:physical-interface-law`] (the horizontal reference
face).  Lean: `interfaceJointHorizontalFace_iff_event`: for every perturbation, `β` and every pair
`(M, X)` (a physical tiling and a complete history over its reference), the encoded configuration
lies in `interfaceJointHorizontalFace` iff the diagonal history of the pair has a face-rooted
representative in its diagonal orbit (`physicalInterfaceDiagonalHorizontalFaceEvent`).  No premises;
the identification goes through `baseOrient_eq_two_iff` (orientation `2` at the black triangle over
the origin iff `H_M(k,k) = k` for some `k`, `H_M` the volume-window lift) and `horizontalFaceEvent_iff`. -/

end

end TiltedIsing.Impl.Transfer

end
