-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySeparation
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility

/-! # Third-stage column readout on the revised auxiliary copy -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "H" => X.history.lower.finalSurface
local notation "I" => X.history.interface

private theorem component_of_change_in_lift (P : TorusPartialMatching L)
    (root : P.liftSupport) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    {x : Cube} (hx : IsWCube (P.liftComponent root) x) (hchange : I x ≠ H x) :
    ∃ d : ↥X.history.verticalDefects,
      let r := axisPlanePoint 2 x
      r ∈ cylAxisSupportLift G 2 d.val.support ∧
        AuxiliaryLiftFirstThirdAnchored X (P.liftComponent root) d r := by
  let r := axisPlanePoint 2 x
  have hpatch : combineCylAxisDefectFamily G 2 H X.history.verticalDefects
      X.history.verticalSeparated x ≠ H x := X.history.interfaceIsPatch ▸ hchange
  obtain ⟨d, hd, hs⟩ :=
    cyl_patch_changed_spin_support X.history.verticalDefects X.history.verticalSeparated x hpatch
  obtain ⟨root', hf, hc⟩ := auxiliaryLiftFirst_third_diagonalComponent X P hW ⟨d, hd⟩ hs
  have hroot' := hc x ⟨hs, .refl⟩ hchange
  have he : P.liftComponent root' = P.liftComponent root := by
    have h := (hroot' 0).2.trans (hx 0).2.symm
    ext w
    exact ⟨fun hw => ⟨hw.1, h.symm.trans hw.2⟩, fun hw => ⟨hw.1, h.trans hw.2⟩⟩
  rw [he] at hf hc
  exact ⟨⟨d, hd⟩, hs, hf, hc⟩

private theorem liftedChange_lifts (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    {x : Cube} (hx : I x ≠ H x) :
    ∃ d : L, IsWCube (P.liftComponent root) (x + G d) := by
  have hall (j : Fin 6) : hexTri x j ∈ P.liftSupport := by
    apply hW
    by_cases he : H x = auxiliaryReference S x
    · exact auxiliaryLiftFirst_stageChange_in_window X I (Or.inr (Or.inr rfl)) x
        (fun h => hx (h.trans he.symm)) (hexTri_mem_projection x j)
    · exact auxiliaryLiftFirst_stageChange_in_window X H (Or.inr (Or.inl rfl)) x he
        (hexTri_mem_projection x j)
  have hcovered (k : Fin 6) : quotientHex L (hexTri x k) ∈ P.support := hall k
  obtain ⟨v, hv, he⟩ := liftComponent_projects_onto_support P hP root (hcovered 0)
  obtain ⟨hd, hcolor⟩ := (quotientHex_eq_iff L v (hexTri x 0)).mp he
  let d : L := ⟨v.1 - (hexTri x 0).1, hd⟩
  have hshift (k : Fin 6) : hexTri (x + G d) k = translateHex d.val (hexTri x k) := by
    rw [hexTri_translate]
    exact congrArg (fun t => translateHex t _) (matchingPeriodHom_projection S.planeMatching d)
  have hv' : hexTri (x + G d) 0 = v := by
    rw [hshift]
    exact Prod.ext (by change (hexTri x 0).1 + (v.1 - (hexTri x 0).1) = v.1; abel) hcolor.symm
  exact ⟨d, hexTri_all_mem_of_one
    (fun _ _ hv hu hadj => liftComponent_closed P root hv hu hadj) _
    (fun j => by rw [hshift]; exact liftSupport_translate P d.property (hall j)) (hv' ▸ hv)⟩

/-- The revised copy preserves entire columns in the two-square collar of
an anchored change, including cubes arbitrarily far from the sorting dot.
It also preserves the exact periodized change relation for the third step. -/
theorem auxiliaryLiftFirst_thirdStageCopy_collarColumns
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : PeriodicHoneycombMatching L) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    ∃ H' I' : Cube → Bool,
      CylPeriodic (matchingPeriodHom N) H' ∧ CylPeriodic (matchingPeriodHom N) I' ∧
      AntitoneIn 2 H' ∧
      (∀ c, MeetsW W c → H' (c - B) = H (c - A) ∧ I' (c - B) = I (c - A)) ∧
      AuxiliaryStageCopySupport N W A B (auxiliaryReference S) H H' ∧
      AuxiliaryStageCopySupport N W A B (auxiliaryReference S) I I' ∧
      (∀ c, I' (c - B) ≠ H' (c - B) ↔
        ∃ p : L, let x := c - matchingPeriodHom N p
          IsWCube W x ∧ I (x - A) ≠ H (x - A)) ∧
      (∀ c, IsWCube W c → I c ≠ H c →
        ∀ x, squareOfCube x ∈ nbhd2 {squareOfCube c} →
          H' (x + (A - B)) = H x ∧ I' (x + (A - B)) = I x ∧
            (I x ≠ H x → IsWCube W x)) := by
  intro a b A B W
  obtain ⟨_, H', I', _, hpH, hpI, _, _, hm, hc, _, hH, hI, _, hdiff⟩ :=
    auxiliaryLiftFirst_stagesCopy X P hP root hM hW N hN height
  have hA : diagProj A = 0 := by simp [A, diagProj]
  let t := A - B
  let Q := matchingPeriodHom N
  have anchor (x : Cube) (hx : MeetsW W x) : H' (x + t) = H x ∧ I' (x + t) = I x := by
    have hx' : MeetsW W (x + A) := by
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := (hc (x + A) hx').2
    change H' (x + A - B) = H (x + A - A) ∧ I' (x + A - B) = I (x + A - A) at hh
    rw [add_sub_cancel_right, show x + A - B = x + t by dsimp [t]; abel] at hh
    exact hh
  refine ⟨H', I', hpH, hpI, hm, fun c h => (hc c h).2, hH, hI, hdiff, ?_⟩
  intro c hcw hci x hx
  obtain ⟨d, hds, hd⟩ := component_of_change_in_lift X P root hW hcw hci
  have hcx : squareOfCube x ∈ nbhd2 (cylLiftedSupportComponent G 2 d.val.support (squareOfCube c)) :=
    nbhd2_mono_of_subset (by rintro _ rfl; exact ⟨hds, .refl⟩) hx
  let m (z : Square) := charge (axisDefectSupport.axisFiber 2 H z)
  have hg := axisHeightGraph_of_antitone 2 H X.history.lower.finalSos
    (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
  have hHx : H' (x + t) = H x :=
    anchoredColumn_eq 2 (squareOfCube x) hg hm (fun y hy => (anchor y hy).1)
      (hd.1 _ (axisColumnDot_mem 2 H m hg _ _ hcx)) x.2.2
  have compare (M : PeriodicHoneycombMatching L) (hM' : P.ContainedIn M)
      (J : Cube → Bool) (hj : AntitoneIn 2 J) (hpJ : CylPeriodic (matchingPeriodHom M) J)
      (hJ : ∀ y, MeetsW W y → J (y + t) = H y) {y : Cube} (hy : IsWCube W y) (hyi : I y ≠ H y)
      (p : L) (hqx : squareOfCube (y + matchingPeriodHom M p) = squareOfCube x) :
      p ∈ P.componentStabilizer root ∧ G p = matchingPeriodHom M p := by
    obtain ⟨e, hes, he⟩ := component_of_change_in_lift X P root hW hy hyi
    have hycol : squareOfCube y ∈ nbhd2
        (cylLiftedSupportComponent G 2 e.val.support (squareOfCube y)) :=
      mem_nbhd2_of_sqStarDist_le (a := squareOfCube y) ⟨hes, .refl⟩ (by simp [sqStarDist_eq_supDist])
    exact auxiliaryLiftFirst_thirdCopy_collarPeriod X S.planeMatching M P hP root hM hM'
      J hj hpJ t hJ hd he hcx hycol p hqx
  refine ⟨hHx, ?_⟩
  by_cases hxi : I x ≠ H x
  · obtain ⟨p, hp⟩ := liftedChange_lifts X P hP root hW hxi
    have hback : x + G p + G (-p) = x := by rw [map_neg, add_neg_cancel_right]
    have hyi : I (x + G p) ≠ H (x + G p) := by
      rwa [X.history.interfaceAdmissible.1, X.history.lower.finalPeriodic.1]
    obtain ⟨hs, _⟩ := compare S.planeMatching hM (fun y => H (y - t))
      (by
        intro z
        have he : stepCube z 2 - t = stepCube (z - t) 2 := by
          ext <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.sub_def] <;> omega
        change H (stepCube z 2 - t) ≤ H (z - t)
        rw [he]
        exact X.history.lower.finalSos (z - t))
      (by intro q z; simpa only [sub_eq_add_neg, add_right_comm z] using
        X.history.lower.finalPeriodic.1 q (z - t))
      (fun y _ => by rw [add_sub_cancel_right]) hp hyi (-p) (by
        change squareOfCube (x + G p + G (-p)) = squareOfCube x
        rw [hback])
    have hw : IsWCube W x := by
      intro j
      have ht := (hs (hexTri (x + G p) j)).mpr (hp j)
      rw [← diagProj_matchingPeriodHom S.planeMatching (-p), ← hexTri_translate, hback] at ht
      exact ht
    exact ⟨(anchor x ⟨0, hw 0⟩).2, fun _ => hw⟩
  · refine ⟨?_, fun h => (hxi h).elim⟩
    by_cases h' : I' (x + t) = H' (x + t)
    · exact h'.trans (hHx.trans (not_ne_iff.mp hxi).symm)
    have hd' : I' (x + A - B) ≠ H' (x + A - B) := by
      simpa only [t, ← add_sub_assoc] using h'
    obtain ⟨p, hp, hc'⟩ := (hdiff (x + A)).mp hd'
    let y := x + A - Q p - A
    have hy : IsWCube W y := by
      intro j
      rw [← hexTri_vertical y A hA, show y + A = x + A - Q p by dsimp [y]; abel]
      exact hp j
    have he : y + Q p = x := by dsimp [y]; abel
    have hpq := (compare N hN H' hm hpH (fun y hy => (anchor y hy).1) hy hc' p (congrArg squareOfCube he)).2
    have hxy : I x = I y := by
      rw [← he, ← hpq, X.history.interfaceAdmissible.1]
    have hperiod := hpI p (y + t)
    rw [add_right_comm y t, he] at hperiod
    exact hperiod.trans ((anchor y ⟨0, hy 0⟩).2.trans hxy.symm)

end TiltedIsing.Impl.RG
