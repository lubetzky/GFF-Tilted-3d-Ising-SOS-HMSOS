-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReadout
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryAnchoring
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfaceCopyBubbleFree

/-! # First-exit admissibility on the planar lift of the revised history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

private theorem signPath_with_initial {I : Cube → Bool} {s : Bool} {x e : Cube}
    (hs : I x = s)
    (h : Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ I v = s) x e) :
    Relation.ReflTransGen (fun u v => I u = s ∧ I v = s ∧ TiltedIsing.StarAdj u v) x e ∧ I e = s := by
  induction h with
  | refl => exact ⟨.refl, hs⟩
  | tail _ h ih => exact ⟨ih.1.tail ⟨ih.2, h.2, h.1⟩, h.2⟩

private theorem planeNoBubble_of_reaches_tails {I : Cube → Bool}
    (hends : HasVerticalEnds I)
    (h : ∀ x, ∃ e, Relation.ReflTransGen (fun u v => TiltedIsing.StarAdj u v ∧ I v = I x) x e ∧
      InterfaceColumnTail I e) : PlaneNoBubble I := by
  refine ⟨hends, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, hp, ht⟩ := h x
    rw [hx] at hp
    obtain ⟨hp', he⟩ := signPath_with_initial hx hp
    obtain ⟨l, hl, htail⟩ := ht.1 he
    exact ⟨e, hp', (e.1, e.2.1), l, rfl, rfl, hl, htail⟩
  · intro x hx
    obtain ⟨e, hp, ht⟩ := h x
    rw [hx] at hp
    obtain ⟨hp', he⟩ := signPath_with_initial hx hp
    obtain ⟨r, hr, htail⟩ := ht.2 he
    exact ⟨e, hp', (e.1, e.2.1), r, rfl, rfl, hr, htail⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "F" => X.history.lower.finalSurface
local notation "I" => X.history.interface
local notation "D" => X.history.verticalDefects

private theorem liftedAdjacentColumn_change (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (x y : Cube) (hx : IsWCube (P.liftComponent root) x) (hx' : I x ≠ F x)
    (hy : squareOfCube x = squareOfCube y ∨ SqStarAdj (squareOfCube x) (squareOfCube y))
    (hy' : I y ≠ F y) : IsWCube (P.liftComponent root) y := by
  obtain ⟨d, hd, hs⟩ := cyl_patch_changed_spin_support D X.history.verticalSeparated x
    (X.history.interfaceIsPatch ▸ hx')
  obtain ⟨e, he, ht⟩ := cyl_patch_changed_spin_support D X.history.verticalSeparated y
    (X.history.interfaceIsPatch ▸ hy')
  have hde : d = e := by
    by_contra h
    apply X.history.verticalSeparated d hd e he h _ hs _ ht
    rcases hy with h' | h'
    · exact Or.inl (congrArg (QuotientAddGroup.mk : Square → CylAxisSquareTorus G 2) h')
    · exact Or.inr ⟨squareOfCube x, squareOfCube y, rfl, rfl, h'⟩
  subst e
  obtain ⟨r, _, hc⟩ := auxiliaryLiftFirst_third_diagonalComponent X P hW ⟨d, hd⟩ hs
  have hxLift := hc x ⟨hs, .refl⟩ hx'
  have hyLift := hc y ⟨ht, by
    rcases hy with h | h
    · change axisPlanePoint 2 x = axisPlanePoint 2 y at h
      rw [← h]
    · exact Relation.ReflTransGen.single ⟨hs, ht, h⟩⟩ hy'
  exact fun j => ⟨(hyLift j).1, (hx 0).2.trans ((hxLift 0).2.symm.trans (hyLift j).2)⟩

private theorem neighbor_mem_collar {q r : Square}
    (h : q = r ∨ SqStarAdj q r) : r ∈ nbhd2 ({q} : Set Square) := by
  apply mem_nbhd2_of_sqStarDist_le (a := q) (by simp)
  rw [sqStarDist_eq_supDist]
  rcases h with h | h
  · simp [h]
  · rw [show r.1 - q.1 = -(q.1 - r.1) by omega,
      show r.2 - q.2 = -(q.2 - r.2) by omega, Int.natAbs_neg, Int.natAbs_neg, h.2]
    decide

/-- The first-exit test for the third stage on its actual planar spin trace.
An exterior column has the preceding graph's sign tail. -/
theorem auxiliaryLiftFirst_planarThird_noBubble_of_trace
    (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (F' I' : Cube → Bool)
    (ref : ∀ c, MeetsW (P.liftComponent root) c → F' c = F c)
    (trace : ∀ c, MeetsW (P.liftComponent root) c → I' c = I c)
    (support : ∀ c, I' c ≠ F' c → IsWCube (P.liftComponent root) c)
    (mono : AntitoneIn 2 F') (ends : HasVerticalEnds I') :
    PlaneNoBubble I' := by
  let W := P.liftComponent root
  let A : Set Square := {q | ∃ c, IsWCube W c ∧ I c ≠ F c ∧ squareOfCube c = q}
  let V : Set Square := {q | ∃ c, IsWCube W c ∧ I c ≠ F c ∧
    (squareOfCube c = q ∨ SqStarAdj (squareOfCube c) q)}
  let H (q : Square) := charge (axisDefectSupport.axisFiber 2 F q)
  have graph : AxisHeightGraph 2 F H :=
    axisHeightGraph_of_antitone 2 F X.history.lower.finalSos
      (hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2)
  have read (c : Cube) (hc : squareOfCube c ∈ V) : I' c = I c := by
    obtain ⟨x, hx, hx', ha⟩ := hc
    have collar := liftFirstCollar_of_change P root 2 D X.history.verticalSeparated
      X.history.interfaceIsPatch (fun d _ hd => auxiliaryLiftFirst_third_diagonalComponent X P hW d hd)
      x hx hx'
    have dot := collar _ (axisColumnDot_mem 2 F H graph _ _ (neighbor_mem_collar ha))
    have eq := anchoredColumn_eq (t := 0) 2 (squareOfCube c) graph mono
      (fun y hy => by simpa only [add_zero] using ref y hy) dot c.2.2
    change F' (c + 0) = F c at eq
    rw [add_zero] at eq
    by_cases h : I c ≠ F c
    · have Hc := liftedAdjacentColumn_change X P root hW x c hx hx' ha h
      exact trace c ⟨0, Hc 0⟩
    · by_cases h' : I' c ≠ F' c
      · have Hw := support c h'
        exact False.elim (h' ((trace c ⟨0, Hw 0⟩).trans
          ((not_ne_iff.mp h).trans (ref c ⟨0, Hw 0⟩).symm)))
      · exact (not_ne_iff.mp h').trans (eq.trans (not_ne_iff.mp h).symm)
  have sub : A ⊆ V := by
    rintro q ⟨x, hx, hs, he⟩
    exact ⟨x, hx, hs, Or.inl he⟩
  have tail (x : Cube) (hx : squareOfCube x ∉ A) : InterfaceColumnTail I' x := by
    have line (z : ℤ) : I' (x.1, x.2.1, z) = F' (x.1, x.2.1, z) := by
      by_contra h
      let c : Cube := (x.1, x.2.1, z)
      have hw := support c h
      exact hx ⟨c, hw, fun h' => h ((trace c ⟨0, hw 0⟩).trans
        (h'.trans (ref c ⟨0, hw 0⟩).symm)), rfl⟩
    apply interfaceColumnTail_of_antitone
    intro k
    rw [line, line]
    exact mono (x.1, x.2.1, k)
  apply planeNoBubble_of_reaches_tails ends
  intro x
  by_cases hx : squareOfCube x ∈ A
  · obtain ⟨b, hp, ht⟩ : ∃ b, Relation.ReflTransGen
        (fun u v => I u = I x ∧ I v = I x ∧ TiltedIsing.StarAdj u v) x b ∧
        (if I x then InOccupiedLowerTail I b else InVacantUpperTail I b) := by
      cases he : I x
      · obtain ⟨b, hp, ht⟩ := X.history.interfaceAdmissible.2.2.2 x he
        exact ⟨b, hp, by simpa only [he, Bool.false_eq_true, ite_false] using ht⟩
      · obtain ⟨b, hp, ht⟩ := X.history.interfaceAdmissible.2.2.1 x he
        exact ⟨b, hp, by simpa only [he, ite_true] using ht⟩
    have path := interfacePath_copy_or_exit I I' (I x) A V hx hp
      (fun c hc => (read c (sub hc)).symm) (by
        intro c d hc _ hcd
        obtain ⟨y, hy, hy', he⟩ := hc
        have near : squareOfCube d ∈ V := ⟨y, hy, hy', he.symm ▸
          starAdj_squareProjection (show interfaceCubeStarGraph.Adj c d from hcd)⟩
        exact ⟨(read _ near).symm, near⟩)
    rw [← read x (sub hx)] at path
    rcases path with ⟨hb, hp⟩ | ⟨e, he, _, _, hp⟩
    · refine ⟨b, hp, ?_⟩
      have line (z : ℤ) : I' (b.1, b.2.1, z) = I (b.1, b.2.1, z) :=
        read _ (sub hb)
      cases he : I x
      · exact (interfaceColumnTail_of_vacant I I' b line (by simpa [he] using ht)).2
      · exact (interfaceColumnTail_of_occupied I I' b line (by simpa [he] using ht)).2
    · exact ⟨e, hp, tail e he⟩
  · exact ⟨x, .refl, tail x hx⟩

end TiltedIsing.Impl.RG
