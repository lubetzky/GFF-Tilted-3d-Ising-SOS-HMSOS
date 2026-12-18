-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarHistory
public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationFamily
import TiltedIsing.Impl.Lozenge.GeometryLatticePreimages
import TiltedIsing.Impl.Interface.Perturbation

/-! # Translating a finite planar three-stage history

The translation acts on all three stages, including the full vertical
spin changes, and preserves the total excess (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Translation preserves phase paths and the connected disagreement surface. -/
theorem planarVerticalShift_admissible (v : Cube) {σ : Cube → Bool}
    (h : AdmissibleOneStep σ) :
    AdmissibleOneStep (sosLocalitySpinShift v σ) := by
  obtain ⟨hnb, hc⟩ := (admissibleOneStep_iff_planeNoBubble _).mp h
  refine (admissibleOneStep_iff_planeNoBubble _).mpr ⟨latticeShiftSpin_noBubble v σ hnb, ?_⟩
  have hm (b : Bond) : interfaceTranslateBond v b ∈ disagreementBonds σ ↔
      b ∈ disagreementBonds (sosLocalitySpinShift v σ) := by
    simp [interfaceTranslateBond, disagreementBonds, sosLocalitySpinShift, add_right_comm]
  have hinv (b : Bond) : interfaceTranslateBond (-v) (interfaceTranslateBond v b) = b := by
    simp [interfaceTranslateBond]
  intro b b' hb hb'
  have hp := hc ((hm b).mpr hb) ((hm b').mpr hb')
  have hd (a : Bond) (ha : a ∈ disagreementBonds σ) :
      interfaceTranslateBond (-v) a ∈ disagreementBonds (sosLocalitySpinShift v σ) := by
    apply (hm _).mp
    simpa [interfaceTranslateBond] using ha
  have hpath {a a' : Bond} (p : Relation.ReflTransGen
      (fun x y => x ∈ disagreementBonds σ ∧ y ∈ disagreementBonds σ ∧ TiltedIsing.PlaquetteAdj x y)
      a a') :
      Relation.ReflTransGen
        (fun x y => x ∈ disagreementBonds (sosLocalitySpinShift v σ) ∧
          y ∈ disagreementBonds (sosLocalitySpinShift v σ) ∧ TiltedIsing.PlaquetteAdj x y)
        (interfaceTranslateBond (-v) a) (interfaceTranslateBond (-v) a') := by
    induction p with
    | refl => exact .refl
    | tail _ hxy ih =>
      exact ih.tail ⟨hd _ hxy.1, hd _ hxy.2.1, interfacePlaquetteAdj_translate (-v) hxy.2.2⟩
  simpa only [hinv] using hpath hp

/-- Sorting a translated finite vertical modification gives the translated graph. -/
theorem planarVerticalShift_sorted (v : Cube) {τ : Cube → Bool}
    (hτ : HasFiberEnds 2 τ) (σ : SosFinitePlanarState τ) (h : tetris 2 σ.1 = τ) :
    tetris 2 (sosLocalitySpinShift v σ.1) = sosLocalitySpinShift v τ := by
  funext c
  unfold sosLocalitySpinShift
  rw [tetris_translate 2 σ.1 (planarHistory_state_ends σ 2 hτ), h]

/-- Translate an admissible vertical defect and its full sorting fibres. -/
def planarVerticalShift (v : Cube) {τ : Cube → Bool} (hτ : HasFiberEnds 2 τ)
    (d : InterfaceFinitePlanarVerticalDefect τ) :
    InterfaceFinitePlanarVerticalDefect (sosLocalitySpinShift v τ) := by
  refine ⟨planarHistory_stateShift v d.1, ?_, ?_, ?_, ?_⟩
  · exact planarVerticalShift_sorted v hτ d.1 d.2.1
  · exact planarVerticalShift_admissible v d.2.2.1
  · change (axisDefectSupport 2 (sosLocalitySpinShift v d.1.1)
      (sosLocalitySpinShift v τ)).Nonempty
    rw [sosLocalitySpinShift_axisDefectSupport]
    obtain ⟨x, hx⟩ := d.2.2.2.1
    exact ⟨x - axisPlanePoint 2 v, by simpa using hx⟩
  · change SqStarConnected (axisDefectSupport 2 (sosLocalitySpinShift v d.1.1)
      (sosLocalitySpinShift v τ))
    rw [sosLocalitySpinShift_axisDefectSupport]
    exact planarHistory_connected_shift _ _ d.2.2.2.2

namespace InterfaceFinitePlanarHistory

/-- Translate the actual planar history, preserving its assembled state
and shifting the transverse support of every vertical defect. -/
def shift {φ : PlanarFootprintReference} (v : Cube) (H : InterfaceFinitePlanarHistory φ) :
    InterfaceFinitePlanarHistory (planarHistory_referenceShift v φ) := by
  let τ := H.lower.finalState.1
  let hτ : HasFiberEnds 2 τ := planarHistory_state_ends H.lower.finalState 2 (φ.ends 2)
  let f := planarVerticalShift v hτ
  have hc (c : Cube) : axisPlanePoint 2 (c + v) = axisPlanePoint 2 c + axisPlanePoint 2 v :=
    (axisProjection 2).map_add c v
  refine ⟨H.lower.shift v, H.vertical.image f, ?_, planarHistory_stateShift v H.interface,
    ?_, ?_, ?_⟩
  · intro d hd e he hne x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    change x ∈ axisDefectSupport 2 (sosLocalitySpinShift v a.1.1) (sosLocalitySpinShift v τ) at hx
    change y ∈ axisDefectSupport 2 (sosLocalitySpinShift v b.1.1) (sosLocalitySpinShift v τ) at hy
    rw [sosLocalitySpinShift_axisDefectSupport] at hx hy
    intro hxy
    apply H.separated a ha b hb (fun hab => hne (congrArg f hab))
      (x + axisPlanePoint 2 v) hx (y + axisPlanePoint 2 v) hy
    rcases hxy with rfl | hxy
    · exact Or.inl rfl
    · exact Or.inr (by simpa [SqStarAdj, Prod.ext_iff, Prod.add_def] using hxy)
  · exact planarVerticalShift_admissible v H.admissible
  · constructor
    · intro d hd c hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      change axisPlanePoint 2 c ∈ axisDefectSupport 2
        (sosLocalitySpinShift v a.1.1) (sosLocalitySpinShift v τ) at hs
      rw [sosLocalitySpinShift_axisDefectSupport] at hs
      exact H.patch.1 a ha (c + v) (by simpa only [hc, Set.mem_preimage] using hs)
    · intro c h
      change H.interface.1 (c + v) = τ (c + v)
      apply H.patch.2
      intro d hd hs
      apply h (f d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
      change axisPlanePoint 2 c ∈ axisDefectSupport 2
        (sosLocalitySpinShift v d.1.1) (sosLocalitySpinShift v τ)
      rw [sosLocalitySpinShift_axisDefectSupport]
      simpa only [hc, Set.mem_preimage] using hs
  · exact planarVerticalShift_sorted v hτ H.interface H.sorted

/-- Translating all three stages preserves the relative bond energy. -/
theorem shift_excess {φ : PlanarFootprintReference} (v : Cube) (H : InterfaceFinitePlanarHistory φ) :
    (H.shift v).excess = H.excess :=
  planarHistory_shift_energy v H.interface.1 φ.spin

end InterfaceFinitePlanarHistory

end
end TiltedIsing.Impl.Interface
