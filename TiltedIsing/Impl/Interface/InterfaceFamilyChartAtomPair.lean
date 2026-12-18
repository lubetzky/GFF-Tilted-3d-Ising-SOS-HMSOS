-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBaseGraph
import TiltedIsing.Impl.Interface.InterfacePlanarSwapChanges

/-! # The actual target atom of an embedded planar history swap -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- A source atom confined to the common physical box has an actual target
atom. Its target history is the copy of the swapped planar history and its
base graph has one component (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem interfaceAtomChartSwap_exists_of_box
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ)) (hn' : w + 14 < c * (n' : ℝ))
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace) (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hbox : ∀ q ∈ P, q.1.1 ∈ planarHistory_cubeBox L U)
    (o : DiagonalPoint) (r : ℝ)
    (hball : ∀ q ∈ P, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r)
    (z : @InterfaceProposedGroupHistory n a b φ hφ) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    let ch' := interfaceBoxChart n' a' b' c hc hc1 ha' hb' L U w hw hn'
    ∀ (hlow : H.lower.modificationWindow ⊆ ch.W)
      (hvert : ∀ d ∈ H.vertical, ∀ x, x ∉ ch.W → d.1.1 x = H.lower.finalState.1 x),
      z.history = interfaceCopyHistory ch H hlow hvert →
      ∃ z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ,
        ∃ A : InterfaceAtomChartSwap ch ch' P hψP o r z z', A.history = H := by
  intro ch ch' hlow hvert hcopy
  let H' := interfacePlanarSwap_history H P hP hψP hD
  let e := interfacePlanarSwap_graphIso H P hP hψP hD
  have hlow' : H'.lower.modificationWindow ⊆ ch'.W := by
    change (H.lower.rebase (planarHistory_reference ψ hψ) P hP hψP).modificationWindow ⊆
      planarHistory_boxWindow L U
    rw [H.lower.rebase_modificationWindow]
    exact hlow
  have hvert' : ∀ d ∈ H'.vertical, ∀ x, x ∉ ch'.W → d.1.1 x = H'.lower.finalState.1 x := by
    intro d hd x hx
    change d ∈ interfacePlanarSwap_family H P hP hψP hD at hd
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hd
    by_contra hne
    have h := Set.ext_iff.mp (interfacePlanarSwap_defect_changes H P hP hψP s (hD s)) x
    exact h.mp hne (hvert s.1 s.2 x hx)
  let X := interfaceCopyHistory ch H hlow hvert
  let X' := interfaceCopyHistory ch' H' hlow' hvert'
  have hbase (d : H.BaseObject) : H.assignedFootprint d ⊆ P := by
    cases d with
    | inl C =>
      intro q hq
      obtain ⟨u, _, hu⟩ := Set.mem_iUnion₂.mp hq
      exact hP u hu
    | inr d => exact hD d
  have hbase' (d : H'.BaseObject) : H'.assignedFootprint d ⊆ P := by
    obtain ⟨u, rfl⟩ := e.surjective d
    change H'.assignedFootprint (interfacePlanarSwap_baseEquiv H P hP hψP hD u) ⊆ P
    rw [interfacePlanarSwap_baseEquiv_footprint]
    exact hbase u
  have hP' : ∀ d, H'.lower.assignedFootprint d ⊆ P := by
    intro d q hq
    exact hbase' (.inl (H'.lower.overlapGraph.connectedComponentMk d))
      (Set.mem_iUnion₂.mpr ⟨d, rfl, hq⟩)
  obtain ⟨⟨G₀⟩, ⟨G₁⟩, hf, hi, hC⟩ := interfaceBoxChart_lowerGeometry_of_assigned φ hφ
    c hc hc1 ha hb L U w hw hn ⟨H.lower, hlow⟩ P hP hbox o r hball
  obtain ⟨⟨G₀'⟩, ⟨G₁'⟩, hf', hi', hC'⟩ := interfaceBoxChart_lowerGeometry_of_assigned ψ hψ
    c hc hc1 ha' hb' L U w hw hn' ⟨H'.lower, hlow'⟩ P hP' hbox o r hball
  have hchart := interfaceBoxChart_vertical_buffer_of_assigned hφ c hc hc1 ha hb ha' hb' L U w hw
    hn hn' H P hD hbox
  have hbuf (d : ↥H.vertical) (x : Square)
      (hx : x ∈ nbhd2 (axisDefectSupport 2 d.1.1.1 H.lower.finalState.1)) :
      x ∈ ch.V 2 ∩ ch'.V 2 ∧ ∀ j : Fin 2, verticalNeighbor x j ∈ ch.V 2 ∩ ch'.V 2 := by
    refine ⟨hchart d x hx x (by simp [sqStarDist_eq_supDist]), fun j => ?_⟩
    apply hchart d x hx
    fin_cases j <;> simp [sqStarDist_eq_supDist, verticalNeighbor]
  have hbuf' (d : ↥H'.vertical) (x : Square)
      (hx : x ∈ nbhd2 (axisDefectSupport 2 d.1.1.1 H'.lower.finalState.1)) :
      x ∈ ch'.V 2 ∧ ∀ j : Fin 2, verticalNeighbor x j ∈ ch'.V 2 := by
    have hd : d.1 ∈ interfacePlanarSwap_family H P hP hψP hD := d.2
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hd
    have he : axisDefectSupport 2 d.1.1.1 H'.lower.finalState.1 =
        axisDefectSupport 2 s.1.1.1 H.lower.finalState.1 := by
      change axisDefectSupport 2 d.1.1.1 (H.lower.rebaseFinal _) = _
      rw [← hs]
      exact interfacePlanarSwap_defect_support H P hP hψP s (hD s)
    rw [he] at hx
    exact ⟨(hbuf s x hx).1.2, fun j => ((hbuf s x hx).2 j).2⟩
  have hW (q : OrientedReferenceFace) (hq : q ∈ P) :
      q.1.1 ∈ planarHistory_boxWindow L U := planarHistory_cubeBox_subset_expanded L U (hbox q hq)
  have hinj : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P :=
    (planarHistory_faceOrbit_injOn_cylinder n a b 0 (ch.V 0) (ch.transverse_inj 0)).mono
      (fun q hq => ch.squares 0 (hW q hq))
  have hinj' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P :=
    (planarHistory_faceOrbit_injOn_cylinder n' a' b' 0 (ch'.V 0) (ch'.transverse_inj 0)).mono
      (fun q hq => ch'.squares 0 (hW q hq))
  obtain ⟨g, _⟩ := interfaceCopyHistory_baseGraphIso_of_chart ch H hlow hvert
    (fun d x hx => ⟨(hbuf d x hx).1.1, fun j => ((hbuf d x hx).2 j).1⟩)
    (hinj.mono (Set.iUnion_subset hbase)) G₀ G₁ hf hi
  obtain ⟨g', _⟩ := interfaceCopyHistory_baseGraphIso_of_chart ch' H' hlow' hvert'
    hbuf' (hinj'.mono (Set.iUnion_subset hbase')) G₀' G₁' hf' hi'
  let allMembers (Y : CompleteInterfaceHistory n a b φ hφ) : Prop :=
    ∃ C : (interfaceBaseOverlapGraph Y.lower Y.verticalDefects).ConnectedComponent, ∀ d, d ∈ C.supp
  have hcomp : allMembers X :=
    (congrArg allMembers hcopy).mp ⟨z.component, z.everyMemberBelongs⟩
  obtain ⟨C, hC0⟩ := hcomp
  let iso : interfaceBaseOverlapGraph X.lower X.verticalDefects ≃g
      interfaceBaseOverlapGraph X'.lower X'.verticalDefects := (g.symm.trans e).trans g'
  let z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ :=
    ⟨X', iso.connectedComponentEquiv C, by
      intro d
      exact SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mp (hC0 (iso.symm d))⟩
  refine ⟨z', ⟨H, hP, hD, hlow, hvert, hlow', hvert', hcopy, rfl, hchart, ?_⟩, rfl⟩
  exact ⟨⟨G₀⟩, ⟨G₁⟩, ⟨G₀'⟩, ⟨G₁'⟩, hf, hf', hi, hi', hC, hC'⟩

end
end TiltedIsing.Impl.Interface
