-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartSwap
public import TiltedIsing.Impl.Interface.InterfaceBoxChart
import TiltedIsing.Impl.Sos.PlanarHistoryAssignedGeometry
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierInverse

/-! # Footprint geometry of the actual box charts used by the family stack -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The coordinate box containing the old assigned faces supplies the transverse
and physical embedding facts for the actual lower history. -/
theorem interfaceBoxChart_lowerGeometry_of_assigned
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ))
    (H : SosConfinedPlanarHistory (planarHistory_reference φ hφ) (planarHistory_boxWindow L U))
    (P : Set OrientedReferenceFace) (hP : ∀ d, H.1.assignedFootprint d ⊆ P)
    (hbox : ∀ q ∈ P, q.1.1 ∈ planarHistory_cubeBox L U)
    (o : DiagonalPoint) (r : ℝ)
    (hball : ∀ q ∈ P, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    let h := planarHistory_localize φ ch.W hφ H
    Nonempty (PlanarHistoryFootprintEmbedding n a b 0 (ch.W : Set Cube) h.OuterDefect
      (fun d => axisDefectSupport 0 d.1.1.1 φ.1)) ∧
    Nonempty (PlanarHistoryFootprintEmbedding n a b 1 (ch.W : Set Cube) h.InnerDefect
      (fun d => axisDefectSupport 1 d.1.1.1 h.intermediate.1)) ∧
    (∀ d, ∀ q ∈ h.innerFootprint d, q.1.1 ∈ ch.T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ ch.T) ∧
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) h.footprint ∧
    ∀ C, ∀ t ∈ h.componentTiles ch.W.finite_toSet C, periodDistance true (triangleCenter t.1) o ≤ r := by
  let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
  let W := planarHistory_boxWindow L U
  let h := planarHistory_localize φ W hφ H
  let G := planarHistory_boxCopyGeometry n a b c hc hc1 ha hb L U w hw hn
  have hG₀ := planarHistory_localOuterEmbedding φ (fun j => L j - 1) (fun j => U j + 1)
    h (G.buffer_injective 0)
  have hG₁ := planarHistory_localInnerEmbedding φ (fun j => L j - 1) (fun j => U j + 1)
    h (G.buffer_injective 1)
  have hass : ∀ d, h.assignedFootprint d ⊆ P := by
    have hp : ∀ d, (planarHistory_forget φ W hφ h).assignedFootprint d ⊆ P := by
      rw [show planarHistory_forget φ W hφ h = H.1 from planarHistory_forget_localize φ W hφ H]
      exact hP
    intro d
    rw [← planarHistory_forget_assignedFootprint φ W hφ h d]
    exact hp (planarHistory_forgetDefectEquiv φ W hφ h d)
  have hAW : ∀ q ∈ P, q.1.1 ∈ W := fun q hq =>
    planarHistory_cubeBox_subset_expanded L U (hbox q hq)
  obtain ⟨hfaces, hinj⟩ := planarHistory_local_testGeometry_of_assigned φ hφ W ch.T
    ch.sheet_subset ch.neighbors h hG₀ P hass hAW L U
    (fun q hq => (planarHistory_mem_cubeBox L U q.1.1).mp (hbox q hq)) (fun _ hq => hq)
  refine ⟨⟨hG₀⟩, ⟨hG₁⟩, hfaces, hinj, ?_⟩
  intro C t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨d, -, hd⟩ := Set.mem_iUnion₂.mp ((h.componentFootprint_finite W.finite_toSet C).mem_toFinset.mp hq)
  exact hball q (hass d hd)

/-- Each third-stage slot comes with its physical reference dot. A box
containing all assigned faces therefore already contains the transverse
slot, with its full radius-two neighborhood in the copying chart. -/
theorem interfaceBoxChart_vertical_buffer_of_assigned
    {n a b n' a' b' : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ)) (hn' : w + 14 < c * (n' : ℝ))
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hbox : ∀ q ∈ P, q.1.1 ∈ planarHistory_cubeBox L U) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    let ch' := interfaceBoxChart n' a' b' c hc hc1 ha' hb' L U w hw hn'
    ∀ d : ↥H.vertical, ∀ x ∈ nbhd2 (axisDefectSupport 2 d.1.1.1 H.lower.finalState.1),
      ∀ y, sqStarDist x y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2 := by
  intro ch ch' d x hx y hy
  let f := fun x => charge (axisDefectSupport.axisFiber 2 φ.1 x)
  have hg : AxisHeightGraph 2 φ.1 f := axisHeightGraph_of_antitone 2 φ.1 hφ.2.2
    ((planarHistory_reference φ hφ).ends 2)
  let q := axisColumnDot 2 x (f x)
  have hq := hD d (axisColumnDot_mem 2 φ.1 f hg _ x hx)
  have hbase : q.1.1 ∈ planarHistory_boxWindow L U :=
    planarHistory_cubeBox_subset_expanded L U (hbox q hq)
  have hproj : x ∈ axisPlanePoint 2 '' (planarHistory_boxWindow L U : Set Cube) :=
    ⟨q.1.1, hbase, by simp [q, axisColumnDot, axisColumnCube_plane]⟩
  have hdist : sqStarDist y x ≤ 2 := by
    rw [sqStarDist_eq_supDist] at hy ⊢
    rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
      show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg, Int.natAbs_neg]
    exact hy
  have hm := mem_nbhd2_of_sqStarDist_le hproj hdist
  exact ⟨hm, hm⟩

/-- The common coordinate box supplies all geometry fields of the actual
paired atom. The swapped lower and vertical footprints determine the
geometry, together with the original planar confinement. -/
theorem interfaceAtomChartSwap_of_box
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
    (z : @InterfaceProposedGroupHistory n a b φ hφ)
    (z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    let ch' := interfaceBoxChart n' a' b' c hc hc1 ha' hb' L U w hw hn'
    let H' := interfacePlanarSwap_history H P hP hψP hD
    ∀ (hlow : H.lower.modificationWindow ⊆ ch.W)
      (hvert : ∀ d ∈ H.vertical, ∀ x, x ∉ ch.W → d.1.1 x = H.lower.finalState.1 x)
      (hlow' : H'.lower.modificationWindow ⊆ ch'.W)
      (hvert' : ∀ d ∈ H'.vertical, ∀ x, x ∉ ch'.W → d.1.1 x = H'.lower.finalState.1 x),
      z.history = interfaceCopyHistory ch H hlow hvert →
      z'.history = interfaceCopyHistory ch' H' hlow' hvert' →
      Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z z') := by
  intro ch ch' H' hlow hvert hlow' hvert' hcopy hcopy'
  have hP' : ∀ d, H'.lower.assignedFootprint d ⊆ P := by
    intro d
    obtain ⟨e, rfl⟩ := (H.lower.rebaseDefectEquiv (planarHistory_reference ψ hψ) P hP hψP).surjective d
    change (H.lower.rebase (planarHistory_reference ψ hψ) P hP hψP).assignedFootprint
      (H.lower.rebaseDefectEquiv (planarHistory_reference ψ hψ) P hP hψP e) ⊆ P
    rw [H.lower.rebase_assignedFootprint]
    exact hP e
  have hleft := interfaceBoxChart_lowerGeometry_of_assigned φ hφ c hc hc1 ha hb L U w hw hn
    ⟨H.lower, hlow⟩ P hP hbox o r hball
  have hright := interfaceBoxChart_lowerGeometry_of_assigned ψ hψ c hc hc1 ha' hb' L U w hw hn'
    ⟨H'.lower, hlow'⟩ P hP' hbox o r hball
  obtain ⟨G₀, G₁, hf, hi, hL⟩ := hleft
  obtain ⟨G₀', G₁', hf', hi', hR⟩ := hright
  refine ⟨⟨H, hP, hD, hlow, hvert, hlow', hvert', hcopy, hcopy', ?_, ?_⟩⟩
  · exact interfaceBoxChart_vertical_buffer_of_assigned hφ c hc hc1 ha hb ha' hb' L U w hw hn hn'
      H P hD hbox
  · exact ⟨G₀, G₁, G₀', G₁', hf, hf', hi, hi', hL, hR⟩

end
end TiltedIsing.Impl.Interface
