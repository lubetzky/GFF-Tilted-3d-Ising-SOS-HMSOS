-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartLowerRecovery
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBallWindow
import TiltedIsing.Impl.Interface.InterfaceFamilyChartCommonExpanded
import TiltedIsing.Impl.Interface.InterfaceChangedCubeCover

/-! # Recover the planar expanded footprint of each actual atom

A confined atom generates a triangle support in an embedded covering ball.
The reference closure of that support lifts the actual periodic expanded
footprint into the literal window (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

private theorem chartCubeTriangles_centroid_bound (c : Cube) (v : HexVertex) (o : DiagonalPoint)
    (hv : v ∈ cubeProjectionTriangles c) (D : ℝ)
    (hD : (hexL1 (diagProj c) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D) :
    periodDistance true (triangleCenter v) o ≤ D + 8 := by
  obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp hv
  have hp : v = (plaquetteEdge (cubeBoundaryBond c f).1 f.1).1 ∨
      v = (plaquetteEdge (cubeBoundaryBond c f).1 f.1).2 := by
    simpa [projectedPlaquetteTriangles, cubeBoundaryBond] using hf
  obtain ⟨h₁, h₂⟩ := plaquetteEdge_diag_near (cubeBoundaryBond c f).1 f.1 v hp
  have hnear : hexL1 v.1 (diagProj (cubeBoundaryBond c f).1) ≤ 2 := by
    unfold hexL1
    omega
  have hb : hexL1 (diagProj (cubeBoundaryBond c f).1) (diagProj c) ≤ 2 := by
    rcases f with ⟨i, d⟩
    cases d <;> fin_cases i <;> simp [cubeBoundaryBond, diagProj, TiltedIsing.unitVec, hexL1]
  have hsum := hexL1_triangle v.1 (diagProj (cubeBoundaryBond c f).1) (diagProj c)
  have hl := hexL1_triangle v.1 (diagProj c) (⌊o.1⌋, ⌊o.2⌋)
  have hl' : (hexL1 v.1 (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D + 4 := by
    have he : hexL1 v.1 (⌊o.1⌋, ⌊o.2⌋) ≤ hexL1 (diagProj c) (⌊o.1⌋, ⌊o.2⌋) + 4 := by omega
    have hcast : (hexL1 v.1 (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤
        (hexL1 (diagProj c) (⌊o.1⌋, ⌊o.2⌋) : ℝ) + 4 := by exact_mod_cast he
    linarith
  have hf₁ := Int.floor_le o.1
  have hf₂ := Int.floor_le o.2
  have ht₁ := Int.lt_floor_add_one o.1
  have ht₂ := Int.lt_floor_add_one o.2
  have h₁' : |(triangleCenter v).1 - o.1| ≤ |(v.1.1 : ℝ) - ⌊o.1⌋| + 2 := by
    cases h : v.2 <;>
      simp only [triangleCenter, latticePoint, h, Bool.false_eq_true, ite_false, ite_true, Prod.fst_add] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self ((v.1.1 : ℝ) - ⌊o.1⌋), neg_abs_le ((v.1.1 : ℝ) - ⌊o.1⌋)]
  have h₂' : |(triangleCenter v).2 - o.2| ≤ |(v.1.2 : ℝ) - ⌊o.2⌋| + 2 := by
    cases h : v.2 <;>
      simp only [triangleCenter, latticePoint, h, Bool.false_eq_true, ite_false, ite_true, Prod.snd_add] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self ((v.1.2 : ℝ) - ⌊o.2⌋), neg_abs_le ((v.1.2 : ℝ) - ⌊o.2⌋)]
  have ht := (periodDistance_comparison true (triangleCenter v) o).2
  change periodDistance true (triangleCenter v) o ≤ |(triangleCenter v).1 - o.1| +
    |(triangleCenter v).2 - o.2| at ht
  unfold hexL1 at hl'
  push_cast at hl'
  linarith

/-- Recover the actual planar expanded faces of a paired atom from the
window. The larger diagonal ball used for injectivity only bounds the
chart sheet; agreement of the references is required on the literal
window patch used for the atom pairing. -/
theorem interfaceAtomChartSwap_expanded_subset_of_window
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {F : Set OrientedReferenceFace} {hψF : F ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}
    {z : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (A : InterfaceAtomChartSwap ch ch' F hψF o r z z')
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (hz : interfacePerturbedExpandedPattern z ⊆ W)
    (hφF : F ⊆ orientedReferenceFaces φ.1)
    (hWF : (W : Set _) ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (D : ℝ) (hn : 6 * (D + 8) < (n : ℝ))
    (hF : ∀ v ∈ projectedFootprintTriangleSupport F, periodDistance true (triangleCenter v) o ≤ D + 8)
    (hD : ∀ c ∈ ch.W, (hexL1 (diagProj c) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D) :
    interfacePlanarExpandedAtomFaces A.history ⊆ F := by
  have hOld : (⋃ d, A.history.assignedFootprint d) ⊆ F := by
    apply Set.iUnion_subset
    rintro (C | d)
    · intro q hq
      obtain ⟨d, _, hd⟩ := Set.mem_iUnion₂.mp hq
      exact A.lowerFootprint d hd
    · exact A.verticalFootprint d
  have hImg := interfaceAtom_expanded_orbits_of_copy_and_footprint ch A.history A.lowerConfined
    A.verticalConfined z A.leftCopy _ (interfaceAtomChartSwap_old_orbits A).1
  have hIm : (interfacePerturbedExpandedPattern z : Set _) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfacePlanarExpandedAtomFaces A.history := by
    rw [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
    exact hImg
  intro q hq
  have hqW : quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈ W := by
    apply hz
    change quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q ∈
      (interfacePerturbedExpandedPattern z : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    rw [hIm]
    exact ⟨q, hq, rfl⟩
  obtain ⟨s, hs, he⟩ := hWF hqW
  obtain ⟨hqφ, v, hv, hvin⟩ := hq
  have hvb : periodDistance true (triangleCenter v) o ≤ D + 8 := by
    rcases hvin with (((h | h) | h) | h)
    · obtain ⟨p, hp, hvp⟩ := h
      exact hF v ⟨p, hOld hp, hvp⟩
    · obtain ⟨c, hc, hvc⟩ := h
      have hcW : c ∈ ch.W := A.lowerConfined (by
        simp only [SosFinitePlanarHistory.modificationWindow, Finset.mem_union]
        apply Or.inl
        apply Or.inl
        apply Or.inl
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset] using hc)
      exact chartCubeTriangles_centroid_bound c v o hvc D (hD c hcW)
    · obtain ⟨c, hc, hvc⟩ := h
      have hcW : c ∈ ch.W := A.lowerConfined (by
        simp only [SosFinitePlanarHistory.modificationWindow, Finset.mem_union]
        apply Or.inl
        apply Or.inl
        apply Or.inr
        simpa only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset] using hc)
      exact chartCubeTriangles_centroid_bound c v o hvc D (hD c hcW)
    · obtain ⟨c, hc, hvc⟩ := h
      have hcW : c ∈ ch.W := by
        by_contra hn
        exact hc (interface_off_window ch A.history A.lowerConfined A.verticalConfined c hn)
      exact chartCubeTriangles_centroid_bound c v o hvc D (hD c hcW)
  let π := quotientHex (diagonalLattice n a b)
  have hvt := quotientHex_mem_interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) q.1 v hv
  have hsv : π v ∈ quotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) s.1 := by
    rw [← interfaceQuotientPlaquetteTriangles_mk (n := n) (Θ₁ := a) (Θ₂ := b) s.1]
    change π v ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b)
      (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) s).1
    rw [congrArg Prod.fst he]
    exact hvt
  have hsv' : π v = π (plaquetteEdge s.1.1 s.1.2).1 ∨ π v = π (plaquetteEdge s.1.1 s.1.2).2 := by
    simpa [π, quotientPlaquetteTriangles] using hsv
  have hsame (t : HexVertex)
      (ht : t = (plaquetteEdge s.1.1 s.1.2).1 ∨ t = (plaquetteEdge s.1.1 s.1.2).2)
      (he : π v = π t) : q = s := by
    have hvt := quotientHex_injOn_centerBall (Θ₁ := a) (Θ₂ := b) o (D + 8) hn hvb
      (hF t ⟨s, hs, ht⟩) he
    let Φ := planarHistory_reference φ hφ
    have hm := Φ.isPerfectMatching
    obtain ⟨e, _, hunique⟩ := hm.2 v
    have hqedge : plaquetteEdge q.1.1 q.1.2 = e :=
      hunique _ ⟨planarHistory_faceTile_mem_tiling φ hφ q hqφ,
        by simpa [projectedPlaquetteTriangles] using hv⟩
    have hsedge : plaquetteEdge s.1.1 s.1.2 = e :=
      hunique _ ⟨planarHistory_faceTile_mem_tiling φ hφ s (hφF hs), hvt.symm ▸ ht⟩
    exact orientedReferenceFaces_projection_injOn φ hφ hqφ (hφF hs) (hqedge.trans hsedge.symm)
  rcases hsv' with hv' | hv'
  · exact (hsame _ (Or.inl rfl) hv').symm ▸ hs
  · exact (hsame _ (Or.inr rfl) hv').symm ▸ hs

end
end TiltedIsing.Impl.Interface
