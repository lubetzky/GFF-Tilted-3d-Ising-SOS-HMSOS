-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartRetention
import TiltedIsing.Impl.Sos.PlanarHistoryTubeBounds
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCarrierOrbits

/-! # A finite common patch containing all witness tubes

Agreement of the lifted references on a larger centroid ball provides the
finite tile patch and the injective physical face patch used for the actual
enlargement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem chartFaceOrbit_injOn_of_tile_injOn
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1)
    (h : Set.InjOn (projectPeriodicTile n a b) (SosLocalPlanarHistory.faceTile '' A)) :
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A := by
  intro q hq s hs he
  have ht : faceTile n a b q = faceTile n a b s := by
    obtain ⟨p, rfl⟩ := planarHistory_faceOrbit_eq_period n a b q s he
    exact faceTile_translate hφ (hA hs) ⟨p, rfl⟩
  exact orientedReferenceFaces_projection_injOn φ hφ (hA hq) (hA hs)
    (h ⟨q, hq, rfl⟩ ⟨s, hs, rfl⟩ ht)

/-- A common reference ball with radius `r + R + 9` around the input faces
supplies all enlarged tiles. Both triangle incidences are in the ball
with radius `r + R + 10`, so both charts embed the full patch. -/
theorem interfaceChartTubePatch_exists_of_ball
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace) (hP : P ⊆ orientedReferenceFaces φ.1)
    (o : DiagonalPoint) (r R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ q ∈ P, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r)
    (hcommon : ∀ q ∈ orientedReferenceFaces φ.1,
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r + R + 9 →
      q ∈ orientedReferenceFaces ψ.1)
    (hn : 6 * (r + R + 10) < (n : ℝ)) (hn' : 6 * (r + R + 10) < (n' : ℝ)) :
    ∃ (Q : Finset (HexVertex × HexVertex)) (A : Set OrientedReferenceFace),
      A ⊆ orientedReferenceFaces φ.1 ∧ A ⊆ orientedReferenceFaces ψ.1 ∧ P ⊆ A ∧
      (Q : Set (HexVertex × HexVertex)) = SosLocalPlanarHistory.faceTile '' A ∧
      (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
      (Q : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage ψ.1 ∧
      Set.InjOn (projectPeriodicTile n a b) (Q : Set (HexVertex × HexVertex)) ∧
      Set.InjOn (projectPeriodicTile n' a' b') (Q : Set (HexVertex × HexVertex)) ∧
      Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A ∧
      Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A ∧
      tilingClosure (surfacePlaquetteImage φ.1)
        (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) R) ⊆
          (Q : Set (HexVertex × HexVertex)) ∧
      ∀ v ∈ projectedFootprintTriangleSupport A,
        periodDistance true (triangleCenter v) o ≤ r + R + 10 := by
  let C := {e ∈ surfacePlaquetteImage φ.1 |
    periodDistance true (triangleCenter e.1) o ≤ r + R + 9}
  let A := {q ∈ orientedReferenceFaces φ.1 | SosLocalPlanarHistory.faceTile q ∈ C}
  have hA : A ⊆ orientedReferenceFaces φ.1 := fun _ h => h.1
  have hA' : A ⊆ orientedReferenceFaces ψ.1 := fun q h => hcommon q h.1 h.2.2
  have heq : SosLocalPlanarHistory.faceTile '' A = C := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact hq.2
    · intro e he
      obtain ⟨⟨b, hb⟩, heq⟩ := he.1
      let q : OrientedReferenceFace := (b, true)
      have hq : q ∈ orientedReferenceFaces φ.1 := by
        refine ⟨?_, hb.1⟩
        change φ.1 b.1 ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2)
        rw [hb.1, hb.2]
        decide
      have htile : SosLocalPlanarHistory.faceTile q = e := heq
      exact ⟨q, ⟨hq, htile.symm ▸ he⟩, htile⟩
  have hC : C ⊆ surfacePlaquetteImage φ.1 := fun _ h => h.1
  have hC' : C ⊆ surfacePlaquetteImage ψ.1 := by
    rw [← heq]
    rintro _ ⟨q, hq, rfl⟩
    exact planarHistory_faceTile_mem_tiling ψ hψ q (hA' hq)
  have hPA : P ⊆ A := fun q hq => ⟨hP hq, planarHistory_faceTile_mem_tiling φ hφ q (hP hq),
    by linarith [hb q hq]⟩
  have hPC : SosLocalPlanarHistory.faceTile '' P ⊆ C := heq ▸ Set.image_mono hPA
  have hbC (e : HexVertex × HexVertex) (he : e ∈ C) :
      periodDistance true (triangleCenter e.1) o ≤ r + R + 10 ∧
      periodDistance true (triangleCenter e.2) o ≤ r + R + 10 := by
    have hfirst : periodDistance true (triangleCenter e.1) o ≤ r + R + 9 := he.2
    have hadj := (planarHistory_reference φ hφ).isPerfectMatching.1 e (hC he)
    have hs := honeycomb_triangleCenter_step hadj
    have ht := periodDistance_diagonal_triangle (triangleCenter e.2) (triangleCenter e.1) o
    exact ⟨by linarith, by linarith⟩
  have hi := planarHistory_tileProjection_injOn_centroidBall (Θ₁ := a) (Θ₂ := b) (planarHistory_reference φ hφ) C hC
    o (r + R + 10) hn hbC
  have hi' := planarHistory_tileProjection_injOn_centroidBall (Θ₁ := a') (Θ₂ := b') (planarHistory_reference ψ hψ) C hC'
    o (r + R + 10) hn' hbC
  have hfinite : C.Finite := (Set.toFinite (projectPeriodicTile n a b '' C)).of_finite_image hi
  let Q := hfinite.toFinset
  have hQ : (Q : Set (HexVertex × HexVertex)) = C := hfinite.coe_toFinset
  have hJfin := hfinite.subset hPC
  let J := hJfin.toFinset
  have hJ : (J : Set (HexVertex × HexVertex)) = SosLocalPlanarHistory.faceTile '' P := hJfin.coe_toFinset
  have htube : tilingClosure (surfacePlaquetteImage φ.1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) R) ⊆ C := by
    rw [← hJ]
    intro e he
    have hp := planarHistory_tube_centroid_bounds (planarHistory_reference φ hφ) J
      (hJ.symm ▸ hPC.trans hC) o r R
      (fun g hg => by
        obtain ⟨q, hq, rfl⟩ := hJ ▸ (show g ∈ (J : Set (HexVertex × HexVertex)) from hg)
        exact hb q hq) e he
    exact ⟨he.1, hp.1.le⟩
  refine ⟨Q, A, hA, hA', hPA, hQ.trans heq.symm, hQ.symm ▸ hC, hQ.symm ▸ hC',
    hQ.symm ▸ hi, hQ.symm ▸ hi', chartFaceOrbit_injOn_of_tile_injOn hφ A hA (heq.symm ▸ hi),
    chartFaceOrbit_injOn_of_tile_injOn hψ A hA' (heq.symm ▸ hi'), hQ.symm ▸ htube, ?_⟩
  rintro v ⟨q, hq, h | h⟩
  · exact h.symm ▸ (hbC _ hq.2).1
  · exact h.symm ▸ (hbC _ hq.2).2

/-- Retention on the actual copied histories agrees with only a common
reference ball in place of separate assumptions on the tube patches. -/
theorem interfacePlanarWindowClass_iff_of_chart_swap_ball
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces (interfaceReferenceSurface M').1)
    (o : DiagonalPoint) (r : ℝ), 0 ≤ r → 0 ≤ historyRadius β →
    6 * (r + historyRadius β + 10) < (n : ℝ) →
    6 * (r + historyRadius β + 10) < (n' : ℝ) →
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference
        (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)))
      (hP₀ : ∀ d, H.lower.assignedFootprint d ⊆ P)
      (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
      (hH : H.ConfinedTo ch.W),
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference
      (interfaceReferenceSurface M') (sosPhysicalImageReference_monotone M')) H P hP₀ hψP hD
    ∀ (_hH' : H'.ConfinedTo ch'.W),
    B = interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2) →
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    (∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) →
    (P ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1) →
    (∀ q ∈ P, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
    (∀ q ∈ orientedReferenceFaces (interfaceReferenceSurface M).1,
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤
        r + historyRadius β + 9 →
      q ∈ orientedReferenceFaces (interfaceReferenceSurface M').1) →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (F : Set OrientedReferenceFace),
    (F ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1) →
    (∀ q ∈ F, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
    (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
    (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    (H ∈ InterfacePlanarWindowClass ch (interfaceWitnessEnlargement U β M) W ↔
      H' ∈ InterfacePlanarWindowClass ch' (interfaceWitnessEnlargement V β M') W') := by
  obtain ⟨β₀, hβ₀⟩ := interfacePlanarWindowClass_iff_of_chart_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' M M' B B' ch ch' P hψP o r hr hR hn hn'
    H hP₀ hD hH H' hH' hB e paired hclosed hφP hball hcommon hs hs' F hφF hballF W W' hW hW'
  let P₀ := P ∪ F
  have hPsub : P ⊆ P₀ := fun _ h => Or.inl h
  have hFsub : F ⊆ P₀ := fun _ h => Or.inr h
  have hbase : P₀ ⊆ orientedReferenceFaces (interfaceReferenceSurface M).1 :=
    Set.union_subset hφP hφF
  have hPball (q : OrientedReferenceFace) (hq : q ∈ P₀) :
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r :=
    hq.elim (hball q) (hballF q)
  obtain ⟨Q, A, hA, hA', hP₀A, hQA, hQ, hQ', hi, hi', hAi, hAi', htube, _⟩ :=
    interfaceChartTubePatch_exists_of_ball (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
      (interfaceReferenceSurface M') (sosPhysicalImageReference_monotone M') P₀ hbase o r
      (historyRadius β) hR hPball hcommon hn hn'
  have hPA := hPsub.trans hP₀A
  have hcenters := Set.image_mono
    (f := lozengeCenter) (Set.image_mono (f := SosLocalPlanarHistory.faceTile) hPsub)
  have htubeP : tilingClosure (surfacePlaquetteImage (interfaceReferenceSurface M).1)
      (triangularBallUnion (lozengeCenter '' (SosLocalPlanarHistory.faceTile '' P)) (historyRadius β)) ⊆
        (Q : Set (HexVertex × HexVertex)) := by
    intro g hg
    apply htube
    refine ⟨hg.1, lt_of_lt_of_le hg.2 ?_⟩
    unfold diagonalArea
    apply mul_le_mul_of_nonneg_left _ (zero_le)
    apply MeasureTheory.measure_mono
    rintro x ⟨hx, y, hy, hxy⟩
    exact ⟨hx, y, hcenters hy, hxy⟩
  exact hβ₀ β hβ M M' B B' ch ch' P hψP o r hr (by linarith) (by linarith)
    H hP₀ hD hH hH' hB e paired hclosed Q hQ hQ' hi hi'
    (hQA.symm ▸ Set.image_mono hPA) htubeP (hAi.mono hPA) (hAi'.mono hPA) hs hs'
    A hA hA' hQA.subset hPA hAi hAi' F (hFsub.trans hP₀A) W W' hW hW'

end
end TiltedIsing.Impl.Interface
