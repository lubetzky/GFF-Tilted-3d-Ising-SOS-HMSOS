-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartTubePatch
import TiltedIsing.Impl.Sos.PlanarHistoryTubeBounds
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCarrierOrbits

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartRetention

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

/-- Retention on the actual copied histories agrees with only a common
reference ball in place of separate assumptions on the tube patches. -/
theorem interfacePlanarWindowClass_iff_of_reference_swap_ball
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (P : Set OrientedReferenceFace)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (o : DiagonalPoint) (r : ℝ), 0 ≤ r → 0 ≤ historyRadius β →
    6 * (r + historyRadius β + 10) < (n : ℝ) →
    6 * (r + historyRadius β + 10) < (n' : ℝ) →
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference
        φ hφ))
      (hP₀ : ∀ d, H.lower.assignedFootprint d ⊆ P)
      (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
      (hH : H.ConfinedTo ch.W),
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference
      ψ hψ) H P hP₀ hψP hD
    ∀ (_hH' : H'.ConfinedTo ch'.W),
    B = interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2) →
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    (∀ z : ↥B, ∀ H : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces H.history ⊆ P) →
    (P ⊆ orientedReferenceFaces φ.1) →
    (∀ q ∈ P, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
    (∀ q ∈ orientedReferenceFaces φ.1,
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤
        r + historyRadius β + 9 →
      q ∈ orientedReferenceFaces ψ.1) →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
    historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
    ∀ (F : Set OrientedReferenceFace),
    (F ⊆ orientedReferenceFaces φ.1) →
    (∀ q ∈ F, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
    (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
    (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    (H ∈ InterfacePlanarWindowClass ch (interfaceWitnessEnlargementAtReference (φ := φ) U β) W ↔
      H' ∈ InterfacePlanarWindowClass ch' (interfaceWitnessEnlargementAtReference (φ := ψ) V β) W') := by
  obtain ⟨β₀, hβ₀⟩ := interfacePlanarWindowClass_iff_of_reference_swap U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ B B' ch ch' P hψP o r hr hR hn hn'
    H hP₀ hD hH H' hH' hB e paired hclosed hφP hball hcommon hs hs' F hφF hballF W W' hW hW'
  let P₀ := P ∪ F
  have hPsub : P ⊆ P₀ := fun _ h => Or.inl h
  have hFsub : F ⊆ P₀ := fun _ h => Or.inr h
  have hbase : P₀ ⊆ orientedReferenceFaces φ.1 :=
    Set.union_subset hφP hφF
  have hPball (q : OrientedReferenceFace) (hq : q ∈ P₀) :
      periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r :=
    hq.elim (hball q) (hballF q)
  obtain ⟨Q, A, hA, hA', hP₀A, hQA, hQ, hQ', hi, hi', hAi, hAi', htube, _⟩ :=
    interfaceChartTubePatch_exists_of_ball φ hφ
      ψ hψ P₀ hbase o r
      (historyRadius β) hR hPball hcommon hn hn'
  have hPA := hPsub.trans hP₀A
  have hcenters := Set.image_mono
    (f := lozengeCenter) (Set.image_mono (f := SosLocalPlanarHistory.faceTile) hPsub)
  have htubeP : tilingClosure (surfacePlaquetteImage φ.1)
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
  exact hβ₀ β hβ φ hφ ψ hψ B B' ch ch' P hψP o r hr (by linarith) (by linarith)
    H hP₀ hD hH hH' hB e paired hclosed Q hQ hQ' hi hi'
    (hQA.symm ▸ Set.image_mono hPA) htubeP (hAi.mono hPA) (hAi'.mono hPA) hs hs'
    A hA hA' hQA.subset hPA hAi hAi' F (hFsub.trans hP₀A) W W' hW hW'

end
end TiltedIsing.Impl.Interface
