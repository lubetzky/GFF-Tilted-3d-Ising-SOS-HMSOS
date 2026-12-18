-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Interface.InterfacePlanarHistoryUniqueness

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartRetainedCopy

/-! # Retention in both directions on a common embedded window -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The actual complete histories retained in two copies of the same
window correspond in both directions under the planar swap. -/
theorem interfacePlanarWindowClass_swap_iff_of_reference_window_chart
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ {n a b n' a' b' : ℕ+}
      (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1),
    ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
      (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
      (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b')
      (L R : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω) (hω : ∀ j, R j - L j ≤ ω)
      (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ)),
    let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L R ω hω0 hω hn
    let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L R ω hω0 hω hn'
    ∀ (o : DiagonalPoint) (r D : ℝ), 0 ≤ r → 0 ≤ historyRadius β →
      6 * (D + 8) < (n : ℝ) → 6 * (D + 8) < (n' : ℝ) →
      6 * (r + historyRadius β + 10) < (n : ℝ) →
      6 * (r + historyRadius β + 10) < (n' : ℝ) →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n a b →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n' a' b' →
      (∀ x ∈ ch.W, (hexL1 (diagProj x) (⌊o.1⌋, ⌊o.2⌋) : ℝ) ≤ D) →
    ∀ (F : Set OrientedReferenceFace) (_hφF : F ⊆ orientedReferenceFaces φ.1)
      (hψF : F ⊆ orientedReferenceFaces ψ.1),
      (∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L R) →
      (∀ q ∈ F, periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤ r) →
      (∀ v ∈ projectedFootprintTriangleSupport F, periodDistance true (triangleCenter v) o ≤ D + 8) →
      (∀ q ∈ orientedReferenceFaces φ.1,
        periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤
          r + historyRadius β + 9 → q ∈ orientedReferenceFaces ψ.1) →
      (∀ q ∈ orientedReferenceFaces ψ.1,
        periodDistance true (triangleCenter (SosLocalPlanarHistory.faceTile q).1) o ≤
          r + historyRadius β + 9 → q ∈ orientedReferenceFaces φ.1) →
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
      (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
      (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
      (hL : ∀ d, H.lower.assignedFootprint d ⊆ F)
      (hV : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ F),
      (H ∈ InterfacePlanarWindowClass ch (interfaceWitnessEnlargementAtReference (φ := φ) U β) W ↔
      interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H F hL hψF hV ∈
        InterfacePlanarWindowClass ch' (interfaceWitnessEnlargementAtReference (φ := ψ) V β) W') := by
  obtain ⟨β₁, forward⟩ := interfacePlanarWindowClass_swap_mem_of_reference_window_chart U V
  obtain ⟨β₂, backward⟩ := interfacePlanarWindowClass_swap_mem_of_reference_window_chart V U
  refine ⟨max β₁ β₂, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
    ch ch' o r D hr hR hnD hnD' ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon hcommon'
    W W' hW hW' H hL hV
  let K := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H F hL hψF hV
  change H ∈ InterfacePlanarWindowClass ch (interfaceWitnessEnlargementAtReference (φ := φ) U β) W ↔
    K ∈ InterfacePlanarWindowClass ch' (interfaceWitnessEnlargementAtReference (φ := ψ) V β) W'
  constructor
  · exact forward β ((le_max_left β₁ β₂).trans hβ) φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
      o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW' H hL hV
  · intro hK
    have hKL := interfacePlanarSwap_reverse_lower (ψ := planarHistory_reference ψ hψ) H F hL hψF hV
    have hKV := interfacePlanarSwap_reverse_vertical (ψ := planarHistory_reference ψ hψ) H F hL hψF hV
    have h := backward β ((le_max_right β₁ β₂).trans hβ) ψ hψ φ hφ c hc hc1 ha' hb' ha hb
      L R ω hω0 hω hn' hn o r D hr hR hnD' ht' ht hs' hs hD F hψF hφF hbox hball htri
      hcommon' W' W hW' hW K hKL hKV hK
    have he := interfacePlanarSwap_roundtrip (ψ := planarHistory_reference ψ hψ) H F hL hψF hV hφF
    exact he ▸ h

end
end TiltedIsing.Impl.Interface
