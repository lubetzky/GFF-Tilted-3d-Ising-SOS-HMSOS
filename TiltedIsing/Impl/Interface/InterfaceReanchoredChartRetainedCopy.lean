-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartExpandedRecovery
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartWindowLocalization

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartTubePatch

/-! # Transport the actual retained complete history

Starting from a retained history, localize its canonical isolated atoms,
recover their three assigned footprints and expanded closure, and apply
the actual finite window test to their swap (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- A retained complete history stays retained under the planar swap on
two embedded copies of the same window. The chart pairing is constructed
from the canonical atoms of the actual source history. -/
theorem interfacePlanarWindowClass_swap_mem_of_reference_window_chart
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
      6 * (D + 8) < (n : ℝ) →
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
    ∀ (W : Finset (InterfaceFaceOf n a b)) (W' : Finset (InterfaceFaceOf n' a' b')),
      (W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F →
      (W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F →
    ∀ (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
      (hL : ∀ d, H.lower.assignedFootprint d ⊆ F)
      (hV : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ F),
      H ∈ InterfacePlanarWindowClass ch (interfaceWitnessEnlargementAtReference (φ := φ) U β) W →
      interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H F hL hψF hV ∈
        InterfacePlanarWindowClass ch' (interfaceWitnessEnlargementAtReference (φ := ψ) V β) W' := by
  obtain ⟨β₀, hβ₀⟩ := interfacePlanarWindowClass_iff_of_reference_swap_ball U V
  refine ⟨β₀, ?_⟩
  intro β hβ n a b n' a' b' φ hφ ψ hψ c hc hc1 ha hb ha' hb' L R ω hω0 hω hn hn'
    ch ch' o r D hr hR hnD ht ht' hs hs' hD F hφF hψF hbox hball htri hcommon W W' hW hW'
    H hL hV hmem
  obtain ⟨hH, X, hX⟩ := hmem
  let Z := interfaceCopyHistory ch H hH.1 hH.2
  let B := interfaceHistoryAtoms Z
  have hcover : ∀ T, EnlargedGas.mixedFamilyPattern interfacePerturbedExpandedPattern T ⊆
      interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β T := interfaceWitnessEnlargementAtReference_cover U β
  have hWbox (q : InterfaceFaceOf n a b) (hq : q ∈ W) :
      ∃ f ∈ orientedReferenceFaces φ.1, f.1.1 ∈ planarHistory_cubeBox L R ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) f = q := by
    have hq' : q ∈ (W : Set (InterfaceFaceOf n a b)) := hq
    rw [hW] at hq'
    obtain ⟨f, hf, he⟩ := hq'
    exact ⟨f, hφF hf, hbox f hf, he⟩
  have hBX : B = X.1.1 :=
    (congrArg interfaceHistoryAtoms hX).symm.trans
      (congrArg Subtype.val ((interfaceBudgetCompatibleCollectionHistoryEquiv W).left_inv X.1))
  have hExp (z : @InterfaceProposedGroupHistory n a b φ hφ) (hz : z ∈ B) : interfacePerturbedExpandedPattern z ⊆ W :=
    interfaceWindowHistory_expandedPattern_subset _ hcover W X z (hX.symm ▸ hz)
  have hLoc (z : ↥B) : InterfaceHistoryLocalized z.1.history ch :=
    interfaceWindowHistory_atoms_localized_box c hc hc1 ha hb L R ω hω0 hω hn
      _ hcover W hWbox X z.1 (hBX ▸ z.2)
  have hbox' (q : OrientedReferenceFace) (hq : q ∈ F) :
      q.1.1 ∈ planarHistory_cubeBox (interfaceBoxLower L ω) (interfaceBoxUpper R ω) := by
    have hp := (planarHistory_mem_cubeBox L R q.1.1).mp (hbox q hq)
    apply (planarHistory_mem_cubeBox _ _ q.1.1).mpr
    intro j
    fin_cases j
    · change interfaceBoxLower L ω 0 ≤ cubeCoord q.1.1 0 ∧ cubeCoord q.1.1 0 ≤ interfaceBoxUpper R ω 0
      simpa only [interfaceBoxLower_zero, interfaceBoxUpper_zero] using hp 0
    · change interfaceBoxLower L ω 1 ≤ cubeCoord q.1.1 1 ∧ cubeCoord q.1.1 1 ≤ interfaceBoxUpper R ω 1
      simpa only [interfaceBoxLower_one, interfaceBoxUpper_one] using hp 1
    · change interfaceBoxLower L ω 2 ≤ cubeCoord q.1.1 2 ∧ cubeCoord q.1.1 2 ≤ interfaceBoxUpper R ω 2
      rw [interfaceBoxLower_two, interfaceBoxUpper_two]
      obtain ⟨hl, hu⟩ := hp 2
      omega
  obtain ⟨B', e, paired⟩ := interfaceFamilyChartSwap_exists_of_window
    c hc hc1 ha hb ha' hb' (interfaceBoxLower L ω) (interfaceBoxUpper R ω)
    (((3 * ω + 2 : ℤ)) : ℝ) (interfaceEnlargedBox_width L R ω hω0 hω)
    (interfaceEnlargedBox_small c n ω hω0 hn) (interfaceEnlargedBox_small c n' ω hω0 hn')
    B W hExp F hφF hψF hbox' hW.subset o r hball hLoc
  let K := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H F hL hψF hV
  have hK : K.ConfinedTo ch'.W := by
    constructor
    · change (H.lower.rebase (planarHistory_reference ψ hψ) F hL hψF).modificationWindow ⊆ ch.W
      have he := H.lower.rebase_modificationWindow (planarHistory_reference ψ hψ) F hL hψF
      exact he.symm ▸ hH.1
    · intro d hd x hx
      change d ∈ interfacePlanarSwap_family H F hL hψF hV at hd
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hd
      by_contra hne
      have he := Set.ext_iff.mp (interfacePlanarSwap_defect_changes (ψ := planarHistory_reference ψ hψ) H F hL hψF s (hV s)) x
      exact he.mp hne (hH.2 s.1 s.2 x hx)
  apply (hβ₀ β hβ φ hφ ψ hψ B B' ch ch' F hψF o r hr hR ht ht' H hL hV hH hK rfl e
    (fun z => ⟨(paired z).choose⟩) (fun z I => ?_) hφF hball hcommon hs hs'
    F hφF hball W W' hW hW').mp ⟨hH, X, hX⟩
  exact interfaceAtomChartSwap_expanded_subset_of_window I W (hExp z.1 z.2) hφF hW.subset D hnD htri hD

end
end TiltedIsing.Impl.Interface
