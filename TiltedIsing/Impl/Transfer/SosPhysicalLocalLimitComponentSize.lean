-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalComponentTailStatement
public import TiltedIsing.Impl.Sos.ColumnCarrierNode
import TiltedIsing.Impl.Sos.MixedEnvelopesFatGeometry

/-! # Large SOS displacement requires a large component

§6.4 [`sec:sos-physical-limit`]. The column carrier pins both stage changes to
one enlarged component. The column-carrier theorem bounds the
displacements of the original history on that component.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface TiltedIsing.Impl.RG SimpleGraph
open scoped Classical
noncomputable section

private theorem patch_eq_of_keep_changed {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
    (hsub : G ⊆ F) (c : Cube)
    (hkeep : ∀ d ∈ F, d.configuration c ≠ τ c → d ∈ G) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ G hG c =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c := by
  by_cases h : combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF c ≠ τ c
  · obtain ⟨d, hd, hneq⟩ := patch_changed_spin_member F hF c h
    have hs := d.supportLiftEq ▸ axisDefectSupport_of_spin_ne i _ _ c hneq
    rw [combineAxisDefectFamily_eq_on_support G hG d (hkeep d hd hneq) c hs,
      combineAxisDefectFamily_eq_on_support F hF d hd c hs]
  · by_contra hne
    have hg : combineAxisDefectFamily n Θ₁ Θ₂ i τ G hG c ≠ τ c := by
      intro hg
      exact hne (hg.trans (not_ne_iff.mp h).symm)
    obtain ⟨d, hd, hdne⟩ := patch_changed_spin_member G hG c hg
    exact h (patch_changed_spin_of_member F hF d (hsub hd) c hdne)

/-- Deleting components that have no spin change on a vertical column
preserves both entire physical columns, §6.4 [`sec:sos-physical-limit`]. -/
theorem sosSelectedTwoStepHistory_eq_on_column
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop)
    (z : Square) (hkeep : ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
      keep ((historyOverlapGraph h).connectedComponentMk d)) (k : ℤ) :
    (sosSelectedTwoStepHistory h keep).intermediate (z.1,z.2,k) = h.intermediate (z.1,z.2,k) ∧
    (sosSelectedTwoStepHistory h keep).finalSurface (z.1,z.2,k) = h.finalSurface (z.1,z.2,k) := by
  let c : Cube := (z.1,z.2,k)
  have hH : sosSelectedIntermediate h keep c = h.intermediate c := by
    rw [h.intermediateIsPatch]
    apply patch_eq_of_keep_changed _ _ _ _ (Finset.filter_subset _ _)
    intro d hd hc
    exact Finset.mem_filter.mpr ⟨hd, hd, hkeep (.inl ⟨d,hd⟩) ⟨k,hc⟩⟩
  refine ⟨hH, ?_⟩
  change combineAxisDefectFamily n Θ₁ Θ₂ 1 (sosSelectedIntermediate h keep)
    (sosSelectedRebasedInnerFamily h keep) (sosSelectedRebasedInnerFamily_separated h keep) c = _
  rw [sosSelectedRebasedInnerFamily_patch_eq h keep]
  unfold sosSelectedFinal
  rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ c hH, h.finalIsPatch]
  apply patch_eq_of_keep_changed _ _ _ _ (Finset.filter_subset _ _)
  intro d hd hc
  exact Finset.mem_filter.mpr ⟨hd, hd, hkeep (.inr ⟨d,hd⟩) ⟨k,hc⟩⟩

/-- The pathwise event inclusion for the physical SOS displacement tail.
Every nonzero large displacement in the stated range requires an
enlarged component through the reference horizontal face with size
at least a fixed multiple of that displacement threshold. -/
theorem sosPhysicalDisplacement_requiresLargeComponent
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
      N ≤ (n : ℕ) → ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
        (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square) (r : ℝ),
        0 < r → r ≤ (n : ℝ) →
        r ≤ (|sosPhysicalDisplacement₁ φ.1 h.intermediate z| : ℝ) +
              |sosPhysicalDisplacement₂ h.intermediate h.finalSurface z| →
        ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
          sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z) ∈
            sosReconstructionPattern B h A ∧
          δ * r ≤ (sosReconstructionPattern B h A).card := by
  obtain ⟨η, hη, hbound⟩ := (sosColumnCarrier_node.2.2 K hK).2
  let δ : ℝ := min (1 / 500) (η / 6)
  refine ⟨δ, lt_min (by norm_num) (by positivity), ?_⟩
  intro β
  obtain ⟨N, hN⟩ := hbound β
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs B φ hφ h z r hr hrn hlarge
  have hc : sosPhysicalDisplacement₁ φ.1 h.intermediate z ≠ 0 ∨
      sosPhysicalDisplacement₂ h.intermediate h.finalSurface z ≠ 0 := by
    by_contra hzero
    push Not at hzero
    simp [hzero.1, hzero.2] at hlarge
    exact (not_le_of_gt hr) hlarge
  obtain ⟨_, _, A, _, hface, _⟩ := sosColumnCarrier_node.1 B h z hc
  let P := sosReconstructionPattern B h A
  refine ⟨A, ?_, ?_⟩
  · simpa only [sosReconstructionPattern, Set.Finite.mem_toFinset] using hface
  by_cases hsmall : 6 * (P.card : ℝ) ≤ η * (n : ℝ)
  · have hsub : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
      intro q hq
      have hm : q ∈ sosEnlargedComponentUnion B h A := by
        simpa only [P, sosReconstructionPattern, Finset.mem_coe, Set.Finite.mem_toFinset] using hq
      obtain ⟨C, _, hqC⟩ := Set.mem_iUnion₂.mp hm
      exact sosEnlargedComponentPattern_subset_reference B h C hqC
    have hconn := sosEnlargedSummand_pattern_connected B _ P
      (sosColumnCarrier_selectedEnlargedSummandIncluded B h A)
    have hdiam : HasFlatDiameter n Θ₁ Θ₂
        (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η * (n : ℝ)) := by
      intro p hp q hq
      obtain ⟨x, y, hx, hy, hxy⟩ := canonicalPattern_diameter_le_six_card P hconn p hp q hq
      exact ⟨x, y, hx, hy, hxy.trans hsmall⟩
    obtain ⟨_, _, _, _, _, _, hbox⟩ := hN n Θ₁ Θ₂ hn hs B φ hφ P hsub hconn hdiam
    have hb := (hbox h A rfl).2 z hface
    unfold sosPhysicalDisplacement₁ sosPhysicalDisplacement₂ at hlarge
    push_cast at hlarge hb
    change _ ≤ (P.card : ℝ)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans (by linarith)
  · have hηr := mul_le_mul_of_nonneg_left hrn hη.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans (by linarith)

end
end TiltedIsing.Impl.Transfer
end
