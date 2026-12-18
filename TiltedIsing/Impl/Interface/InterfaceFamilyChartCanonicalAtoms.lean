-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartCompatibility
public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness
import TiltedIsing.Impl.Interface.InterfacePlanarSwapChanges

/-! # Canonical atom decomposition of the swapped complete history

The final spin changes of an insertion are the union of its atoms' changes.
The final spin state recovers all three stages by sorting. This identifies
the target decomposition without separately choosing isolated histories
(the proof of Lemma 3.24 [`lem:interface-components`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem chartCompleteHistory_eq_of_interface
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X Y : CompleteInterfaceHistory n a b φ hφ) (hI : X.interface = Y.interface) : X = Y := by
  have hF : X.lower.finalSurface = Y.lower.finalSurface :=
    X.verticalTetris.symm.trans ((congrArg (tetris 2) hI).trans Y.verticalTetris)
  have hH : X.lower.intermediate = Y.lower.intermediate :=
    X.lower.innerTetris.symm.trans ((congrArg (tetris 1) hF).trans Y.lower.innerTetris)
  have hL := sosSmallLocality_history_eq_of_surfaces_eq X.lower Y.lower hH hF
  exact interfaceBudgetCompleteHistory_ext X Y hL
    (sosSmallLocality_axisFamily_heq_of_patch_eq hF 2 X.verticalDefects Y.verticalDefects
      X.verticalSeparated Y.verticalSeparated X.verticalNonempty Y.verticalNonempty
      (X.interfaceIsPatch.symm.trans (hI.trans Y.interfaceIsPatch))) hI

private theorem chartAtomOwns_of_change
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (G : @InterfaceProposedGroupHistory n a b φ hφ) (c : Cube) (hc : G.history.interface c ≠ φ.1 c) :
    InterfaceAtomOwns G (axisPlanePoint 2 c) := by
  have outer (h : G.history.lower.intermediate c ≠ φ.1 c) :
      InterfaceAtomOwns G (axisPlanePoint 2 c) := by
    by_cases ho : ∃ d ∈ G.history.lower.outerDefects, AxisCovers 0 d c
    · obtain ⟨d, hd, hco⟩ := ho
      rw [completeHistory_intermediate_of_cover G.history d hd c hco] at h
      exact interfaceAtomOwns_of_outer_change G d hd c h
    · push Not at ho
      exact (h (completeHistory_intermediate_of_no_cover G.history c ho)).elim
  by_cases hv : ∃ d ∈ G.history.verticalDefects, AxisCovers 2 d c
  · obtain ⟨d, hd, hcv⟩ := hv
    exact interfaceAtomOwns_of_vertical_cover G d hd c hcv
  push Not at hv
  rw [completeHistory_interface_of_no_cover G.history c hv] at hc
  by_cases hi : ∃ d ∈ G.history.lower.innerDefects, AxisCovers 1 d c
  · obtain ⟨d, hd, hci⟩ := hi
    by_cases hdi : d.configuration c ≠ G.history.lower.intermediate c
    · exact interfaceAtomOwns_of_inner_change G d hd c hdi
    rw [completeHistory_final_of_cover G.history d hd c hci, not_ne_iff.mp hdi] at hc
    exact outer hc
  · push Not at hi
    rw [completeHistory_final_of_no_cover G.history c hi] at hc
    exact outer hc

private theorem chartCompose_changes
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (W : Finset (InterfaceFaceOf n a b))
    (S : @InterfaceCompatibleComponentCollection n a b φ hφ W) (c : Cube) :
    (interfaceBudgetComposeHistory W S).interface c ≠ φ.1 c ↔
      ∃ z : ↥S.1, z.1.history.interface c ≠ φ.1 c := by
  constructor
  · intro hc
    by_cases h : ∃ G ∈ S.1, InterfaceAtomOwns G (axisPlanePoint 2 c)
    · obtain ⟨G, hG, hown⟩ := h
      exact ⟨⟨G, hG⟩, (interfaceCompose_interface_eq_of_owner W S G hG c hown) ▸ hc⟩
    · push Not at h
      exact (hc (interfaceCompose_interface_eq_of_no_owner W S c h)).elim
  · rintro ⟨z, hz⟩
    rwa [interfaceCompose_interface_eq_of_owner W S z.1 z.2 c (chartAtomOwns_of_change z.1 c hz)]

private theorem chartCopy_changes
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hH : H.ConfinedTo ch.W) (c : Cube) :
    (interfaceCopyHistory ch H hH.1 hH.2).interface c ≠ φ.1 c ↔
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n a b) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b) '' {d | H.interface.1 d ≠ φ.1 d} := by
  let π := (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b)
  let f := sosSmallLocality_surfaceSpin φ
  let σ := interfaceLocalInterface ch H hH.1 hH.2
  have hi : Set.InjOn π (ch.W : Set Cube) := ch.inj.mono ch.sheet_subset
  change π c ∈ {q | (LocalCopy.copy π f (ch.W : Set Cube) σ).1 q ≠ f q} ↔
    π c ∈ π '' {d | σ.1 d ≠ f (π d)}
  rw [LocalCopy.copy_disagreement_support π f (ch.W : Set Cube) hi σ]

/-- The target atoms obtained by swapping all isolated source atoms are
exactly the canonical atoms of the swapped complete history. -/
theorem interfaceCopyHistory_atoms_eq_of_chart_swap
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hH : H.ConfinedTo ch.W)
    (o : DiagonalPoint) (r : ℝ) :
    let H' := interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) H P hP hψP hD
    ∀ (hH' : H'.ConfinedTo ch'.W) (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)),
    let B := interfaceHistoryAtoms (interfaceCopyHistory ch H hH.1 hH.2)
    ∀ (e : ↥B ≃ ↥B'),
    (∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1)) →
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P →
    interfaceHistoryAtoms (interfaceCopyHistory ch' H' hH'.1 hH'.2) = B' := by
  intro H' hH' B' B e paired hi
  let X := interfaceCopyHistory ch H hH.1 hH.2
  let X' := interfaceCopyHistory ch' H' hH'.1 hH'.2
  let W := interfacePositiveBudgetReferencePatch n a b φ
  let W' := interfacePositiveBudgetReferencePatch n' a' b' ψ
  let S := interfaceBudgetDecomposeCollection W X (interfacePositiveBudget_historyFootprintsInReference X)
  have hB : InterfaceAtomsCompatible B := S.2.2
  have hB' : InterfaceAtomsCompatible B' := hB.of_chart_swap e paired hi
  let S' : @InterfaceCompatibleComponentCollection n' a' b' ψ hψ W' :=
    ⟨B', fun z _ => by
      rw [show (W' : Set _) = interfaceQuotientFaces n' a' b' ψ.1 from
        interfacePositiveBudgetReferencePatch_coe n' a' b' ψ]
      exact Set.image_mono (interfacePositiveBudget_groupFootprint_subset_reference z), hB'⟩
  let A (z : ↥B) := Classical.choice (paired z)
  let Δ := {c | H.interface.1 c ≠ φ.1 c}
  let δ (z : ↥B) := {c | (A z).history.interface.1 c ≠ φ.1 c}
  let π := (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b)
  let π' := (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n' a' b')
  have hsrc (z : ↥B) (c : Cube) : z.1.history.interface c ≠ φ.1 c ↔ π c ∈ π '' δ z := by
    rw [(A z).leftCopy]
    exact chartCopy_changes ch (A z).history ⟨(A z).lowerConfined, (A z).verticalConfined⟩ c
  have hdst (z : ↥B) (c : Cube) : (e z).1.history.interface c ≠ ψ.1 c ↔ π' c ∈ π' '' δ z := by
    rw [(A z).rightCopy]
    have he := chartCopy_changes ch'
      (interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ) (A z).history P
        (A z).lowerFootprint hψP (A z).verticalFootprint)
      ⟨(A z).lowerConfined', (A z).verticalConfined'⟩ c
    rw [show {d | (interfacePlanarSwap_history (ψ := planarHistory_reference ψ hψ)
        (A z).history P (A z).lowerFootprint hψP (A z).verticalFootprint).interface.1 d ≠ ψ.1 d} =
        δ z from interfacePlanarSwap_complete_changes (A z).history P (A z).lowerFootprint
          hψP (A z).verticalFootprint] at he
    exact he
  have hclosed (K : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
      (hK : K.ConfinedTo ch.W) : {c | K.interface.1 c ≠ φ.1 c} ⊆ (ch.W : Set Cube) :=
    fun c hc => by_contra fun hout => hc (interface_off_window ch K hK.1 hK.2 c hout)
  have heq : π '' Δ = π '' (⋃ z, δ z) := by
    ext q
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← chartCopy_changes ch H hH c]
    have hc := chartCompose_changes W S c
    rw [interfaceBudgetComposeDecompose_history] at hc
    rw [hc]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨d, hd, he⟩ := (hsrc z c).mp hz
      exact ⟨d, Set.mem_iUnion.mpr ⟨z, hd⟩, he⟩
    · rintro ⟨d, hd, he⟩
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hd
      exact ⟨z, (hsrc z c).mpr ⟨d, hz, he⟩⟩
  have hΔ : Δ = ⋃ z, δ z :=
    ((ch.inj.mono ch.sheet_subset).image_eq_image_iff (hclosed H hH)
      (Set.iUnion_subset (fun z => hclosed (A z).history ⟨(A z).lowerConfined, (A z).verticalConfined⟩))).mp heq
  have hcomp : interfaceBudgetComposeHistory W' S' = X' := by
    apply chartCompleteHistory_eq_of_interface
    funext c
    have hc := chartCompose_changes W' S' c
    have hcopy := chartCopy_changes ch' H' hH' c
    rw [show {d | H'.interface.1 d ≠ ψ.1 d} = Δ from
      interfacePlanarSwap_complete_changes H P hP hψP hD, hΔ] at hcopy
    have hs : (interfaceBudgetComposeHistory W' S').interface c ≠ ψ.1 c ↔ X'.interface c ≠ ψ.1 c := by
      rw [hc, hcopy]
      constructor
      · rintro ⟨z', hz'⟩
        obtain ⟨z, rfl⟩ := e.surjective z'
        obtain ⟨d, hd, he⟩ := (hdst z c).mp hz'
        exact ⟨d, Set.mem_iUnion.mpr ⟨z, hd⟩, he⟩
      · rintro ⟨d, hd, he⟩
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hd
        exact ⟨e z, (hdst z c).mpr ⟨d, hz, he⟩⟩
    generalize h₁ : (interfaceBudgetComposeHistory W' S').interface c = x at hs ⊢
    generalize h₂ : X'.interface c = y at hs ⊢
    generalize h₃ : ψ.1 c = p at hs
    cases x <;> cases y <;> cases p <;> simp_all
  change interfaceHistoryAtoms X' = B'
  rw [← hcomp]
  exact congrArg Subtype.val (interfaceBudgetDecomposeCompose_collection W' S')

end
end TiltedIsing.Impl.Interface
