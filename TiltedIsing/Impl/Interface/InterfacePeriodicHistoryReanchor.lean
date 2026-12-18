-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceHistoryChartReanchor
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationEquiv
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetEquiv
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness

/-! # Diagonal reanchoring of the actual three-stage periodic history -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Translate the two lower stages and the actual vertical family in the
same periodic sector. Together with the translated reference this
preserves the patch equation and the vertical sorting condition. -/
def CompleteInterfaceHistory.diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n a b φ hφ) (K : ℤ) :
    CompleteInterfaceHistory n a b (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ) := by
  refine ⟨sosMixedTranslateHistory K X.lower,
    sosMixedTranslateAxisDefectFamily K X.verticalDefects, ?_, ?_,
    sosMixedLiftTranslateConfiguration K X.interface, ?_, ?_, ?_⟩
  · exact sosMixedTranslateAxisDefectFamily_supportsNonempty K _ X.verticalNonempty
  · exact sosMixedTranslateAxisDefectFamily_separated K _ X.verticalSeparated
  · obtain ⟨M, hM, hb⟩ := X.interfaceAdmissible
    exact ⟨_, sosMixedLiftTranslate_mem_tiltedConfigs n a b M ⟨X.interface, hM⟩ K,
      sosMixedLiftTranslate_bubbleFree n a b M K X.interface hM hb⟩
  · rw [X.interfaceIsPatch]
    exact sosMixedTranslateCombineAxisDefectFamily K _ X.verticalSeparated
  · obtain ⟨M, hM, _⟩ := X.interfaceAdmissible
    rw [sosMixedLiftTranslate_tetris K X.interface
      (hasFiberEnds_of_tiltedConfigs n a b M X.interface hM 2), X.verticalTetris]
    rfl

/-- A complete periodic history over a fixed reference is determined by
its final configuration. Sorting recovers both earlier states and the
actual separated families are determined by the patches. -/
theorem CompleteInterfaceHistory.eq_of_interface
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X Y : CompleteInterfaceHistory n a b φ hφ) (hi : X.interface = Y.interface) :
    X = Y := by
  have hF : X.lower.finalSurface = Y.lower.finalSurface :=
    X.verticalTetris.symm.trans ((congrArg (tetris 2) hi).trans Y.verticalTetris)
  have hH₀ : X.lower.intermediate = Y.lower.intermediate :=
    X.lower.innerTetris.symm.trans ((congrArg (tetris 1) hF).trans Y.lower.innerTetris)
  have hL := sosSmallLocality_history_eq_of_surfaces_eq X.lower Y.lower hH₀ hF
  exact interfaceBudgetCompleteHistory_ext X Y hL
    (sosSmallLocality_axisFamily_heq_of_patch_eq hF 2 X.verticalDefects Y.verticalDefects
      X.verticalSeparated Y.verticalSeparated X.verticalNonempty Y.verticalNonempty
      (X.interfaceIsPatch.symm.trans (hi.trans Y.interfaceIsPatch))) hi

/-- Reanchoring the planar history and chart commutes with copying the
entire periodic history, including its actual vertical defect family. -/
theorem interfaceCopyHistory_diagonal_translate {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1) (K : ℤ)
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hH : H.ConfinedTo ch.W) :
    let d := sosMixedLiftTranslation K
    let J := (planarHistory_reference_diagonal_translate φ hφ K) ▸ H.shift (-d)
    ∃ hJ : J.ConfinedTo (ch.translate d).W,
      interfaceCopyHistory (ch.translate d) J hJ.1 hJ.2 =
        (interfaceCopyHistory ch H hH.1 hH.2).diagonalTranslate K := by
  intro d J
  obtain ⟨hJ, hi⟩ := interfaceCopyHistory_interface_diagonal_translate φ hφ K ch H hH
  refine ⟨hJ, ?_⟩
  let X := interfaceCopyHistory (ch.translate d) J hJ.1 hJ.2
  let Y := (interfaceCopyHistory ch H hH.1 hH.2).diagonalTranslate K
  change X = Y
  have hi : X.interface = Y.interface := hi
  exact CompleteInterfaceHistory.eq_of_interface X Y hi

/-- The diagonal translation reindexes the actual base objects. -/
def CompleteInterfaceHistory.diagonalTranslateBase
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n a b φ hφ) (K : ℤ) :
    InterfaceBaseObject X.lower X.verticalDefects ≃
      InterfaceBaseObject (X.diagonalTranslate K).lower (X.diagonalTranslate K).verticalDefects := by
  let e := sosMixedTranslateAxisDefectEquiv (n := n) (Θ₁ := a) (Θ₂ := b) (i := 2)
    (φ := X.lower.finalSurface) K
  refine Equiv.sumCongr (sosMixedTranslateHistoryComponentEquiv K X.lower)
    (e.subtypeEquiv ?_)
  intro d
  change d ∈ X.verticalDefects ↔
    e d ∈ X.verticalDefects.map (sosMixedTranslateAxisDefectEmbedding K)
  rw [Finset.mem_map]
  exact ⟨fun hd => ⟨d, hd, rfl⟩, fun ⟨c, hc, he⟩ => e.injective he ▸ hc⟩

/-- The reference-face footprint of a base object moves by the same
diagonal vector as its configuration. -/
theorem CompleteInterfaceHistory.diagonalTranslate_assignedFootprint
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n a b φ hφ) (K : ℤ)
    (d : InterfaceBaseObject X.lower X.verticalDefects) :
    interfaceBaseAssignedFootprint (X.diagonalTranslate K).lower
      (X.diagonalTranslate K).verticalDefects (X.diagonalTranslateBase K d) =
      sosMixedTranslateOrientedFace K '' interfaceBaseAssignedFootprint X.lower X.verticalDefects d := by
  cases d with
  | inl C =>
    let g := sosMixedTranslateHistoryOverlapGraphIso K X.lower
    change historyFootprint (sosMixedTranslateHistory K X.lower)
      (g.connectedComponentEquiv C) = sosMixedTranslateOrientedFace K '' historyFootprint X.lower C
    ext q
    simp only [historyFootprint, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hq⟩
      obtain ⟨y, rfl⟩ := g.surjective x
      change q ∈ historyAssignedFootprint (sosMixedTranslateHistory K X.lower)
        (sosMixedTranslateHistoryDefectEquiv K X.lower y) at hq
      rw [← sosMixedTranslateHistoryAssignedFootprint_eq] at hq
      obtain ⟨p, hp, he⟩ := hq
      exact ⟨p, ⟨y,
        SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mp hx, hp⟩, he⟩
    · rintro ⟨p, ⟨y, hy, hp⟩, rfl⟩
      refine ⟨g y, SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hy, ?_⟩
      change _ ∈ historyAssignedFootprint (sosMixedTranslateHistory K X.lower)
        (sosMixedTranslateHistoryDefectEquiv K X.lower y)
      rw [← sosMixedTranslateHistoryAssignedFootprint_eq]
      exact ⟨p, hp, rfl⟩
  | inr d =>
    change axisReferenceFootprint 2 (sosMixedLiftTranslateConfiguration K φ.1)
      (nbhd2 (axisSupportLift 2 (sosMixedAxisSupportTranslate 2 K d.1.support))) = _
    rw [axisSupportLift_translate, sosMixedTranslateNbhd2]
    exact (sosMixedTranslateAxisReferenceFootprint 2 K φ.1 _).symm

/-- The periodic base graph records the same incidences after diagonal
translation of all three stages. -/
def CompleteInterfaceHistory.diagonalTranslateGraph
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n a b φ hφ) (K : ℤ) :
    interfaceBaseOverlapGraph X.lower X.verticalDefects ≃g
      interfaceBaseOverlapGraph (X.diagonalTranslate K).lower
        (X.diagonalTranslate K).verticalDefects where
  toEquiv := X.diagonalTranslateBase K
  map_rel_iff' := by
    intro d e
    change ((X.diagonalTranslateBase K d ≠ X.diagonalTranslateBase K e) ∧
      (interfaceBaseAssignedFootprint (X.diagonalTranslate K).lower
        (X.diagonalTranslate K).verticalDefects (X.diagonalTranslateBase K d) ∩
       interfaceBaseAssignedFootprint (X.diagonalTranslate K).lower
        (X.diagonalTranslate K).verticalDefects (X.diagonalTranslateBase K e)).Nonempty) ↔
      (d ≠ e ∧ (interfaceBaseAssignedFootprint X.lower X.verticalDefects d ∩
        interfaceBaseAssignedFootprint X.lower X.verticalDefects e).Nonempty)
    rw [(X.diagonalTranslateBase K).injective.ne_iff, X.diagonalTranslate_assignedFootprint,
      X.diagonalTranslate_assignedFootprint]
    apply and_congr_right
    intro _
    have hi := (sosMixedTranslateOrientedFaceEquiv K).injective
    constructor
    · rintro ⟨q, ⟨x, hx, rfl⟩, y, hy, he⟩
      exact ⟨x, hx, hi he ▸ hy⟩
    · rintro ⟨q, hq, hr⟩
      exact ⟨_, ⟨q, hq, rfl⟩, q, hr, rfl⟩

/-- Reanchor an isolated actual atom through the full history and its
connected component. -/
def InterfaceProposedGroupHistory.diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    @InterfaceProposedGroupHistory n a b (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ) where
  history := z.history.diagonalTranslate K
  component := (z.history.diagonalTranslateGraph K).connectedComponentEquiv z.component
  everyMemberBelongs := by
    intro d
    obtain ⟨x, rfl⟩ := (z.history.diagonalTranslateGraph K).surjective d
    exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr (z.everyMemberBelongs x)

/-- Distinct isolated atoms remain distinct after reanchoring. -/
theorem InterfaceProposedGroupHistory.diagonalTranslate_injective
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1} (K : ℤ) :
    Function.Injective (fun z : @InterfaceProposedGroupHistory n a b φ hφ => z.diagonalTranslate K) := by
  intro z w he
  have hi := congrArg (fun u => u.history.interface) he
  change sosMixedLiftTranslateConfiguration K z.history.interface =
    sosMixedLiftTranslateConfiguration K w.history.interface at hi
  have hi' := congrArg (sosMixedLiftTranslateConfiguration (-K)) hi
  rw [sosMixedLiftTranslateConfiguration_inverse, sosMixedLiftTranslateConfiguration_inverse] at hi'
  have hh := CompleteInterfaceHistory.eq_of_interface z.history w.history hi'
  rcases z with ⟨X, C, hC⟩
  rcases w with ⟨Y, D, hD⟩
  dsimp only at hh
  subst Y
  obtain ⟨d, hd⟩ := C.exists_rep
  have hCD := hd.symm.trans (hD d)
  subst D
  rfl

end
end TiltedIsing.Impl.Interface
