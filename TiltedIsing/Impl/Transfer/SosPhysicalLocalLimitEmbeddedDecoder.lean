-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitMarkedWindow
public import TiltedIsing.Impl.Sos.PlanarHistoryCopyTests

/-! # Comparing the periodic SOS decoder on an embedded planar patch

§6.4 [`sec:sos-physical-limit`]. The complete history lift and copy preserve the
transition cubes tested by the actual marked periodic decoder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem column_eq_of_graph_cut {σ τ : Cube → Bool} (z : Square)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ)
    (hl : σ (z.1,z.2,TiltedIsing.columnHeight τ z - 1) =
      τ (z.1,z.2,TiltedIsing.columnHeight τ z - 1))
    (hh : σ (z.1,z.2,TiltedIsing.columnHeight τ z) =
      τ (z.1,z.2,TiltedIsing.columnHeight τ z)) :
    TiltedIsing.columnHeight σ z = TiltedIsing.columnHeight τ z := by
  let b := TiltedIsing.columnHeight τ z
  have hlow : decide (b - 1 < b) = true := decide_eq_true (by omega)
  have hhigh : decide (b < b) = false := decide_eq_false (lt_irrefl _)
  rw [hσ z,hτ z] at hl hh
  change decide (b - 1 < TiltedIsing.columnHeight σ z) = decide (b - 1 < b) at hl
  change decide (b < TiltedIsing.columnHeight σ z) = decide (b < b) at hh
  rw [hlow] at hl
  rw [hhigh] at hh
  have hk := of_decide_eq_true hl
  have hk' := of_decide_eq_false hh
  omega

/-- The actual periodic marked decoder agrees with the planar history on
an embedded chart containing the two transition cubes of each tested
stage. The chart's equivalence copies the complete unordered families. -/
theorem sosPeriodicMarkedColumnHeights_eq_planar_of_copy
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : SosLocalPlanarHistory φ (planarHistory_boxWindow L U : Set Cube))
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (z : Square)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hA : (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)).1 ∈ A)
    (hcut : ∀ u ∈ ({h.intermediate.1,h.finalState.1} : Finset (Cube → Bool)),
      ∀ k ∈ ({TiltedIsing.columnHeight u z - 1,TiltedIsing.columnHeight u z} : Finset ℤ),
        (z.1,z.2,k) ∈ G.neighborWindow) :
    sosPeriodicMarkedColumnHeights (sosLocalHistoryList B A ((G.localEquiv φ hφ) h).1)
        (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)) z
        (TiltedIsing.columnHeight φ.1 z) =
      (TiltedIsing.columnHeight h.finalState.1 z, TiltedIsing.columnHeight h.intermediate.1 z,
        TiltedIsing.columnHeight φ.1 z) := by
  let S : Set Cube := planarHistory_boxWindow L U
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  let f := sosSmallLocality_surfaceSpin φ
  let p := (G.localEquiv φ hφ h).1
  have copy_on_chart (u : LocalCopy.LiftedState π f S) (c : Cube)
      (hc : c ∈ G.neighborWindow) : (LocalCopy.copy π f S u).1 (π c) = u.1 c :=
    LocalCopy.copy_on_neighborhood π f S G.window_subset G.physical_injective u hc
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 φ.2.choose_spec 2
  have planar_graph (u : LocalCopy.LiftedState π f S) (hu : AntitoneIn 2 u.1) :
      IsGraphConfiguration u.1 :=
    graphConfiguration_of_verticalAntitone _ (sosSmallLocality_finiteChange_hasFiberEnds
      φ.1 u.1 S (planarHistory_boxWindow L U).finite_toSet u.2 2 hends) hu
  have hGf : IsGraphConfiguration p.finalSurface := graphConfiguration_of_verticalAntitone _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ p.finalPeriodic.choose_spec 2) p.finalSos
  have hGph := p.intermediateHmsos.1
  have compare_intermediate : TiltedIsing.columnHeight p.intermediate z =
      TiltedIsing.columnHeight h.intermediate.1 z := by
    apply column_eq_of_graph_cut z hGph (planar_graph h.intermediate h.spinConstraints.2.2.2.1)
    · exact copy_on_chart h.intermediate _ (hcut _ (Finset.mem_insert_self _ _) _
        (Finset.mem_insert_self _ _))
    · exact copy_on_chart h.intermediate _ (hcut _ (Finset.mem_insert_self _ _) _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have compare_final : TiltedIsing.columnHeight p.finalSurface z =
      TiltedIsing.columnHeight h.finalState.1 z := by
    have hm : h.finalState.1 ∈ ({h.intermediate.1,h.finalState.1} : Finset (Cube → Bool)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    apply column_eq_of_graph_cut z hGf (planar_graph h.finalState h.spinConstraints.2.2.2.2)
    · exact copy_on_chart h.finalState _ (hcut _ hm _ (Finset.mem_insert_self _ _))
    · exact copy_on_chart h.finalState _ (hcut _ hm _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [sosPeriodicMarkedColumnHeights_eq B p z A hA, compare_intermediate, compare_final]

end
end TiltedIsing.Impl.Transfer
end
