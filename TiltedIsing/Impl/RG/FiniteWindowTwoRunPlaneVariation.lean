-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunPlaneGroupOccurrence
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunCountableOccurrenceRows
import Mathlib.Tactic

/-! # Plane occurrence variation from the selected absolute-row bound

The selected plane contract prices each placed occurrence row by the planar Steiner weight.
Since that weight is at least one for nonnegative exponent, the weighted bound controls the
unweighted total variation required by the shape grouping (§5.7.1 [`sec:sharp-source-flow`]; 
per-group occurrence ).
-/

@[expose] public section

open MeasureTheory
open Set
open scoped ENNReal
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local notation "Colour" => (Fin 2 → Fin 3)
local notation "Occ" => SelectedP180ShapeHistory

/-- The selected contract's all-shape weighted absolute-row bound implies finite total
variation for the actual plane occurrence family used by Block A. -/
theorem selectedPlaneOccurrenceVariationMassFinite_of_absoluteRows
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (V : PlaneContract.State) (j : ℕ)
    (hκ : 0 ≤ κ) (hRows : PlaneContract.absoluteRows D g κ V) :
    p180OccurrenceFamilyVariationMassFinite
      (selectedPlaneRunOccurrenceMeasure D g V j) := by
  classical
  unfold p180OccurrenceFamilyVariationMassFinite
  dsimp only [SelectedP180ScalarShape, SelectedP180WickOccurrence]
  intro col
  let s : PlaneContract.sector 0 2 := by
    refine ⟨by simp, by omega, ?_⟩
    exact Or.inr rfl
  have hanchor : PlaneContract.anchor s = (Sum.inr (1 : Fin 2)) := by
    simp [PlaneContract.anchor]
  have hWeighted := hRows j 0 2 s (fun k : Fin 0 => k.elim0) col
  rw [hanchor] at hWeighted
  have hterm (d : SelectedPlaneShape (m := 2) (fun k : Fin 0 => k.elim0))
      (H : PlaneContract.histories d) :
      (selectedPlaneRunOccurrenceMeasure D g V j ⟨d, H⟩ col).variation Set.univ ≤
        ∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂
          (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
            (selectedPlaneOccurrenceFamily d) d.pick H 0
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
            (Sum.inr (1 : Fin 2))
            (fun i => selectedPlaneVertexInput d (PlaneContract.prepared D g j (V j)) col i)
            (selectedPlaneOccurrenceFactor d)).variation := by
    have hrow : selectedPlaneRunOccurrenceMeasure D g V j ⟨d, H⟩ col =
        nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
          (selectedPlaneOccurrenceFamily d) d.pick H 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
          (Sum.inr (1 : Fin 2))
          (fun i => selectedPlaneVertexInput d (PlaneContract.prepared D g j (V j)) col i)
          (selectedPlaneOccurrenceFactor d) := rfl
    have hpoint (y : ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)) :
        (1 : ℝ≥0∞) ≤ referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) :=
      referencePlanar_steinerWeight_one_le κ hκ (((2 : ℝ)^j)⁻¹ • y)
    calc
      _ = ∫⁻ y, (1 : ℝ≥0∞) ∂
          (selectedPlaneRunOccurrenceMeasure D g V j ⟨d, H⟩ col).variation := by simp
      _ ≤ ∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂
          (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
            (selectedPlaneOccurrenceFamily d) d.pick H 0
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
            (Sum.inr (1 : Fin 2))
            (fun i => selectedPlaneVertexInput d (PlaneContract.prepared D g j (V j)) col i)
            (selectedPlaneOccurrenceFactor d)).variation := by
        rw [← hrow]
        exact lintegral_mono hpoint
  have hle :
      (∑' d : SelectedPlaneShape (m := 2) (fun k : Fin 0 => k.elim0),
        ∑ H : PlaneContract.histories d,
        (selectedPlaneRunOccurrenceMeasure D g V j ⟨d, H⟩ col).variation Set.univ) ≤
      ∑' d : SelectedPlaneShape (m := 2) (fun k : Fin 0 => k.elim0),
        ∑ H : PlaneContract.histories d,
        let U := selectedPlaneVertexInput d (PlaneContract.prepared D g j (V j)) col
        let μ := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
          (selectedPlaneOccurrenceFamily d) d.pick H 0
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
          (Sum.inr (1 : Fin 2)) U (selectedPlaneOccurrenceFactor d)
        ∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂μ.variation := by
    refine ENNReal.tsum_le_tsum fun d => Finset.sum_le_sum fun H _ => ?_
    simpa only using hterm d H
  exact ne_top_of_le_ne_top (lt_top_iff_ne_top.mp hWeighted) hle

/-- An absolutely summable countable family of complex measures has a finite-variation sum,
with the setwise sum represented by that measure. -/
theorem p180CountableSumPairMeasures_with_finite_variation
    {I X : Type} [Countable I] [MeasurableSpace X]
    (μ : I → ComplexMeasure X)
    (hμ : (∑' o, (μ o).variation Set.univ) ≠ ⊤) :
    ∃ M : ComplexMeasure X, IsFiniteMeasure M.variation ∧
      ∀ S, HasSum (fun o => μ o S) (M S) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  let ν : ℕ → ComplexMeasure X := Function.extend e μ (fun _ => 0)
  have hin (o : I) : ν (e o) = μ o := he.extend_apply _ _ _
  have hout (n : ℕ) (hn : n ∉ Set.range e) : ν n = 0 :=
    Function.extend_apply' _ _ _ hn
  have hv : (∑' n, (ν n).variation Set.univ) ≠ ⊤ := by
    rw [← he.tsum_eq (f := fun n => (ν n).variation Set.univ) (by
      intro n hn
      by_contra h
      exact hn (by simp [hout n h]))]
    simpa only [hin] using hμ
  let M := referenceUV_sumCoefficients ν hv
  have hfinite : IsFiniteMeasure M.variation := by
    dsimp [M]
    exact referencePlanar_endpointSeries_finite ν hv
  refine ⟨M, hfinite, ?_⟩
  intro S
  have hs : Summable (fun n => ν n S) := Summable.of_enorm
    (ne_top_of_le_ne_top hv (ENNReal.tsum_le_tsum fun n =>
      (VectorMeasure.enorm_measure_le_variation (ν n) S).trans
        (measure_mono (subset_univ S))))
  have hh := (he.hasSum_iff (f := fun n => ν n S)
    (fun n hn => by simp [hout n hn])).mpr hs.hasSum
  change HasSum _ (∑' n, ν n S)
  simpa only [Function.comp_def, hin] using hh

/-- The selected plane contract's absolute-row bound and setwise recursion make its full
endpoint a finite-variation measure after the physical displacement pushforward. -/
theorem selectedPlaneFullEndpointFinite_of_absoluteRows
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (V : PlaneContract.State) (j : ℕ)
    (hκ : 0 ≤ κ)
    (hRows : PlaneContract.absoluteRows D g κ V)
    (hStep : PlaneContract.setwiseStep D g V) :
    ∀ col : Colour,
      IsFiniteMeasure ((((((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) •
        ((V j 0 2 Fin.elim0 col).map (PlaneContract.displacement D))).variation)) := by
  classical
  intro col
  have hmassShape : (∑' d : SelectedPlaneShape (m := 2)
      (fun k : Fin 0 => k.elim0),
      ∑ H : PlaneContract.histories d,
        (selectedPlaneRunOccurrenceMeasure D g V j ⟨d, H⟩ col).variation Set.univ) ≠ ⊤ :=
    (selectedPlaneOccurrenceVariationMassFinite_of_absoluteRows D g κ V j hκ hRows) col
  have hmass : (∑' o : Occ,
      (selectedPlaneRunOccurrenceMeasure D g V j o col).variation Set.univ) ≠ ⊤ := by
    rw [ENNReal.tsum_sigma' (fun o : Occ =>
      (selectedPlaneRunOccurrenceMeasure D g V j o col).variation Set.univ)]
    simpa only [tsum_fintype] using hmassShape
  obtain ⟨M, hMfinite, hM⟩ :=
    p180CountableSumPairMeasures_with_finite_variation
      (fun o : Occ => selectedPlaneRunOccurrenceMeasure D g V j o col) hmass
  have hEq : M = V j 0 2 Fin.elim0 col := by
    apply VectorMeasure.ext
    intro S hS
    have hRun : HasSum (fun o : Occ =>
        selectedPlaneRunOccurrenceMeasure D g V j o col S)
        (V j 0 2 Fin.elim0 col S) := by
      simpa [selectedPlaneRunOccurrenceMeasure] using hStep.2 j S hS col
    exact (hM S).unique hRun
  rw [← hEq]
  letI finiteMapped : IsFiniteMeasure (M.map (PlaneContract.displacement D)).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  rw [VectorMeasure.variation_smul]
  infer_instance

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
