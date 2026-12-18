-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryContactSummable
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryKeptInputs
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneFibreDifference

/-! # The row mass of the one-mark successor

Under the weighted raw-cut mass of the one-mark cuts, the signed one-mark successor rows
(Taylor branches of the cuts and the restored Dirac contacts) have finite total variation on every
receiving fibre. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The weighted raw-cut mass transported to the marked indexing of the cuts. -/
theorem markedRaw_familyMass_lt_top (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (κ a : ℝ)
    (h : nativeJetPlaneFamilyMass (fun p : RouteBAllocatedCut 1 => (routeBPhysicalCutLabel col p).1)
      κ a ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun p => (finiteWindowGroupedCut p.2.2.1 p.2.2.2).directions
        (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2))
      (routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U) < ⊤) :
    nativeJetPlaneFamilyMass (fun p : MarkedSuccessor.Cut => (MarkedSuccessor.cut p).degree)
      κ a ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun p => (MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p))
      (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col)
      < ⊤ := by
  convert h using 1
  unfold nativeJetPlaneFamilyMass
  rw [← markedCutEquiv.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [markedRaw_eq_physicalRaw]
  rfl

/-- A cut of finite scaled family mass has finite variation. -/
theorem marked_rawCut_isFinite (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (h : nativeJetPlaneFamilyMass (fun p : MarkedSuccessor.Cut => (MarkedSuccessor.cut p).degree)
      κ a ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun p => (MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p))
      (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col)
      < ⊤) (p : MarkedSuccessor.Cut) :
    IsFiniteMeasure (MarkedSuccessor.raw
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col p).variation := by
  have hR : 0 < ((2 : ℝ)^j)⁻¹ := by positivity
  have hp := (ENNReal.le_tsum p).trans_lt h
  have hc : ENNReal.ofReal (a ^ (MarkedSuccessor.cut p).degree *
      (Real.sqrt ((2 : ℝ)^j)⁻¹) ^ (MarkedSuccessor.cut p).degree *
      (((2 : ℝ)^j)⁻¹) ^ (ordinaryJetOrder ((MarkedSuccessor.cut p).directions
        (MarkedSuccessor.inputDirs p)) + 1) / (((2 : ℝ)^j)⁻¹) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hI : (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(MarkedSuccessor.raw
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col p).variation) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hp with ⟨-, h1⟩ | h0 | h0
    · exact h1
    · exact absurd h0 hc
    · exact h0 ▸ ENNReal.zero_lt_top
  exact (variation_secondMoment_of_steinerMass (MarkedSuccessor.cut p).degree_pos κ _ hκ hR _ hI).1

/-- A cut of finite scaled family mass has finite second moments. -/
theorem marked_rawCut_secondMoments (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (h : nativeJetPlaneFamilyMass (fun p : MarkedSuccessor.Cut => (MarkedSuccessor.cut p).degree)
      κ a ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun p => (MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p))
      (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col)
      < ⊤) (p : MarkedSuccessor.Cut) :
    ∀ x y, Integrable (fun z : Pos (MarkedSuccessor.cut p).degree 1 => ‖z x - z y‖ ^ 2)
      (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j
        (nativeStepRatio D g j)) U col p).variation := by
  have hR : 0 < ((2 : ℝ)^j)⁻¹ := by positivity
  have hp := (ENNReal.le_tsum p).trans_lt h
  have hc : ENNReal.ofReal (a ^ (MarkedSuccessor.cut p).degree *
      (Real.sqrt ((2 : ℝ)^j)⁻¹) ^ (MarkedSuccessor.cut p).degree *
      (((2 : ℝ)^j)⁻¹) ^ (ordinaryJetOrder ((MarkedSuccessor.cut p).directions
        (MarkedSuccessor.inputDirs p)) + 1) / (((2 : ℝ)^j)⁻¹) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hI : (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(MarkedSuccessor.raw
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col p).variation) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hp with ⟨-, h1⟩ | h0 | h0
    · exact h1
    · exact absurd h0 hc
    · exact h0 ▸ ENNReal.zero_lt_top
  exact (variation_secondMoment_of_steinerMass (MarkedSuccessor.cut p).degree_pos κ _ hκ hR _ hI).2

/-- The restored Dirac rows have finite family mass. -/
theorem markedDirac_familyMass_lt_top (κ a s r : ℝ) (w : NativePositionLocalLabel 1 → ℂ) :
    (∑' l : NativePositionLocalLabel 1,
      ENNReal.ofReal (a ^ (nativePositionLocalWordLabels.degree 1 l) *
        (Real.sqrt s) ^ (nativePositionLocalWordLabels.degree 1 l) *
        s ^ (ordinaryJetOrder (nativePositionLocalWordLabels.directions 1 l) + 1) / s ^ 2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x)
        ∂(VectorMeasure.dirac (0 : Pos (nativePositionLocalWordLabels.degree 1 l) 1) (w l)).variation)
      < ⊤ := by
  rw [tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun l _ => ?_
  have hW : Measurable (fun x : Pos (nativePositionLocalWordLabels.degree 1 l) 1 =>
      referencePlanar_steinerWeight κ (r • x)) :=
    (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hW]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)

/-- The one-mark successor rows have finite family mass at half the radius. -/
theorem unaryRows_familyMass_lt_top (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (h : nativeJetPlaneFamilyMass (fun p : MarkedSuccessor.Cut => (MarkedSuccessor.cut p).degree)
      κ a ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun p => (MarkedSuccessor.cut p).directions (MarkedSuccessor.inputDirs p))
      (MarkedSuccessor.raw (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U col)
      < ⊤) :
    nativeJetPlaneFamilyMass MarkedSuccessor.degree κ a (((2 : ℝ)^j)⁻¹/2) (((2 : ℝ)^j)⁻¹/2)
      MarkedSuccessor.dirs
      (MarkedSuccessor.row (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
        nativePositionTrimGeometryP (1 + nativeStepRatio D g (j+1)) U col) < ⊤ := by
  have hR : 0 < ((2 : ℝ)^j)⁻¹ := by positivity
  have hFin := marked_rawCut_isFinite D g j U col κ a hκ ha h
  have hDiv : ‖(1 + nativeStepRatio D g (j+1))⁻¹ * (1 : ℂ)‖ ≤ 2 := by
    rw [mul_one, norm_inv]
    have h1 : (1 : ℝ)/2 ≤ ‖1 + nativeStepRatio D g (j+1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-nativeStepRatio D g (j+1))
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hTrim := nativePositionPlaneCarry_trimmedMass_le
    (f := fun p : MarkedSuccessor.Cut => (MarkedSuccessor.cut p).degree)
    (fun p => MarkedSuccessor.trim p) (fun p => (MarkedSuccessor.cut p).degree_pos)
    (fun p => (MarkedSuccessor.cut p).degree_even) κ a _ hκ ha.le hR 1
    (1 + nativeStepRatio D g (j+1)) hDiv _ hFin
  simp only [one_pow, one_smul] at hTrim
  unfold nativeJetPlaneFamilyMass
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact lt_of_le_of_lt hTrim (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) h)
  · exact markedDirac_familyMass_lt_top κ a _ _ _

/-- Under the weighted raw-cut mass of the one-mark cuts, every receiving fibre of the one-mark
successor rows has finite total variation. -/
theorem unaryRows_fibreMass (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (hW : RouteBKeptWeightedRawCutMass D g j U 1) (q : SectorWord 1) :
    (∑' i : (MarkedSuccessor.label col) ⁻¹' {q},
      (cast (congrArg (fun y : SectorWord 1 => VM y.1 1) i.property)
        (MarkedSuccessor.row (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
          nativePositionTrimGeometryP (1 + nativeStepRatio D g (j+1)) U col i.val)).variation
        univ) < ⊤ := by
  obtain ⟨κ, a, hκ, ha, hW⟩ := hW
  have hR : 0 < ((2 : ℝ)^j)⁻¹/2 := by positivity
  have h := unaryRows_familyMass_lt_top D g j U col κ a hκ ha hz
    (markedRaw_familyMass_lt_top D g j U col κ a (hW col))
  exact finiteWindowPlaneFibre_variation_sum_lt_top_of_mass κ a _ hκ.le ha hR
    (MarkedSuccessor.label col) (fun r => (MarkedSuccessor.word r).1.property.2)
    MarkedSuccessor.dirs _ (MarkedSuccessor.directionOrder col) h q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
