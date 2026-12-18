-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryCutBranches
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryKeptInputs
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneFibreDifference
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The row mass of the ordinary successor

Under the weighted raw-cut mass of the ordinary cuts, the rows of the staged ordinary step
(Taylor branches of the cuts and restored Dirac contacts) have finite total variation on every
receiving fibre, and every cut has finite variation and second moments. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A cut of finite scaled family mass has finite scaled Steiner mass. -/
theorem ordCut_steinerMass_lt_top (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (κ a : ℝ) (ha : 0 < a)
    (h : nativeJetPlaneFamilyMass (fun q : OrdCutIndex => (ordCut q).degree) κ a
      ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun q => (ordCut q).directions (fun k => selectedPlaneDirections ∘ (q.2.1 k).2))
      (fun q => finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U q.2) < ⊤)
    (p : OrdCutIndex) :
    (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2).variation) < ⊤ := by
  have hp := (ENNReal.le_tsum p).trans_lt h
  have hc : ENNReal.ofReal (a ^ (ordCut p).degree *
      (Real.sqrt ((2 : ℝ)^j)⁻¹) ^ (ordCut p).degree *
      (((2 : ℝ)^j)⁻¹) ^ (ordinaryJetOrder ((ordCut p).directions
        (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)) + 0) / (((2 : ℝ)^j)⁻¹) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rcases ENNReal.mul_lt_top_iff.mp hp with ⟨-, h1⟩ | h0 | h0
  · exact h1
  · exact absurd h0 hc
  · exact h0 ▸ ENNReal.zero_lt_top

/-- A cut of finite scaled family mass has finite variation and finite second moments. -/
theorem ordCut_finite_secondMoments (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (h : nativeJetPlaneFamilyMass (fun q : OrdCutIndex => (ordCut q).degree) κ a
      ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun q => (ordCut q).directions (fun k => selectedPlaneDirections ∘ (q.2.1 k).2))
      (fun q => finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U q.2) < ⊤)
    (p : OrdCutIndex) :
    IsFiniteMeasure (finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2).variation ∧
    ∀ x y, Integrable (fun z : Pos (ordCut p).degree 0 => ‖z x - z y‖ ^ 2)
      (finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U p.2).variation :=
  variation_secondMoment_of_steinerMass (ordCut p).degree_pos κ _ hκ (by positivity) _
    (ordCut_steinerMass_lt_top D g j U κ a ha h p)

/-- The restored Dirac rows have finite family mass. -/
theorem ordDirac_familyMass_lt_top (κ a s r : ℝ) (w : NativePositionLocalLabel 0 → ℂ) :
    (∑' l : NativePositionLocalLabel 0,
      ENNReal.ofReal (a ^ (nativePositionLocalWordLabels.degree 0 l) *
        (Real.sqrt s) ^ (nativePositionLocalWordLabels.degree 0 l) *
        s ^ (ordinaryJetOrder (nativePositionLocalWordLabels.directions 0 l) + 0) / s ^ 2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x)
        ∂(VectorMeasure.dirac (0 : Pos (nativePositionLocalWordLabels.degree 0 l) 0) (w l)).variation)
      < ⊤ := by
  rw [tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun l _ => ?_
  let : Nonempty (Slots (nativePositionLocalWordLabels.degree 0 l) 0) :=
    ⟨.inl ⟨0, nativePositionLocalWordLabels.positive 0 l⟩⟩
  have hW : Measurable (fun x : Pos (nativePositionLocalWordLabels.degree 0 l) 0 =>
      referencePlanar_steinerWeight κ (r • x)) :=
    (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hW]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)

/-- The ordinary successor rows have finite family mass at half the radius. -/
theorem ordRows_familyMass_lt_top (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (a' : NativePositionLocalLabel 0 → ℂ)
    (h : nativeJetPlaneFamilyMass (fun q : OrdCutIndex => (ordCut q).degree) κ a
      ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
      (fun q => (ordCut q).directions (fun k => selectedPlaneDirections ∘ (q.2.1 k).2))
      (fun q => finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U q.2) < ⊤) :
    nativeJetPlaneFamilyMass ordDeg κ a (((2 : ℝ)^j)⁻¹/2) (((2 : ℝ)^j)⁻¹/2) ordDirs
      (ordRow (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
        (1 + nativeStepRatio D g (j+1)) U a') < ⊤ := by
  have hR : 0 < ((2 : ℝ)^j)⁻¹ := by positivity
  have hFin := fun p => (ordCut_finite_secondMoments D g j U κ a hκ ha h p).1
  have hDiv : ‖(1 + nativeStepRatio D g (j+1))⁻¹ * (1 : ℂ)‖ ≤ 2 := by
    rw [mul_one, norm_inv]
    have h1 : (1 : ℝ)/2 ≤ ‖1 + nativeStepRatio D g (j+1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-nativeStepRatio D g (j+1))
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hTrim := nativePositionPlaneCarry_trimmedMass_le
    (f := fun p : OrdCutIndex => (ordCut p).degree)
    ordTrim (fun p => (ordCut p).degree_pos)
    (fun p => (ordCut p).degree_even) κ a _ hκ ha.le hR 1
    (1 + nativeStepRatio D g (j+1)) hDiv _ hFin
  simp only [one_pow, one_smul] at hTrim
  unfold nativeJetPlaneFamilyMass
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact lt_of_le_of_lt hTrim
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) h)
  · exact ordDirac_familyMass_lt_top κ a _ _ _

theorem ordLab_jetOrder (b : OrdRowIndex) :
    ordinaryJetOrder (selectedPlaneDirections ∘ (ordLab b).2.1) = ordinaryJetOrder (ordDirs b) :=
  Finset.sum_congr rfl fun k _ =>
    (selectedPlaneDirections_receiverJet_perm _ _ _).length_eq

theorem ordLab_degree_pos (b : OrdRowIndex) : 0 < (ordLab b).1 := by
  rcases b with ⟨p, t⟩ | l
  · exact (ordCut p).degree_pos
  · exact nativePositionLocalWordLabels.positive 0 l

/-- Under the weighted ordinary cut mass, every receiving fibre of the ordinary successor rows
has finite total variation. -/
theorem ordRows_fibreMass (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (hz : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2)
    (hW : RouteBKeptWeightedOrdinaryCutMass D g j U) (a' : NativePositionLocalLabel 0 → ℂ)
    (q : SectorWord 0) :
    (∑' i : ordLab ⁻¹' {q},
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) i.property)
        (ordRow (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
          (1 + nativeStepRatio D g (j+1)) U a' i.val)).variation univ) < ⊤ := by
  obtain ⟨κ, a, hκ, ha, hW⟩ := hW
  have hR : 0 < ((2 : ℝ)^j)⁻¹/2 := by positivity
  have h := ordRows_familyMass_lt_top D g j U κ a hκ ha hz a' hW
  exact finiteWindowPlaneFibre_variation_sum_lt_top_of_mass κ a _ hκ.le ha hR
    ordLab ordLab_degree_pos ordDirs _ ordLab_jetOrder h q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
