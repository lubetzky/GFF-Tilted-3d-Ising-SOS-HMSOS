-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeCorrectedBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedSectionLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionHistoryBudget
import Mathlib.Tactic

/-! # Exhaust the outer section on the literal corrected coefficient envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge Weak51
open scoped Topology ENNReal NNReal

/-- Below the first retained field degree the expanded correction is
entirely its carry. The contracted roots are zero in those sectors. -/
theorem emittedSection_correctionRoots_summable_below_two
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    (w : SourceWord) {n : ℕ} (hn : n < 2) (a : Fin n → JetLeg) (z : Fin n → Pt) :
    Summable (vacuumPlanarCorrectionRootEnvelope gc E w n a z) := by
  have hz {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :
      vacuumPlanarAllocatedCorrectionEnvelope gc d E w n a z = 0 := by
    have he := vacuumPlanar_allocatedEnvelope_eq_sector gc d E w n a z
    have hne : n ≠ d.external := (lt_of_lt_of_le hn d.nonconstant).ne
    unfold sourceRGRawSector at he
    rw [dite_eq_right hne] at he
    exact Complex.ofReal_eq_zero.mp he
  apply Summable.sum
  · exact Summable.of_finite
  · apply Summable.sum
    · exact summable_zero.congr (fun i => (hz i.datum).symm)
    · exact summable_zero.congr (fun i => (hz i.2).symm)

/-- The absolute outer budgets give pointwise domination and convergence
for the restricted corrected interaction used by the next contraction.
The positive field sectors use the expanded history sums, and the
smaller output degrees are covered by their literal carry. -/
theorem emittedSection_correctedInput_limit_of_outerCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ Ci Cg Co : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) Ci Cg)
    (hpoint : ∀ u v : JetLeg × Pt, ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value u v‖ *
      jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (u.2 - v.2) ≤
      Co * (infraredScale O.shell 0) ^ (1 + (u.1.2.order + v.1.2.order)))
    (hSpatial : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hs : infraredScale O.shell 0 ≤ 1)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (hUnary : 1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5)
    (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1)
    (hDegree : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1)
    (hSmall : (Ci/Cg) * (V.normAt κ ρ (infraredScale O.shell 0)).toReal ≤ 1/4)
    (U : SourceWord → Raw) :
    let E : SourceWord → Raw := fun u => match u with
      | [] => V.value
      | f :: fs => firstStepOrderedSourceEndpoint w O.shell.p (f,fs)
    (∀ w n a z, ‖U w n a z‖ ≤ ‖E w n a z‖) →
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let A := vacuumPlanarCorrectedCoefficientEnvelope gc E
    let UV (F : Finset Pt) :=
      vacuumPlanarSpatialRestrict F (orderedField gc (vacuumPlanarSpatialRestrict F U))
    ∀ w n a z,
      (∀ F, ‖UV F w n a z‖ ≤ ‖A w n a z‖) ∧
      Tendsto (fun F => UV F w n a z) atTop (𝓝 (orderedField gc U w n a z)) := by
  intro E hU gc A UV word n jet z
  have hExhaust (k : ℕ) (x : Fin k → Pt) :
      ∀ᶠ F : Finset Pt in atTop, ∀ j, x j ∈ F :=
    (eventually_ge_atTop (Finset.univ.image x)).mono
      (fun _ hF j => hF (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hlim w k jet (x : Fin k → Pt) :
      Tendsto (fun F => vacuumPlanarSpatialRestrict F U w k jet x) atTop (𝓝 (U w k jet x)) := by
    apply tendsto_const_nhds.congr'
    exact (hExhaust k x).mono (fun _ hF => (ite_eq_left hF).symm)
  have hdom (F : Finset Pt) w k jet (x : Fin k → Pt) :
      ‖vacuumPlanarSpatialRestrict F U w k jet x‖ ≤ ‖E w k jet x‖ := by
    unfold vacuumPlanarSpatialRestrict
    split
    · exact hU _ _ _ _
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
  have hHist (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (owner : Fin word.length → Fin (r+1)) (l : Fin d.external → JetLeg)
      (x : Fin d.external → Pt) (π : Equiv.Perm (Fin d.external)) :=
    vacuumPlanar_correctionHistory_summable_of_outerBudgets O V w hw a c σ hσ
      B hB hMarked hρ G hpoint hSpatial hs hV word d owner (l ∘ π) (x ∘ π)
  have hRoot : Summable (vacuumPlanarCorrectionRootEnvelope gc E word n jet z) := by
    by_cases hn : n < 2
    · exact emittedSection_correctionRoots_summable_below_two gc E word hn jet z
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
      apply vacuumPlanar_correctionRoots_summable_of_relativeSectorMass gc E κ hρ
        (half_pos G.scale_pos)
        (vacuumPlanar_absoluteOuterInput_norm_translate O V w hw a c σ hσ (hMarked.trans_lt hB))
      exact vacuumPlanar_correctionSectorRoots_summable_of_outerBudgets O V w hw a c σ hσ
        B hB hMarked hρ G hpoint hSpatial hs hV B hB le_rfl hUnary hBranch hDegree hSmall
        (fun j => (word.get j).2)
  obtain ⟨hBound,hLim⟩ := vacuumPlanar_orderedField_limit_of_expandedEnvelope gc
    (fun F => vacuumPlanarSpatialRestrict F U) U E word n jet z hlim hdom hU hHist hRoot
  constructor
  · intro F
    unfold UV vacuumPlanarSpatialRestrict
    split
    · refine (hBound F).trans ?_
      simpa only [A, vacuumPlanarCorrectedCoefficientEnvelope, Complex.norm_real] using
        (Real.le_norm_self (∑' i, vacuumPlanarCorrectionRootEnvelope gc E word n jet z i))
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
  · exact hLim.congr' ((hExhaust n z).mono (fun _ hF => (ite_eq_left hF).symm))

end TiltedIsing.Impl.RG.Packet3

