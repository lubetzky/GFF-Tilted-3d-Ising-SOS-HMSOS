-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardOrdinaryWordMajorant
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
import TiltedIsing.Impl.Reference.PlanePureScalarReadout

/-! # Grouped complex ordinary Ward rows -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The signed native receiving table admits one summable bound on
its ordered words, uniform in the coupling, period and shell depth. -/
theorem wardOrdinaryGroupedRows_with_commonMajorant
    (D : AdaptedInfraredCutoffData) (d κ ρ e : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (u : ℂ → ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hu : SelectedOrdinaryUniformReceivingRows D d κ
      ((2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ) e u) :
    ∃ E : SelectedScalarInputWord → ℝ≥0∞, (∑' q, E q) ≤ 2 * ENNReal.ofReal e ∧
      ∀ j, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (g : ℂ), g ∈ ball (0 : ℂ) d →
        ∀ N : ℕ, let w : Window := ⟨D,L,hL,N⟩
        let base := nativePositionOrdinaryTrackSeedLabels
        let labels := (nativePositionTrackLabels base j).2
        let hDirs := nativePositionTrackLabels_directions_length_le_two base
          (fun _ _ _ => Nat.zero_le _) j 0
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let T := c/2*L
        let Q := nativeReceivingLowModeProjection c L j
        let X := nativePositionTorusTrackTarget D g 1 0 j L 0
        let U := nativePositionTorusTrack base D g 0 (u g) j L
        let label (i : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
          let p := nativePositionGroupedWordIndex labels hDirs i
          ⟨p.1.val,p.2,Fin.elim0⟩
        let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        ∃ v : ∀ q : SectorWord 0, VM q.1 0,
          (∀ q E, MeasurableSet E → HasSum
            (fun i : label ⁻¹' {q} => (cast (congrArg (fun z : SectorWord 0 => VM z.1 0)
              (show label i.val = q from i.property)) (U 0 i.val)) E) (v q E)) ∧
          (∀ i, HasSum (fun q : SelectedScalarInputWord => (basis _).coord i (Q
            (finiteWindowTransferWord w (Prod.fst ∘ q.2) (selectedPlaneDirections ∘ q.2)
              Fin.elim0 (v ⟨q.1.val,q.2,Fin.elim0⟩)))) ((basis _).coord i (Q X))) ∧
          ∀ q : SelectedScalarInputWord,
            nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2)
              (v ⟨q.1.val,q.2,Fin.elim0⟩) ≤ E q := by
  let a := (2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ
  obtain ⟨E, hE, hPrice⟩ := wardOrdinaryWordMajorant_of_degreeReserve ρ hρ (ENNReal.ofReal e)
  refine ⟨E, hE, fun j => ?_⟩
  filter_upwards [hu j] with L hRows
  intro hL g hg N w base labels hDirs c R T Q X U label
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  have hRT : 0 < R*T := mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT
  let : Fact (0 < R*T) := ⟨hRT⟩
  let : Countable ((nativePositionTrackLabels base j).1 0) :=
    nativePositionOrdinaryTrackLabels_countable j 0
  obtain ⟨hMass, hRead⟩ := hRows g hg
  have hMass' : nativeJetFamilyMass (labels.degree 0) T κ a R R (labels.directions 0) (U 0) ≤
      ENNReal.ofReal e := by
    have hPos : 0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L) := hRT
    simpa only [nativeJetFamilyMassAt, dite_eq_left hPos] using hMass
  have ha : 0 < a := by
    let : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
    have hCard : 0 < (Fintype.card SelectedPlaneLeg : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
    exact mul_pos (mul_pos (by norm_num) hCard) hρ
  obtain ⟨v, hv, hSet, hMask⟩ := nativePositionOrdinaryGroupedRows_of_maskedReads
    labels hDirs w j κ a hκ ha U X (hMass'.trans_lt ENNReal.ofReal_lt_top) (hRead hT)
  exact ⟨v, hSet, hMask, hPrice T κ R v (hv.trans hMass')⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
