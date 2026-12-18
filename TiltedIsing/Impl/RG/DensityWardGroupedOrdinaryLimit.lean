-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.RG.SelectedReceiverAction

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Group the signed plane track by the labels of the masked torus table.
The grouped defect at the receiving price is bounded by the raw defect
at any larger degree price. -/
theorem wardGroupedOrdinary_tendsto_of_rawComparison
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (hd : ∀ i k, (labels.directions 0 i k).length ≤ 2)
    (T : ℝ → ℝ) (R κ κP ρ a : ℝ)
    (hR : 0 < R) (hκ : 0 ≤ κ) (hκP : 0 ≤ κP)
    (hρ : 0 < ρ) (ha : ρ ≤ a)
    (U : ℝ → NativePositionWords labels) (V : NativePositionWords labels)
    (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) :
    let label (i : I 0) : SectorWord 0 :=
      let p := nativePositionGroupedWordIndex labels hd i
      ⟨p.1.val,p.2,Fin.elim0⟩
    let dirs (q : SectorWord 0) := selectedPlaneDirections ∘ q.2.1
    (∀ᶠ L in atTop, ∀ q E, MeasurableSet E → HasSum (fun i : label ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) i.property) (U L 0 i.val)) E) (u L q E)) →
    nativeJetPlaneFamilyMass (labels.degree 0) κP a R R (labels.directions 0) (V 0) < ⊤ →
    Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ a R R
      (labels.directions 0) (U L 0 - V 0)) atTop (𝓝 0) →
    ∃ v : ∀ q : SectorWord 0, VM q.1 0,
      (∀ q E, MeasurableSet E → HasSum (fun i : label ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) i.property) (V 0 i.val)) E) (v q E)) ∧
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κP a R R dirs v ≤
        nativeJetPlaneFamilyMass (labels.degree 0) κP a R R (labels.directions 0) (V 0) ∧
      Tendsto (fun L => nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (T L) κ ρ R R
        dirs (u L - v)) atTop (𝓝 0) := by
  intro label dirs hRead hMass hRaw
  have hpos (i : I 0) : 0 < (label i).1 := labels.positive 0 i
  have hOrder (i : I 0) : ordinaryJetOrder (dirs (label i)) =
      ordinaryJetOrder (labels.directions 0 i) := by
    apply Finset.sum_congr rfl
    intro k _
    exact (List.perm_iff_count.mpr
      (receiverJet_counts (labels.colors 0 i k) (labels.directions 0 i k) (hd i k))).length_eq
  obtain ⟨v, hv, hPlane⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κP a R hκP (hρ.trans_le ha) hR label hpos (labels.directions 0) (V 0) hOrder hMass
  refine ⟨v, hv, hPlane, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRaw
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hRead] with L hUL
  refine (nativeJetFamilyMassAt_mono_degreeWeight (fun q : SectorWord 0 => q.1)
    (T L) κ ρ a R R hρ.le ha hR.le dirs (u L - v)).trans ?_
  by_cases hT : 0 < R * T L
  · let : Fact (0 < R * T L) := ⟨hT⟩
    simp only [nativeJetFamilyMassAt, dite_eq_left hT]
    exact finiteWindowPreparedFibreMass_sub_le_of_gradedRows (T L) κ a R R hκ
      (hρ.trans_le ha) hR label hpos (labels.directions 0) (U L 0) (V 0) hOrder (u L) v hUL hv
  · simp only [nativeJetFamilyMassAt, dite_eq_right hT, le_refl]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
