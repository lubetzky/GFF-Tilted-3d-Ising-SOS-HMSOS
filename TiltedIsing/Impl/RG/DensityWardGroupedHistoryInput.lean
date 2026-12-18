-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardOrdinaryReceivingGrouping
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackRead
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # The selected ordinary input to the joined Ward history -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Use the grouped signed coefficient as an ordinary word in a joined
history, retaining its ordered legs and derivative directions. -/
@[expose] def wardGroupedOrdinaryHistoryWord (v : ∀ q : SectorWord 0, VM q.1 0)
    (q : SelectedScalarInputWord) : NativeEarlierJoinWord 0 :=
  ⟨q.1.val, Prod.fst ∘ q.2, selectedPlaneDirections ∘ q.2, q.1.property.1,
    q.1.property.2, fun k => selectedPlaneDirections_length_le_two (q.2 k),
    v ⟨q.1.val,q.2,Fin.elim0⟩⟩

/-- Select the complex ordinary input in the form consumed by joined Ward
histories. Its masked sum and wordwise bounds hold for the same words,
and the activity of their common majorant fits the requested threshold. -/
theorem selectedWardGroupedHistoryInput_of_retainedScale
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    (θ η κCap ρMin : ℝ) (hθ : 0 < θ) (hη : 0 < η) (hκCap : 0 < κCap) (hρMin : 0 < ρMin) :
    let D := packet7C3SelectedChart P
    ∃ d κ ρ : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ κCap ∧ 0 < ρ ∧ ρMin ≤ ρ ∧
      ∀ i, ∃ E : SelectedScalarInputWord → ℝ≥0∞,
        (∑' q, E q) < ⊤ ∧ ENNReal.ofReal θ * (∑' q, E q) ≤ ENNReal.ofReal η ∧
        (∀ g ∈ ball (0 : ℂ) d, ∀ j, ‖nativeStepRatio (D i) g j‖ ≤ 1/201) ∧
        (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, nativeReceivingVacuum (D i) g L j ≠ 0) ∧
        ∀ j, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (g : ℂ), g ∈ ball (0 : ℂ) d →
          let w : Window := ⟨D i,L,hL,0⟩
          let c := packet7InitialRadius (D i)
          let T := c/2*L
          let R := ((2 : ℝ)^j)⁻¹
          let Q := nativeReceivingLowModeProjection c L j
          let X := nativePositionTorusTrackTarget (D i) g 1 0 j L 0
          letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
            (mul_pos (packet7InitialRadius_half_pos (D i)) hL)⟩
          ∃ v : ∀ q : SectorWord 0, VM q.1 0,
            let row := wardGroupedOrdinaryHistoryWord v
            (∀ k, HasSum (fun q => (basis _).coord k (Q (earlierJoinEval w Fin.elim0 (row q))))
              ((basis _).coord k (Q X))) ∧
            ∀ q, nativeJetMass T κ ρ R R (row q).dirs (row q).measure ≤ E q := by
  obtain ⟨d, κ, ρ, e, hd, hκ, hκcap, hρ, hρMin, he, hActivity, hRows⟩ :=
    selectedWardOrdinaryReceivingRows_with_wordReserve support hsupport hPrinted P hs
      θ η κCap ρMin hθ hη hκCap hρMin
  refine ⟨d, κ, ρ, hd, hκ, hκcap, hρ, hρMin, fun i => ?_⟩
  obtain ⟨hStep, hVac, u, hu⟩ := hRows i
  obtain ⟨E, hE, hGrouped⟩ :=
    wardOrdinaryGroupedRows_with_commonMajorant _ d κ ρ e hκ.le hρ u hu
  have hSmall : ENNReal.ofReal θ * (2 * ENNReal.ofReal e) ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hθ.le]
    exact ENNReal.ofReal_le_ofReal hActivity
  refine ⟨E, hE.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top),
    (mul_le_mul' le_rfl hE).trans hSmall, hStep, hVac, fun j => ?_⟩
  filter_upwards [hGrouped j] with L hRows
  intro hL g hg w c T R Q X
  obtain ⟨v, _, hRead, hMass⟩ := hRows hL g hg 0
  exact ⟨v, hRead, hMass⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
