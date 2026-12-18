-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalScaleSelection
import Mathlib.Tactic

/-! # Select the spatial and cold degree reserves together -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance packetFourFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The cold zero-word estimate at full degree weight and a reserved
spatial exponent hold on one physical member. The available
spatial norm weight is fixed before the cutoff and the dressed ball
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem physicalPacketFour_coldSelection_of_externalInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    ∃ support κmax : ℝ, 0 < support ∧ 0 < κmax ∧
    ∀ (ε : ConditionalRGDegreeParameter) (cap parameterCap : ℝ), 0 < cap → 0 < parameterCap →
    let c : {u : ℝ // 0 < u} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b)
      (pressure : VacuumPacketOneOuterPressure P ε) (a : {u : ℝ // 0 < u}) (B q : ℝ),
      s.val ≤ cap ∧ s.val ≤ 1 ∧ b ≤ parameterCap ∧ 0 < B ∧ 0 < q ∧
      4*κmax*Real.sqrt s.val + a.val/2 ≤ a.val ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∃ hβ : β ∈ D.betaRange, ∀ t : F.K,
          let Q := Classical.choice (propFermionInputCoefficientSplitting D β hβ t.val
            (coefficientRgSlopeMemSlice F.range t.property β))
          ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
              (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal (B * Real.exp (-q * Real.rpow β (2/5))) := by
  obtain ⟨support,rate,hSupport,hRate,hSelect⟩ :=
    physicalItem4_selectMember_with_scaleRate F hF W hexistence hparity hbulk
  let κmax := rate/8
  refine ⟨support,κmax,hSupport,div_pos hRate (by norm_num),?_⟩
  intro ε cap parameterCap hcap hparameterCap c
  obtain ⟨s,b,P,hs,hb,pressure,a,r,B,q,ha,hr,_,hB,hq,hMarked⟩ :=
    hSelect ε (min cap 1) parameterCap (lt_min hcap one_pos) hparameterCap
  have hReserve : 4*κmax*Real.sqrt s.val + a.val/2 ≤ a.val := by
    calc
      _ = (rate*Real.sqrt s.val)/2 + a.val/2 := by dsimp only [κmax]; ring
      _ ≤ a.val := by linarith only [ha]
  refine ⟨s,b,P,pressure,a,B,q,hs.trans (min_le_left _ _),hs.trans (min_le_right _ _),hb,
    hB,hq,hReserve,?_⟩
  filter_upwards [hMarked] with β hMarkedβ
  intro D
  obtain ⟨hβ,hMarkedβ⟩ := hMarkedβ
  refine ⟨hβ,?_⟩
  intro t Q i y sites
  have h := (hMarkedβ t i y sites).1 0 hr.le
  rw [NNReal.coe_zero,add_zero] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
