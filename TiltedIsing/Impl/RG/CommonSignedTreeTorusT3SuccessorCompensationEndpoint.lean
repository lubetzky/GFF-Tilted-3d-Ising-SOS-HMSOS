-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompensationCorrection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import Mathlib.Tactic

/-! # The fixed compensation split on the actual native endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51
open scoped ENNReal Topology

local instance physicalT3EndpointOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The compensation cap is paid at the certified pairing exponent.
Only the cold marked endpoint and mixed terms use the working
exponent. The split is on the same supplied member and its actual
once-corrected ordinary kernel. -/
theorem physicalT3_nativeEndpoint_split_of_fixedCompensationCap
    (W : CoefficientRgCompactLiquidWeightSet) (support : ℝ) (hsupport : 0 < support) :
    ∃ (cap κFixed c₁ cΓ : ℝ), 0 < cap ∧ 0 < κFixed ∧ 0 < c₁ ∧ 0 < cΓ ∧
    ∀ (ρ : ℝ), 0 < ρ →
      (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ / ρ) ≤ 1 →
    ∀ (ε : ConditionalRGDegreeParameter), ρ ≤ ε.val⁻¹ →
    ∀ dFixed : ℝ, 0 < dFixed → dFixed ≤ cΓ/(2*c₁) →
    ∃ bCap > 0,
    ∀ κOut : ℝ, 0 < κOut → κOut ≤ κFixed →
    ∀ dCold : ℝ, 0 < dCold → dCold ≤ cΓ/(2*c₁) →
    ∀ (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
      s.val ≤ cap → b ≤ bCap →
    ∀ (a : {x : ℝ // 0 < x}) (B q : ℝ), 0 ≤ B → 0 < q →
      2*κOut*Real.sqrt s.val < a.val →
    ∀ᶠ β : ℝ in atTop, ∀
      {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {hβ : β ∈ D.betaRange}
      {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
      firstBulkSourceMarkedNorm w a c 0 ≤ ENNReal.ofReal (B*Real.exp (-q*Real.rpow β (2/5))) →
      ∃ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
        let O := P.O i y
        let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
        let t := infraredScale (movingNativeChart O).shell 0
        let C := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
        ∃ J L : JetKernel O.shell.p, V = J.add L ∧
          J.normAt κFixed ρ t ≤ ENNReal.ofReal ((6+C)*dFixed) ∧
          L.normAt κOut ρ t ≤ ENNReal.ofReal ((8+C)*dCold)
    := by
  obtain ⟨cap, κF, c₁, cΓ, _, _, _, _, hcap, hκF, hc₁, hcΓ, _, _, _, _, hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hsupport
  refine ⟨min cap 1, κF, c₁, cΓ, lt_min hcap one_pos, hκF, hc₁, hcΓ, ?_⟩
  intro ρ hρ hReserve ε hρε dF hdF hdFcap
  let L := 6*ρ^2+ρ^4
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨dF/L, div_pos hdF hL, ?_⟩
  intro κ hκ hκF' dCold hdCold hdColdCap s b P hs hb a B q hB hq ha
  let η := a.val-2*κ*Real.sqrt s.val
  have hη : 0 < η := sub_pos.mpr ha
  let A₀ := 16 * (1 + 4/η^2 + 24/η^4) * (s.val^2)⁻¹
  have hlim : Tendsto (fun β : ℝ => B * Real.exp (-q * Real.rpow β (2/5))) atTop (𝓝 0) := by
    change Tendsto (fun β : ℝ => B * Real.exp (-q * β ^ (2/5 : ℝ))) atTop (𝓝 0)
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hq)).const_mul B
    simpa only [Function.comp_def, mul_zero, neg_mul] using h
  have hlim' : Tendsto (fun β : ℝ => A₀ * (B * Real.exp (-q * Real.rpow β (2/5)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul A₀
  filter_upwards [hlim'.eventually (gt_mem_nhds hdCold)] with β hβ'
  intro Ξ hΞ D hβ ξ hξ Q i y sites c w hMarked
  have hhw : firstBulkSourceMarkedNorm w a c 0 < ⊤ := hMarked.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hhw, ?_⟩
  intro O V t C
  have hSize : O.shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
  have hs₁ : s.val ≤ 1 := hs.trans (min_le_right _ _)
  have hsize₁ : O.shell.dStar.val ≤ 1 := by rwa [hSize]
  have hRaw : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
      (P.packing i) 1 sites y) a c ≤ ENNReal.ofReal (B*Real.exp (-q*Real.rpow β (2/5))) := by
    simpa only [w, firstBulkSourceMarkedNorm_zero, movingFirstStepBulkKernel_zero_index] using hMarked
  let U := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
    (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O)
    (hRaw.trans_lt ENNReal.ofReal_lt_top).ne
  let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)
  have hU : physicalT2OuterInput Q P i y sites a c hhw = J.add U.toJetKernel := by
    change U.toJetKernel.add J = J.add U.toJetKernel
    apply JetKernel.ext_value
    funext n a x
    exact add_comm _ _
  have hScale : infraredScale O.shell 0 = O.shell.dStar.val := by simp [infraredScale]
  have hc : 4 / ε.val ≤ c.val := by
    apply div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hMargin : 2*κ*Real.sqrt O.shell.dStar.val + η ≤ a.val := by
    rw [hSize]
    dsimp [η]
    linarith
  have hBare := coefficientRgMovingEndpointBoundsAt_of_anchored U
    (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y)
    (fun _ _ _ => rfl) a c ε O.shell.dStar ⟨κ,hκ⟩ η ρ _
    hsize₁ hη hMargin hc hρ.le hρε hRaw
  have hBnorm : U.toJetKernel.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal dCold := by
    rw [hScale]
    refine hBare.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hSize]
    exact hβ'.le
  have hparts : ‖y.val.1‖ ≤ b*s.val ∧ ‖y.val.2.1‖ ≤ b*s.val ∧ ‖y.val.2.2‖ ≤ b*s.val := by
    have hsum : 0 ≤ ‖y.val.1‖^2 + ‖y.val.2.1‖^2 + ‖y.val.2.2‖^2 := by positivity
    have hscale : Real.sqrt (‖y.val.1‖^2 + ‖y.val.2.1‖^2 + ‖y.val.2.2‖^2) ≤ b*s.val := y.property
    exact ⟨((Real.le_sqrt (norm_nonneg _) hsum).mpr (by
      nlinarith [sq_nonneg ‖y.val.2.1‖, sq_nonneg ‖y.val.2.2‖])).trans hscale,
      ((Real.le_sqrt (norm_nonneg _) hsum).mpr (by
      nlinarith [sq_nonneg ‖y.val.1‖, sq_nonneg ‖y.val.2.2‖])).trans hscale,
      ((Real.le_sqrt (norm_nonneg _) hsum).mpr (by
      nlinarith [sq_nonneg ‖y.val.1‖, sq_nonneg ‖y.val.2.1‖])).trans hscale⟩
  have hJnorm : J.normAt κF ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal dF := by
    rw [hScale]
    have hComp : L * (b*s.val) ≤ dF := by
      calc
        _ ≤ L*b := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right P.hb.le hs₁) hL.le
        _ = b*L := mul_comm _ _
        _ ≤ dF := (le_div_iff₀ hL).mp hb
    refine (JetKernel.localize_normAt_le_of_coefficients_le _ κF ρ _
      O.shell.dStar.property _ (b*s.val) (mul_nonneg P.hb.le s.property.le) ?_ ?_ ?_).trans
      (ENNReal.ofReal_le_ofReal hComp)
    · intro w
      fin_cases w <;> simpa [coefficientRgCompensatingJet] using hparts.1
    · intro w j
      fin_cases w <;> fin_cases j
      all_goals first
        | simpa [coefficientRgCompensatingJet] using hparts.2.1
        | simpa [coefficientRgCompensatingJet] using hparts.2.2
    · simp [coefficientRgCompensatingJet, mul_nonneg P.hb.le s.property.le]
  obtain ⟨⟨⟨PF⟩, _⟩, _⟩ := hPair i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans (min_le_left _ _)) y O (P.chart i y)
  have hSmall : (c₁/cΓ)*(dF+dCold) ≤ 1 := by
    calc
      _ ≤ (c₁/cΓ)*(cΓ/(2*c₁)+cΓ/(2*c₁)) :=
        mul_le_mul_of_nonneg_left (add_le_add hdFcap hdColdCap) (by positivity)
      _ = 1 := by field_simp; ring
  rw [show V = physicalNativeUVBulkKernel O (J.add U.toJetKernel) from
    congrArg (physicalNativeUVBulkKernel O) hU]
  exact physicalNativeUVBulkKernel_split_of_twoWeights O J U.toJetKernel hκF' PF
    hκ.le hρ hReserve hdF.le hdCold.le hJnorm hBnorm hSmall

end TiltedIsing.Impl.RG.Packet3

