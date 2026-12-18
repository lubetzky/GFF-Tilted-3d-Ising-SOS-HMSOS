-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionDefinedLengthTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionCarrierProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionConsumerLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleRootProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVChartExponent
import Mathlib.Tactic

/-! # Exponential carrier transfer for defined section lengths -/

public section

open Classical TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- A defined literal section length transports its physical pinned mass to the same
small-tuple carrier with the exponential weight split into regular length and emitter distance.
The residual factor is the connected-degree geometric factor used by the selected profile sum. -/
theorem uvSectionNativeHistory_lengthWeightedCarrierPoint
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s₀ : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s₀ b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    {R κ' s' Cint Cgram κ s c₁ cΓ κ₀ κ₁ : ℝ}
    (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) R)
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ' s' Cint Cgram)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y)
        (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0)) κ s c₁ cΓ)
    (hs1 : s ≤ 1)
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient
      (sourceFastSetup d.frame.family d.frame.member) w (some 0)‖ +
        ‖lastMode_compensatingJetCoefficient
          (sourceFastSetup d.frame.family d.frame.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {ρ sc Abar t tRoot : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hAbar : 0 < Abar)
    (ht : t = ρ * Real.sqrt sc * Abar)
    (htRoot : 0 < tRoot)
    (hr : d.receivingRadius ≠ 0)
    (hA : uvExternalL1 d.T (P.cut d.i) d.G.twist *
      uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar)
    {k n : ℕ} (i : Fin (n+2)) (h : UVNativeFieldHistory d.T k) {L : ℝ}
    (hLength : uvSectionNativeOmissionLength F d.hT 0 i h = some L)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ q : UVSmallTupleCarrier F d.T k,
      uvSmallTupleToField q = h ∧ q.2.val.degree = n+2 ∧
      uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h *
        ENNReal.ofReal (Real.exp (a * Real.sqrt (sc * L))) ≤
      (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius tRoot d.frame (P.O d.i d.y)
        (fun j => uvSlotOfDegree n i j.2) ⟨k, q⟩ *
        ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2))) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt
          (sc * q.2.val.regularLength F d.hT q.1))) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt
          (sc * (uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)))) := by
  obtain ⟨q, hqField, hqDegree, hTransport⟩ :=
    uvSectionNativeHistory_chartScale_rowTransport_of_definedLength d hR hC H hs1 hk0 hk1 hq
      hρ hsc hAbar ht hr hA i h hLength
  refine ⟨q, hqField, hqDegree, ?_⟩
  have hdegree : n+2 = physicalT3OuterEmittedDegree h.val := by
    have hfieldDegree := uvSmallTupleToField_degree q
    rw [hqField] at hfieldDegree
    omega
  have hFieldLength :
      uvSectionFieldLength F d.hT 0 (Equiv.swap i 0) (uvSmallTupleToField q) =
        some (q.2.val.regularLength F d.hT q.1 +
          uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1) := by
    rw [uvSectionFieldLength_eq_consumerCarrierLength_of_pin
      d.hT 0 i (Equiv.swap i 0) q hqDegree (by simp)]
    exact uvSectionConsumerCarrierLength_toField d.hT 0 i q
  have hLength' :
      uvSectionNativeOmissionLength F d.hT 0 i (uvSmallTupleToField q) = some L := by
    rw [hqField]
    exact hLength
  have hdegreeQ : n+2 = physicalT3OuterEmittedDegree (uvSmallTupleToField q).val := by
    calc
      n+2 = physicalT3OuterEmittedDegree h.val := hdegree
      _ = physicalT3OuterEmittedDegree (uvSmallTupleToField q).val :=
        (congrArg (fun z : UVNativeFieldHistory d.T k =>
          physicalT3OuterEmittedDegree z.val) hqField).symm
  have hLengthEq : L = q.2.val.regularLength F d.hT q.1 +
      uvSectionEmitterDistance d.T 0
        (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1 := by
    unfold uvSectionNativeOmissionLength at hLength'
    rw [if_pos hdegreeQ] at hLength'
    rw [hFieldLength] at hLength'
    exact (Option.some.inj hLength').symm
  have hregular : 0 ≤ q.2.val.regularLength F d.hT q.1 :=
    uvNativeTuple_regularLength_nonneg F d.hT q.1 q.2.val
  have hdistance : 0 ≤ uvSectionEmitterDistance d.T 0
      (q.2.val.emitter (uvSlotOfDegree n i q)).2 := by
    unfold uvSectionEmitterDistance
    exact momentumNorm_nonneg _
  have hExp : Real.exp (a * Real.sqrt (sc * L)) ≤
      Real.exp (a * Real.sqrt (sc * q.2.val.regularLength F d.hT q.1)) *
        Real.exp (a * Real.sqrt
          (sc * (uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1))) := by
    rw [hLengthEq, Real.sqrt_mul hsc.le, Real.sqrt_mul hsc.le, Real.sqrt_mul hsc.le]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdistPlus : 0 ≤ uvSectionEmitterDistance d.T 0
        (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1 :=
      add_nonneg hdistance (show (0 : ℝ) ≤ 1 by norm_num)
    have hroot := uvSqrt_add_le hregular hdistPlus
    have hroot' : Real.sqrt (q.2.val.regularLength F d.hT q.1 +
        uvSectionEmitterDistance d.T 0
          (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1) ≤
        Real.sqrt (q.2.val.regularLength F d.hT q.1) +
          Real.sqrt (uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1) := by
      simpa only [add_assoc] using hroot
    have hrootScaled : Real.sqrt sc * Real.sqrt
        (q.2.val.regularLength F d.hT q.1 +
          uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1) ≤
        Real.sqrt sc * (Real.sqrt (q.2.val.regularLength F d.hT q.1) +
          Real.sqrt (uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)) :=
        by
          gcongr
          all_goals first | exact hroot' | positivity
    have hrootScaled' : a * (Real.sqrt sc * Real.sqrt
        (q.2.val.regularLength F d.hT q.1 +
          uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)) ≤
        a * (Real.sqrt sc * (Real.sqrt (q.2.val.regularLength F d.hT q.1) +
          Real.sqrt (uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1))) :=
        by
          gcongr
          all_goals first | exact hrootScaled | positivity
    calc
      _ ≤ a * Real.sqrt sc *
          (Real.sqrt (q.2.val.regularLength F d.hT q.1) +
            Real.sqrt (uvSectionEmitterDistance d.T 0
              (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)) := by
        simpa only [mul_assoc] using hrootScaled'
      _ = a * (Real.sqrt sc * Real.sqrt (q.2.val.regularLength F d.hT q.1)) +
          a * (Real.sqrt sc * Real.sqrt (uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)) := by
        rw [mul_add]
        exact congrArg₂ (· + ·)
          (mul_assoc a (Real.sqrt sc)
            (Real.sqrt (q.2.val.regularLength F d.hT q.1)))
          (mul_assoc a (Real.sqrt sc)
            (Real.sqrt (uvSectionEmitterDistance d.T 0
              (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)))
    done
  have hregularWeight : 0 ≤ ENNReal.ofReal (Real.exp
      (a * Real.sqrt (sc * q.2.val.regularLength F d.hT q.1))) := by positivity
  have hdistanceWeight : 0 ≤ ENNReal.ofReal (Real.exp
      (a * Real.sqrt (sc * (uvSectionEmitterDistance d.T 0
        (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)))) := by positivity
  have hExpENN : ENNReal.ofReal (Real.exp (a * Real.sqrt (sc * L))) ≤
      ENNReal.ofReal (Real.exp (a * Real.sqrt
          (sc * q.2.val.regularLength F d.hT q.1))) *
        ENNReal.ofReal (Real.exp
          (a * Real.sqrt (sc * (uvSectionEmitterDistance d.T 0
            (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hExp
  let chart : ℝ := ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2-2)
  let rowBudget : ℝ := sc⁻¹^2 * Abar⁻¹
  have hchart : 0 < chart := by
    dsimp [chart]
    positivity
  have hbudget : 0 ≤ rowBudget := by
    dsimp [rowBudget]
    positivity
  have hmassDiv :
      uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h ≤
      (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius t d.frame (P.O d.i d.y)
        (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩ * ENNReal.ofReal rowBudget) /
        ENNReal.ofReal chart := by
    have hchartZero : ENNReal.ofReal chart ≠ 0 := (ENNReal.ofReal_pos.mpr hchart).ne'
    have hchartTop : ENNReal.ofReal chart ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.le_div_iff_mul_le (Or.inl hchartZero) (Or.inl hchartTop)).2 hTransport
  have hscPow : sc^(((n+2 : ℕ) : ℝ)/2-2) =
      (Real.sqrt sc)^(n+2) / sc^2 := by
    rw [Real.rpow_sub hsc (((n+2 : ℕ) : ℝ)/2) 2,
      Real.rpow_div_two_eq_sqrt ((n+2 : ℕ) : ℝ) hsc.le]
    rw [Real.rpow_natCast (Real.sqrt sc) (n+2)]
    exact congrArg (fun z : ℝ => (Real.sqrt sc)^(n+2) / z)
      (Real.rpow_natCast sc 2)
  have htPos : 0 < t := by rw [ht]; positivity
  have hfactorReal :
      ((t / tRoot)^(n+2) * rowBudget / chart) =
        Abar⁻¹ * (Abar / tRoot)^(n+2) := by
    dsimp [rowBudget, chart]
    rw [hscPow, ht]
    field_simp [ne_of_gt hρ, ne_of_gt hsc, ne_of_gt hAbar,
      ne_of_gt htRoot, ne_of_gt htPos]
    <;> ring_nf
  have hratioReal :
      t^(n+2) = tRoot^(n+2) * (t/tRoot)^(n+2) := by
    rw [div_pow]
    have hrootPowNe : tRoot^(n+2) ≠ 0 :=
      pow_ne_zero (n+2) (a := tRoot) (ne_of_gt htRoot)
    calc
      t^(n+2) = (tRoot^(n+2) * t^(n+2)) / tRoot^(n+2) :=
        (mul_div_cancel_left₀ (b := t^(n+2)) (a := tRoot^(n+2)) hrootPowNe).symm
      _ = tRoot^(n+2) * (t^(n+2) / tRoot^(n+2) : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_assoc (tRoot^(n+2)) (t^(n+2)) ((tRoot^(n+2))⁻¹)
  have hRowPow : t^q.2.val.degree = t^(n+2) :=
    congrArg (fun m : ℕ => t^m) hqDegree
  have hRootPow : tRoot^q.2.val.degree = tRoot^(n+2) :=
    congrArg (fun m : ℕ => tRoot^m) hqDegree
  have hBaseRatio :
      uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
          d.receivingRadius t d.frame (P.O d.i d.y)
          (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩ =
        uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
          d.receivingRadius tRoot d.frame (P.O d.i d.y)
          (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩ *
          ENNReal.ofReal ((t/tRoot)^(n+2)) := by
    unfold uvSlottedLongCarrierBaseMass
    rw [hRowPow, hRootPow, hratioReal]
    rw [ENNReal.ofReal_mul (pow_nonneg (le_of_lt htRoot) (n+2))]
    let scaleWeight : ℝ≥0∞ := ENNReal.ofReal ((t / tRoot)^(n+2))
    let factorWeight : ℝ≥0∞ :=
      ‖physicalT3OuterAllocatedBBFFactor F β d.ξ d.hT (P.cut d.i) d.G.twist
        (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y)
          (P.cut d.i) d.receivingRadius d.G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
        (q.2.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ
    let pinWeight : ℝ≥0∞ := ENNReal.ofReal
      (uvPinnedLegNorm d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
        d.receivingRadius (q.2.val.emitter (uvSlotOfDegree n i q)).2)
    have hSwap : scaleWeight * (factorWeight * pinWeight) =
        factorWeight * (pinWeight * scaleWeight) := by
      calc
        _ = factorWeight * (scaleWeight * pinWeight) := mul_left_comm _ _ _
        _ = _ := congrArg (fun z : ℝ≥0∞ => factorWeight * z)
          (mul_comm scaleWeight pinWeight)
    have hReorder := congrArg
      (fun z : ℝ≥0∞ => ENNReal.ofReal (tRoot^(n+2)) * z) hSwap
    simpa only [scaleWeight, factorWeight, pinWeight, mul_assoc] using hReorder
  have hratioENN : ENNReal.ofReal rowBudget / ENNReal.ofReal chart =
      ENNReal.ofReal (rowBudget / chart) := by
    rw [← ENNReal.ofReal_div_of_pos hchart]
  have hratioPowNonneg : 0 ≤ (t/tRoot)^(n+2) :=
    pow_nonneg (div_nonneg (le_of_lt htPos) (le_of_lt htRoot)) _
  have hfactorENN : ENNReal.ofReal ((t/tRoot)^(n+2)) *
      (ENNReal.ofReal rowBudget / ENNReal.ofReal chart) =
      ENNReal.ofReal (Abar⁻¹ * (Abar/tRoot)^(n+2)) := by
    rw [hratioENN, ← ENNReal.ofReal_mul hratioPowNonneg]
    congr 1
    calc
      (t / tRoot)^(n+2) * (rowBudget / chart) =
          ((t / tRoot)^(n+2) * rowBudget) / chart := by ring
      _ = Abar⁻¹ * (Abar / tRoot)^(n+2) := hfactorReal
  have hScaleFactor :
      (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius t d.frame (P.O d.i d.y)
        (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩ * ENNReal.ofReal rowBudget) /
        ENNReal.ofReal chart =
      (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius tRoot d.frame (P.O d.i d.y)
        (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩) *
        ENNReal.ofReal (Abar⁻¹ * (Abar / tRoot)^(n+2)) := by
    calc
      _ = (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
            d.receivingRadius t d.frame (P.O d.i d.y)
            (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩) *
          (ENNReal.ofReal rowBudget / ENNReal.ofReal chart) := by
          simp only [div_eq_mul_inv]
          ac_rfl
      _ = (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
            d.receivingRadius tRoot d.frame (P.O d.i d.y)
            (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩) *
          (ENNReal.ofReal ((t/tRoot)^(n+2)) *
            (ENNReal.ofReal rowBudget / ENNReal.ofReal chart)) := by
          rw [hBaseRatio]
          ac_rfl
      _ = _ := by rw [hfactorENN]
  have hmass :
      uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h ≤
      uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
        d.receivingRadius tRoot d.frame (P.O d.i d.y)
        (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩ *
        ENNReal.ofReal (Abar⁻¹ * (Abar/tRoot)^(n+2)) := by
    rw [hScaleFactor] at hmassDiv
    exact hmassDiv
  calc
    _ ≤ (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
          d.receivingRadius tRoot d.frame (P.O d.i d.y)
          (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩ *
        ENNReal.ofReal (Abar⁻¹ * (Abar/tRoot)^(n+2))) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt (sc * L))) :=
      mul_le_mul' hmass le_rfl
    _ ≤ (uvSlottedLongCarrierBaseMass β d.ξ d.hT d.G d.nativeIx (P.cut d.i)
          d.receivingRadius tRoot d.frame (P.O d.i d.y)
          (fun j => uvSlotOfDegree n i j.2) ⟨k,q⟩ *
        ENNReal.ofReal (Abar⁻¹ * (Abar/tRoot)^(n+2))) *
        (ENNReal.ofReal (Real.exp (a * Real.sqrt
          (sc * q.2.val.regularLength F d.hT q.1))) *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (sc * (uvSectionEmitterDistance d.T 0
              (q.2.val.emitter (uvSlotOfDegree n i q)).2 + 1))))) :=
      mul_le_mul' le_rfl hExpENN
    _ = _ := by rw [← mul_assoc]

end TiltedIsing.Impl.RG.Packet3
