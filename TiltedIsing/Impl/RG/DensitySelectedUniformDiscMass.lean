-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedDiscMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import TiltedIsing.Impl.RG.CoefficientRgMatchedSourceProducer
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePrescribedRawDefect
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialUniform
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge Weak51
open scoped ENNReal

local instance selectedUniformDiscFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- On the fixed selected chart the full singleton has uniformly bounded disc
mass, and the signed difference from the bare singleton has mass of order
the selected temperature amplitude. -/
theorem P188.Selection.initialDiscMasses_along_of_prescribedExponent
    {F : Family} (hF : Admissible F) (hP : HoneycombTorusParitySignInput)
    (hL : FreeLiquidLawExistenceInput)
    {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (S : P188.Selection F W support) {c P₀ κ ρ : ℝ}
    (hc : 1 ≤ c) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hP₀ : 0 < P₀)
    (hFree : ∀ i : W.weights, P₀ ≤ freeDimerPressure i.val)
    (hOuter : Packet3.VacuumPlanarMemberOuterCap S.P.C c P₀)
    (hSpatial : S.a.val ≤ min (min (min S.P.C.externalExponent S.P.C.rowExponent) 1 / 2)
      (P₀ / 48) / 2)
    (hSpace : κ * Real.sqrt S.s.val ≤ S.a.val / 2)
    (hDegree : 2 * ρ * Real.sqrt S.s.val ≤ c)
    (hRate : S.q.val ≤ min F.D.c₀ ((3 * P₀ / 32) * F.D.c₀)) :
    ∃ B I : ℝ, 0 < B ∧ 0 < I ∧ P188.Along S (fun {β x y hb hx w} d
      (T : Packet8NativeTrajectoryAt hb hx w d) =>
      ∀ r : Fin 3,
        let U := movingFirstStepBareSingleEdge (F.D.slice β) β (x, y)
          (T.packetOne.K T.weight) T.parameter T.packetOne.packingSize
          (T.packetOne.packing T.weight) T.sites (hmsosSampledPlanarSourceEdge (0, r))
        let M (V : Finset FieldOccurrence) := T.bulk V (Finsupp.single (0, r) 1)
        let lift V := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel V T.outer.shell.p)
        let mass (V : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :=
          hmsosSampledSourceDiscWeight κ ρ (infraredScale T.outer.shell 0) 0 i * ‖V i.1 i.2.1 i.2.2‖
        (Summable (mass (sourceRGRawSub (lift M) (lift U))) ∧
          (∑' i, mass (sourceRGRawSub (lift M) (lift U)) i) ≤ B * d) ∧
        (Summable (mass (lift M)) ∧ (∑' i, mass (lift M) i) ≤ I)) := by
  classical
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  let a₀ := min S.P.C.externalExponent S.P.C.rowExponent
  let E := firstStepFamilyExternalCostConstant S.P.C (2 * Real.exp 1 * 1)
  have hE : E * Real.sqrt S.P.C.scale ≤ P₀ / 32 :=
    (mul_le_mul_of_nonneg_right (firstStepFamilyExternalCostConstant_mono S.P.C
      (mul_le_mul_of_nonneg_left hc (by positivity))) (Real.sqrt_nonneg _)).trans hOuter
  have hInputs : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => S.P.C)
      (fun i => freeDimerPressure (S.P.K i).weights) 1 P₀ S.P.C.scale S.P.C.ordinaryMass E
        a₀ S.P.C.externalMass S.P.C.rowMass :=
    ⟨⟨by positivity, hP₀, S.P.C.scale_pos, hE,
      fun i => (hFree i).trans_eq (congrArg freeDimerPressure (S.P.weight_eq i).symm),
      fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
      zero_le_one, lt_min S.P.C.externalExponent_pos S.P.C.rowExponent_pos,
      fun _ => min_le_right _ _, fun _ => min_le_left _ _, fun _ => le_rfl, fun _ => le_rfl⟩
  have hMargin : c * Real.exp 1 * S.P.C.externalMass * Real.sqrt S.P.C.scale ≤ P₀ / 32 := by
    refine le_trans ?_ hOuter
    have hExp : 1 ≤ 6 * Real.exp S.P.C.externalExponent := by
      linarith only [Real.one_le_exp S.P.C.externalExponent_pos.le]
    calc
      _ = 1 * (c * Real.exp 1 * S.P.C.externalMass * Real.sqrt S.P.C.scale) := (one_mul _).symm
      _ ≤ (6 * Real.exp S.P.C.externalExponent) *
          (c * Real.exp 1 * S.P.C.externalMass * Real.sqrt S.P.C.scale) :=
        mul_le_mul_of_nonneg_right hExp (by positivity [S.P.C.externalMass_pos])
      _ = _ := by unfold firstStepFamilyExternalCostConstant; ring
  let line := S.a.val
  have hLine : 0 < line := S.a.property
  have hLineInputs : 2 * line ≤ min a₀ 1 / 2 := by
    have h : line ≤ (min a₀ 1 / 2) / 2 := hSpatial.trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    linarith only [h]
  have hLineExt : 2 * line ≤ S.P.C.externalExponent / 2 :=
    hLineInputs.trans (div_le_div_of_nonneg_right ((min_le_left ..).trans (min_le_left ..)) (by norm_num))
  have hLineRow : 2 * line ≤ S.P.C.rowExponent :=
    hLineInputs.trans ((half_le_self (le_min
      (lt_min S.P.C.externalExponent_pos S.P.C.rowExponent_pos).le zero_le_one)).trans
        ((min_le_left ..).trans (min_le_right ..)))
  have hLineOne : 3 * line ≤ 1 := by
    have h := hLineInputs.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    linarith only [h, hLine]
  have hLinePressure : 6 * line ≤ P₀ / 16 := by
    have h := hSpatial.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 2))
    change line ≤ P₀ / 48 / 2 at h
    linarith only [h]
  have hSmall (i : W.weights) :
      2 * S.P.C.scale < firstIntegrationBoundaryScale (S.P.K i).weights := by
    rw [S.P.scale_eq, S.P.weight_eq]
    exact S.P.small i
  obtain ⟨M, hM, hBound⟩ :=
    coefficientRgMovingBulkSourceRootedDefectRate_uniform_of_prescribedExponent F.D hP hL W
      S.P.fast S.P.K S.P.weight_eq hSmall c hc₀.le hMargin hInputs
      line hLine hLineRow (by linarith only [hLineExt, hLine]) hLineOne hLinePressure
  have hTori : ∀ᶠ β : ℝ in atTop, ∀ ξ : F.K, ∀ n : ℕ,
      ∃ T ∈ (F.D.slice β).tori, n ≤ (T.scale : ℕ) := by
    by_cases hNonempty : F.K.Nonempty
    · exact (eventually_exists_torus_ge_scale hF.1 hNonempty hF.2.2.2).mono fun _ h _ => h
    · exact .of_forall fun _ ξ => (hNonempty ⟨ξ.val, ξ.property⟩).elim
  let a := line / 2
  let Ucap := c^2 * (Real.exp (4*a) * (2 * Real.exp (2*a) * S.P.C.externalMass)^2)
  let Q := (S.s.val^2)⁻¹
  have hQ : 0 < Q := inv_pos.mpr (pow_pos S.s.property _)
  refine ⟨Q * (M / S.B.val), Q * (M + Ucap), by positivity [S.B.property], by positivity, ?_⟩
  unfold P188.Along
  filter_upwards [hBound, hTori, eventually_ge_atTop (0 : ℝ)] with β hBound hTori hβ
  intro h ξ i sites r
  let T := P188.run S β h ξ i sites
  choose torus hT hScale using hTori ξ
  have hExhaust : Tendsto (fun n => ((torus n).scale : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast hScale n) tendsto_natCast_atTop_atTop
  have hMu : (sourceFastSetup (S.P.fast i) T.parameter).mu =
      kasteleynSymbol (S.P.K i).weights := by
    rw [S.P.weight_eq]
    exact kasteleynMovingFastFamilyOf_mu i.val (S.P.Wt i) S.s S.b S.P.hb
      (S.P.hs i) (S.P.hbScale i) T.parameter
  have hExternal k : (S.P.K i).externalMultiplier T.parameter k =
      firstStepFamilyPeriodicExternal (S.P.K i).weights firstParametersProfile.toFun (2*S.P.C.scale) k := by
    rw [S.P.weight_eq]
    exact S.P.external_eq i T.parameter k
  let edge := hmsosSampledPlanarSourceEdge (0, r)
  have hMass := hBound (S.cold β h) i ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β)
    T.split T.parameter (S.P.covariance_eq i T.parameter) hMu hExternal torus hT hExhaust
    S.P.packingSize (S.P.packing i) sites edge
  rw [show edge.toFirstSourceEdge = (0, r) from hmsosSampledPlanarSourceEdge_label _] at hMass
  let rate := min F.D.c₀ ((3 * P₀ / 32) * F.D.c₀)
  let e := Real.exp (-rate * Real.rpow β (2/5))
  have hPow : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg hβ _
  have hRateNN : 0 ≤ rate := S.q.property.le.trans hRate
  have he : e ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRateNN) hPow)
  have he' : e ≤ Real.exp (-S.q.val * Real.rpow β (2/5)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hRate) hPow)
  have hExt' : 2 * a ≤ T.packetOne.C.externalExponent := by
    change 2 * (line / 2) ≤ S.P.C.externalExponent
    linarith only [hLine, hLineExt]
  obtain ⟨⟨hSum, hDefect⟩, ⟨hFullSum, hFull⟩⟩ :=
    T.initialDiscMasses_of_rootedDefect r (by dsimp [a]; positivity) hκ hρ hc₀
      (mul_nonneg hM.le (Real.exp_nonneg _)) hExt' hSpace hDegree hMass
  have hs : infraredScale T.outer.shell 0 = S.s.val := T.outerScale_zero_eq
  conv at hDefect => rhs; rw [hs]
  conv at hFull => rhs; rw [hs]
  refine ⟨⟨hSum, hDefect.trans ?_⟩, ⟨hFullSum, hFull.trans ?_⟩⟩
  · change Q * (M * e) ≤ Q * (M / S.B.val) * coefficientRgMovingScale S.B.val S.q.val β
    calc
      _ ≤ Q * (M * Real.exp (-S.q.val * Real.rpow β (2/5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hM.le) hQ.le
      _ = _ := by
        unfold coefficientRgMovingScale
        field_simp [S.B.property.ne']
  · exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right hM.le he) le_rfl) hQ.le

end TiltedIsing.Impl.RG
