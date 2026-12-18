-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedChart
public import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightCriticalInput
import TiltedIsing.Impl.RG.CoefficientRgInitialRemainderBudget
import Mathlib.Tactic

/-! # The physical matching readouts on the symmetric HMSOS chart -/

public section

namespace TiltedIsing.Impl.RG

open Filter Dimers Lozenge
open scoped ComplexConjugate ENNReal

private theorem hmsosEqualWeight_endpointNorm_le_of_spatialReserve
    (ε : ConditionalRGDegreeParameter) (s κ κ' : {u : ℝ // 0 < u})
    (hκ : κ.val ≤ κ'.val) (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε s κ W ≤ conditionalRGInfraredEndpointNorm ε s κ' W := by
  rw [← one_mul (conditionalRGInfraredEndpointNorm ε s κ' W)]
  refine conditionalRGInfraredEndpointNorm_le_of_termwise ε ε s s κ κ' W 1 fun n _ α x => ?_
  rw [one_mul]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ (by norm_num))
    (conditionalRGPositionTreeLength_nonneg s.val x)

/-- The actual HMSOS first integration supplies the finite endpoint and the
continuous, real matching readouts on one moving chart. The order of
choices is degree reserve, then chart and scalar bounds, then temperature,
split and packing. The compensated critical flow uses these readouts
from the same signed kernel (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
@[expose] def HmsosEqualWeightMatchingReadouts [LinearOrder FieldOccurrence]
    (ε : ConditionalRGDegreeParameter) (ρ : ℝ) : Prop :=
    let c : {u : ℝ // 0 < u} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ (A : HmsosEqualWeightMovingSourceClass c.val)
      (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
      (a κ r : {u : ℝ // 0 < u}) (Cd cd B R : ℝ),
    ∃ hp : ∀ y ω ω', ω ≠ ω' →
        2 * r.val < momentumTorusDistance ((D y).shell.p ω) ((D y).shell.p ω'),
      0 < Cd ∧ 0 < cd ∧ 1 ≤ B ∧ 0 < R ∧
      (∀ y, let P := sourceFastSetup A.fastFamily y
        (D y).shell.dStar = A.s ∧
        movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p ∧
        (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
        (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
        (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
        (∀ q, (D y).shell.chi q = P.chi q)) ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (hmsosEqualWeightFamily.slice β).betaRange),
        ∀ (Q : RGCoefficientSplitCertificate (hmsosEqualWeightFamily.slice β) β hβ () trivial)
          (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)),
        let V := movingFirstStepSignedKernel Q A.data L T 1 sites
        let d := Cd * Real.exp (-cd * Real.rpow β (2 / 5 : ℝ))
        ∃ hK : ∀ y, anchoredKernelNorm (V y) a c ≠ ⊤,
          let W := fun y => movingFirstStepPhysicalInteraction Q L T A.data y sites a c r
            (D y).shell.p (hp y) (hK y)
          let U := fun y => (W y).toJetKernel
          let σ := fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0
          let g := fun y => (((U y).localReadout A.s.val).slope 0 0,
            ((U y).localReadout A.s.val).slope 0 1)
          (∀ y, conditionalRGInfraredEndpointNorm ε A.s κ (W y).kernel ≤ ENNReal.ofReal d) ∧
          (∀ y, (U y).normAt κ.val ρ A.s.val ≤ ENNReal.ofReal d) ∧
          (Continuous fun y => ((U y).localReadout
            (infraredScale (criticalHalfCutoff (D y)).shell 0)).quartic.re) ∧
          (∀ y, let sh := infraredScale (criticalHalfCutoff (D y)).shell 0
            (U y).PhysicalReal ∧
            (sourceRGRemainder sh (U y)).PhysicalReal ∧
            (sourceRGRemainder sh (U y)).normAt κ.val ρ sh ≤ ENNReal.ofReal (R * d)) ∧
          (∀ M ≥ 0, ∀ y, physicalChartParameterNorm y.val ≤ M * d →
            conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff (D y)).shell.dStar κ
              (coefficientRgJetKernelOrdered
                (coefficientRgCompensatedInitialInteraction (U y) A.s.val y.val)) ≤
              ENNReal.ofReal ((2 + 64 * Real.rpow ε.val (-2 : ℝ) * M) * d)) ∧
          Continuous σ ∧ Continuous g ∧
          (∀ y, (conditionalRGInfraredEndpointNorm ε A.s κ (W y).kernel).toReal +
            ‖((U y).localReadout A.s.val).quartic‖ + (A.s.val⁻¹ * ‖σ y‖ + ‖g y‖) ≤ d) ∧
          ∀ y (E : TorusFirstTreesPlanarSourceEdge) (O : CoefficientRgMatchedBulkFlowOutput (D y) κ.val ρ),
            O.beta = β → Cd ≤ O.movingConstant → O.movingExponent = cd →
            ∃ state free, CoefficientRgHmsosInitialSourceBounds O
              (movingFirstStepBulkKernel Q A.data L T sites y)
              (movingFirstStepBareSingleEdge (hmsosEqualWeightFamily.slice β) β () A.data y L T sites E)
              E.toFirstSourceEdge B state free

/-- The signed first-step estimates and the one-edge scale-zero bounds
on the chosen HMSOS chart hold with common numerical parameters. A
nonnegative degree weight up to `ε⁻¹` suffices. The local-subtraction
estimate uses the auxiliary weight `max 1 ρ`, still inside the same
ordered endpoint reserve. -/
theorem hmsosEqualWeight_matchingReadouts_of_externalInputs
    [LinearOrder FieldOccurrence]
    (ε : ConditionalRGDegreeParameter) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    HmsosEqualWeightMatchingReadouts ε ρ := by
  classical
  unfold HmsosEqualWeightMatchingReadouts
  intro c
  have hc : 1 ≤ c.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  obtain ⟨A, D, r, hD⟩ := hmsosEqualWeightMovingOuterChart_nonempty hc
  have hp (y : DressedSourceParameter A.s.val A.b) (ω ω' : Fin 2) (hne : ω ≠ ω') :
      2 * r.val < momentumTorusDistance ((D y).shell.p ω) ((D y).shell.p ω') :=
    (hD y).2.2.2.2.2.2 ω ω' hne
  obtain ⟨a, κ₁, _, E, q, _, _, hE, hq, hEnd⟩ :=
    hmsosEqualWeight_signedEndpoint_of_externalInputs ε A hexistence hparity
  obtain ⟨C, hC, hreadouts⟩ := coefficientRgMovingFirstStep_matchingFields_of_signedBounds a c A.s
  obtain ⟨Cq, hCq, hquartic⟩ := movingFirstStep_quarticReadout_of_anchoredNorm a c
  let Cd := E + Cq * E + C * E
  have hCd : 0 < Cd := by dsimp [Cd]; positivity
  obtain ⟨B, rate, b, hB, hrate, hb, hsource⟩ :=
    hmsosEqualWeight_initialSourceBounds_of_externalInputs hc hCd A hexistence hparity
  let cd := min q rate
  have hsqrt : 0 < Real.sqrt A.s.val := Real.sqrt_pos.mpr A.s.property
  let budget := min b (A.constants.externalExponent / 4)
  let κ : {u : ℝ // 0 < u} :=
    ⟨min κ₁.val (budget / Real.sqrt A.s.val),
      lt_min κ₁.property (div_pos (lt_min hb (by positivity [A.constants.externalExponent_pos])) hsqrt)⟩
  have hκle : κ.val ≤ κ₁.val := min_le_left _ _
  have hκbudget : κ.val * Real.sqrt A.s.val ≤ budget :=
    (le_div_iff₀ hsqrt).mp (min_le_right _ _)
  have hρc : 2 * ρ ≤ c.val := by
    change 2 * ρ ≤ 4 / ε.val
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr ε.property.1.le]
  obtain ⟨P, hP, hrem⟩ := sourceRGRemainder_normAt_le_of_normAt κ.property
  let ρ' := max 1 ρ
  have hρ' : 1 ≤ ρ' := le_max_left _ _
  have hρε₁ : 1 ≤ ε.val⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ ε.property.1).mpr (by simpa using ε.property.2.le)
  have hρ'ε : ρ' ≤ ε.val⁻¹ := max_le hρε₁ hρε
  let R := 2 * (1 + (6 * ρ' ^ 2 + ρ' ^ 4) * (P * ρ'⁻¹ ^ 2))
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨A, D, a, κ, r, Cd, cd, B, R, hp, hCd, lt_min hq hrate, hB, hR, ?_, ?_⟩
  · intro y
    obtain ⟨hscale, hpoints, hsym, hlinear, hA, hχ, _⟩ := hD y
    exact ⟨hscale, hpoints, hsym, hlinear, hA, hχ⟩
  apply (hEnd.and hsource).mono
  rintro β ⟨hEndβ, hSourceβ⟩ hβ Q L T sites V d
  let t := Real.exp (-q * Real.rpow β (2 / 5 : ℝ))
  let t' := Real.exp (-cd * Real.rpow β (2 / 5 : ℝ))
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hβpos := (hmsosEqualWeightFamily.slice β).beta_positive β hβ
  have htime : t ≤ t' := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (Real.rpow_nonneg hβpos.le _)
  obtain ⟨hAnchor, hEndpoint, hCont, hReal⟩ := hEndβ hβ Q L T sites
  have hpCont w : Continuous fun y => (D y).shell.p w :=
    (movingFirstStepFermiPoints_continuous A.fastFamily w).congr fun y => congrFun (hD y).2.1 w
  obtain ⟨hσ, hg, hsmall, _⟩ :=
    hreadouts Q L T sites A.data D r hp (E * t) (mul_nonneg hE.le ht)
      hCont (hpCont 0) (fun y => (D y).opposite_zeros) hReal hAnchor
  have hK y : anchoredKernelNorm (V y) a c ≠ ⊤ :=
    (lt_of_le_of_lt (hAnchor y) ENNReal.ofReal_lt_top).ne
  let W y := movingFirstStepPhysicalInteraction Q L T A.data y sites a c r
    (D y).shell.p (hp y) (hK y)
  have hd : 0 ≤ d := mul_nonneg hCd.le (Real.exp_pos _).le
  have hEraw y : conditionalRGInfraredEndpointNorm ε A.s κ (W y).kernel ≤ ENNReal.ofReal (E * t) :=
    (hmsosEqualWeight_endpointNorm_le_of_spatialReserve ε A.s κ κ₁ hκle _).trans (by
      rw [movingFirstStepPhysical_endpointNorm_eq_of_reflectedLattice (W y) (V y) (fun _ _ _ => rfl)]
      exact hEndpoint y (D y).shell.p)
  have hEdu : E * t ≤ d := by
    have hECd : E ≤ Cd := by dsimp [Cd]; nlinarith [hC.le, hCq.le]
    exact mul_le_mul hECd htime ht hCd.le
  have hE₀ y := (hEraw y).trans (ENNReal.ofReal_le_ofReal hEdu)
  have hnorm y (s : {u : ℝ // 0 < u}) (w : ℝ) (hw : 0 ≤ w) (hwε : w ≤ ε.val⁻¹) :
      (W y).toJetKernel.normAt κ.val w s.val ≤
      conditionalRGInfraredEndpointNorm ε s κ (W y).kernel :=
    ((W y).toJetKernel.normAt_le_initialMomentNorm κ.val w s.val s.property.le).trans
      ((W y).initialMomentNorm_le_endpointNorm ε s κ w hw hwε)
  obtain ⟨hcont, hquartBound⟩ := hquartic V (fun y ω => -(D y).shell.p ω) hCont (fun ω => (hpCont ω).neg) (E * t)
    (mul_nonneg hE.le ht) hAnchor
  have hquartEq y : (∑' x : RGAnchoredPositionTuple 3,
      initialEndpoint_fermiKernel (V y) (fun ω => -(D y).shell.p ω) 4 rgLocalQuarticLabels x.val) =
      (W y).toJetKernel.symbol 3 id 0 := by
    exact (movingFirstStep_quarticReadout_eq_of_reflectedLattice (W y) (V y)
      (fun _ _ _ => rfl)).symm
  refine ⟨hK, hE₀, fun y => (hnorm y A.s ρ hρ hρε).trans (hE₀ y), ?_, ?_, ?_, hσ, hg, ?_, ?_⟩
  · exact Complex.continuous_re.comp (hcont.congr hquartEq)
  · intro y
    let sh : {u : ℝ // 0 < u} := ⟨A.s.val / 2, half_pos A.s.property⟩
    have hsh : infraredScale (criticalHalfCutoff (D y)).shell 0 = sh.val := by
      rw [criticalHalfCutoff_scale, infraredScale_succ]
      simp [infraredScale, (hD y).1, sh]
    rw [hsh]
    have hhalf : (W y).toJetKernel.normAt κ.val ρ' sh.val ≤ ENNReal.ofReal (2 * d) := by
      refine (hnorm y sh ρ' (zero_le_one.trans hρ') hρ'ε).trans
        ((conditionalRGInfraredEndpointNorm_le_of_scale_le ε sh A.s κ
        (by dsimp [sh]; linarith [A.s.property]) _).trans ?_)
      have he : A.s.val / sh.val = 2 := by dsimp [sh]; field_simp [A.s.property.ne']
      rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_right (hE₀ y) _
    have hW : (W y).toJetKernel.PhysicalReal :=
      movingFirstStep_physicalReal_of_signedCoefficients _ (V y) (fun _ _ _ => rfl)
        (hReal y) (D y).opposite_zeros
    refine ⟨hW, hW.sourceRGRemainder sh.val, ?_⟩
    have h := hrem (D y).shell.p (W y).toJetKernel ρ' sh.val (2 * d)
      hρ' sh.property (by positivity) hhalf
    rw [show (1 + (6 * ρ' ^ 2 + ρ' ^ 4) * (P * ρ'⁻¹ ^ 2)) * (2 * d) = R * d by
      dsimp [R]; ring] at h
    refine le_trans ?_ h
    unfold JetKernel.normAt
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_left
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hρ (le_max_right 1 ρ) (n + 2)) (Real.rpow_nonneg sh.property.le _))
  · intro M hM y hy
    have hordered : conditionalRGInfraredEndpointNorm ε A.s κ
        (coefficientRgJetKernelOrdered (W y).toJetKernel) ≤ ENNReal.ofReal d := by
      refine (conditionalRGInfraredEndpointNorm_mono ε A.s κ (W' := (W y).kernel) ?_).trans (hE₀ y)
      intro n α x
      by_cases hn : 2 ≤ n
      · simp [coefficientRgJetKernelOrdered, RenormalizedQuasiparticleInteraction.toJetKernel, hn]
      · simp [coefficientRgJetKernelOrdered, RenormalizedQuasiparticleInteraction.toJetKernel, hn]
    have hmass : ‖y.val.1‖ ≤ M * d := (calc
        ‖y.val.1‖ = Real.sqrt (‖y.val.1‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
        _ ≤ physicalChartParameterNorm y.val := by
          unfold physicalChartParameterNorm
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y.val.2.1‖, sq_nonneg ‖y.val.2.2‖])).trans hy
    exact coefficientRgCompensatedInitialInteraction_endpointNorm_halfScale_le ε A.s
      (criticalHalfCutoff (D y)).shell.dStar κ (by rw [← (hD y).1]; rfl)
      (W y).toJetKernel y.val hd hM hordered hmass
  · intro y
    have hEreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hEraw y)
    rw [ENNReal.toReal_ofReal (mul_nonneg hE.le ht)] at hEreal
    have hquart := hquartBound y
    change ‖∑' x : RGAnchoredPositionTuple 3,
      initialEndpoint_fermiKernel (V y) (fun ω => -(D y).shell.p ω) 4 rgLocalQuarticLabels x.val‖ ≤ _ at hquart
    rw [hquartEq y] at hquart
    exact (add_le_add (add_le_add hEreal hquart) (hsmall y)).trans (calc
      E * t + Cq * (E * t) + C * (E * t) = Cd * t := by dsimp [Cd]; ring
      _ ≤ Cd * t' := mul_le_mul_of_nonneg_left htime hCd.le)
  · intro y E₁ O hβeq hCdle hcdEq
    exact hSourceβ hβ Q y L T sites E₁ (D y) O hβeq hCdle
      (by rw [hcdEq]; exact min_le_right q rate) κ.property.le hρ hρc
      (congrArg Subtype.val (hD y).1) hκbudget

/-- The centered free state in the one-edge estimate is scale zero of the
localized bare trajectory with the same causal normalization. Its contact
subtraction has zero weight in the initial chart (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgHmsosInitialSourceBounds.initialDefect_of_causal
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    {w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {bare : Finset FieldOccurrence → ℂ} {e : CoefficientRgEdge} {B C : ℝ}
    {state free₀ : SourceRGRawSourceSpace}
    (h : CoefficientRgHmsosInitialSourceBounds O w bare e B state free₀)
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 32) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) :
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    let K₀ : SourceRGRawKernel := fun n α x =>
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare D.shell.p) n α (fun i => x i + u)
    let K := sourceRGRawFreeRemainderTrajectory O.prescribedHistory (sourceRGRawMarginalRemainder K₀)
    ∃ (T : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace)
      (free : ℕ → SourceRGRawSourceSpace),
      (∀ j i, free j i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
        K j (2 * i.1 + 2) i.2.1 i.2.2) ∧
      (∀ j, ‖T j‖ ≤ 289 / 512 ∧ T j (free j) = free (j + 1)) ∧
      ‖state - free 0‖ ≤ B * O.dBeta := by
  intro u K₀ K
  obtain ⟨T, free, hzero, hfree, hstep, _⟩ := O.sourceFreeRemainderChart_of_initialState hflow
    hnorm hsmall le_rfl hκ hρ K₀ free₀ h.free_coordinate
  exact ⟨T, free, hfree, hstep, hzero.symm ▸ h.initial_defect⟩

/-! ## Statement

`U` is the zero-source signed first-step kernel in the Fermi chart of
`D`. Its endpoint finiteness, reality, and self-energy and slope
bounds supply the first-step fields of `CoefficientRgPhysicalMatchingInputs`.
The matching estimates appear in the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. At the half-chart
scale the quartic and the localized remainder obey the common bounds
needed in Lemma 5.28 [`lem:critical-data-moving-dispersion`]. The compensated endpoint estimate uses the
matching radius of the proof of Theorem 5.29 [`thm:matched-bulk-flow`] and the endpoint norm of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`].
All these bounds use the same prefactor and decay rate, chosen before temperature.
The one-edge estimate allows a larger prefactor for the compensated budget
with its original readout constant `B`.
The smaller of the two temperature rates and the smaller spatial radius
let the same constants control the one-edge source of this class. The
reality field uses half-chart units.
-/

end TiltedIsing.Impl.RG
