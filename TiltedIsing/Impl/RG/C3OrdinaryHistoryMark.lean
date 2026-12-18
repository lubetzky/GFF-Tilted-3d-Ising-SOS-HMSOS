-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.NativeField
import TiltedIsing.Impl.RG.MatchedSourceReference
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import all TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn
import TiltedIsing.Impl.RG.TracedQuarticInverseBound
import TiltedIsing.Impl.RG.AtomicQuarticFromStoppedFlow
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import all TiltedIsing.Impl.Reference.GMT17PrintedTaylorRatioVariation
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedQuarticBounds
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedRatioBounds
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # The ordinary-history mark on the stopped C.3 run -/

@[expose] public section

open Filter Metric Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped NNReal ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The ordinary-history comparison with one constant
before temperature and a reference read from the actual C.3 run. The
reference field product through depth `j + 2` includes the native scalar
at depth `j + 1`. -/
def Packet8C3OrdinaryHistoryMarkOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Packet8AtomicEventuallyOn P fun {β x y _hb hx} A J =>
    let T := A.trajectory
    let R := packet7C3ReferenceDensityHistory T.native J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
    let g := R.coupling T.quarticLimit
    ∀ j : ℕ,
      |T.history.lambda j - R.quartic g j| +
        |T.normalization.z (j + 1) -
          ((R.field g (j + 2)).val / (R.field g (j + 1)).val - 1)| ≤
        C * P.nativeScale β ⟨(x, y), hx⟩ * (2 : ℝ) ^ (-(j : ℝ) / 8)

/-- On the C.3 interval a successive field quotient reads the native
kinetic ratio at the denominator's depth. -/
theorem packet7C3ReferenceDensityHistory_field_succ_div_sub_one
    (D : AdaptedInfraredCutoffData) (inv : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hfield : ∀ g, |g| < ρ → ∀ j, 0 < (packet7C3Field D g j).re)
    {g : ℝ} (hg : |g| < ρ) (hreal : ∀ j, (packet7C3Field D g j).im = 0) (n : ℕ) :
    let R := packet7C3ReferenceDensityHistory D inv ρ hρ hfield
    (R.field g (n + 1)).val / (R.field g n).val - 1 = (nativeStepRatio D g n).re := by
  intro R
  have hstep : packet7C3Field D g (n + 1) =
      packet7C3Field D g n * (1 + nativeStepRatio D g n) := by
    exact nativeField_succ D g n
  have hre := congrArg Complex.re hstep
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, hreal n, zero_mul, sub_zero] at hre
  change (packet7C3Field D (if |g| < ρ then g else 0) (n + 1)).re /
    (packet7C3Field D (if |g| < ρ then g else 0) n).re - 1 = _
  rw [ite_eq_left hg, hre, mul_comm, mul_div_cancel_right₀ _ (hfield g hg n).ne']
  ring

/-- Sum the C.3 half-rate quartic increments back from the selected limit,
then compare with the physical weighted Banach coordinates. -/
theorem packet8C3QuarticHistory_le_of_tail_and_incrementRate {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d)
    {ρ σ : ℝ} (J : Packet8StoppedReferenceAt T.native ρ σ)
    (hρ : 0 < ρ) (hsmall : |T.quarticLimit| < σ) {X B G : ℝ}
    (hB : 0 ≤ B)
    (hPhys : ∀ j, |T.history.lambda j - T.quarticLimit| ≤ X * d * criticalTailRatio ^ j)
    (hG : |J.inverse T.quarticLimit| ≤ G * d)
    (hInc : ∀ j, ‖packet7C3ComplexQuartic T.native (j+1) (J.inverse T.quarticLimit) -
      packet7C3ComplexQuartic T.native j (J.inverse T.quarticLimit)‖ ≤
        B * |J.inverse T.quarticLimit| * (2 : ℝ) ^ (-(j : ℝ) / 2)) :
    let R := packet7C3ReferenceDensityHistory T.native J.inverse ρ hρ J.field_pos
    let g := R.coupling T.quarticLimit
    ∀ j, |T.history.lambda j - R.quartic g j| ≤
      (X + B * G * (1 - (2 : ℝ) ^ (-(1/2 : ℝ)))⁻¹) *
        d * criticalTailRatio ^ j := by
  let g := J.inverse T.quarticLimit
  let q : ℝ := (2 : ℝ) ^ (-(1/2 : ℝ))
  have hq : 0 < q := by positivity
  have hqr : q ≤ criticalTailRatio := by
    unfold q criticalTailRatio criticalHistoryExponent
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hq1 := hqr.trans_lt criticalTailRatio_lt_one
  have hqpow (j : ℕ) : q ^ j = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  obtain ⟨hg, hlimit⟩ := J.inverse_spec _ hsmall
  have hlim : Tendsto (fun j => (packet7C3Quartic T.native g j).re) atTop (𝓝 T.quarticLimit) := by
    have h := J.quartic_forward g hg
    change J.forward g = T.quarticLimit at hlimit
    rw [hlimit] at h
    have hre := (Complex.continuous_re.tendsto (T.quarticLimit : ℂ)).comp h
    rw [Complex.ofReal_re] at hre
    exact hre
  have hInc' (j : ℕ) : ‖(packet7C3Quartic T.native g (j+1)).re -
      (packet7C3Quartic T.native g j).re‖ ≤ B * |g| * q ^ j := by
    rw [← Complex.sub_re, Real.norm_eq_abs, hqpow]
    exact (Complex.abs_re_le_norm _).trans (by
      simpa only [packet7C3ComplexQuartic_real] using hInc j)
  intro R g' j
  change |T.history.lambda j - (packet7C3Quartic T.native (if |g| < ρ then g else 0) j).re| ≤ _
  rw [ite_eq_left hg]
  have href := matchedReferenceHistoryTail_of_incrementBound _ _ hlim hq.le hq1 hInc' j
  have hBG : 0 ≤ B * (G * d) := mul_nonneg hB ((abs_nonneg _).trans hG)
  calc
    _ ≤ |T.history.lambda j - T.quarticLimit| +
        |T.quarticLimit - (packet7C3Quartic T.native g j).re| := abs_sub_le _ _ _
    _ ≤ X * d * criticalTailRatio ^ j +
        (B * (G * d) * criticalTailRatio ^ j) * (1 - q)⁻¹ := by
      apply add_le_add
      · exact hPhys j
      · rw [← Real.norm_eq_abs]
        refine href.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sub_nonneg.mpr hq1.le)))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hB)
          (pow_nonneg hq.le _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hqr _) hBG)
    _ = _ := by ring

/-- Close scalar feedback after weighting the forcing at the history rate. -/
private theorem packet8ScalarHistory_le_of_weighted_forcing
    (u : ℕ → ℝ) {a q A E : ℝ} (ha : 0 ≤ a) (haq : a < q)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hsmall : E * (1 - a / q)⁻¹ ≤ q / 2)
    (hzero : u 0 ≤ 2 * A / q)
    (hstep : ∀ j, u (j + 1) ≤ A * q ^ j + E *
      ∑ k ∈ Finset.range (j + 1), a ^ (j - k) * u k) :
    ∀ j, u j ≤ (2 * A / q) * q ^ j := by
  have hq := ha.trans_lt haq
  have hM : 0 ≤ 2 * A / q := by positivity
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa only [pow_zero, mul_one] using hzero
    | succ j =>
      have hconv : (∑ k ∈ Finset.range (j + 1), a ^ (j - k) * u k) ≤
          (2 * A / q) * ((1 - a / q)⁻¹ * q ^ j) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le ha hq haq j) hM)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk =>
          (mul_le_mul_of_nonneg_left (ih k (Finset.mem_range.mp hk))
            (pow_nonneg ha _)).trans_eq (by ring)
      calc
        _ ≤ A * q ^ j + E * ((2 * A / q) * ((1 - a / q)⁻¹ * q ^ j)) :=
          (hstep j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hconv hE))
        _ = A * q ^ j + (E * (1 - a / q)⁻¹) * ((2 * A / q) * q ^ j) := by ring
        _ ≤ A * q ^ j + (q / 2) * ((2 * A / q) * q ^ j) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall
            (mul_nonneg hM (pow_nonneg hq.le _)))
        _ = (2 * A / q) * q ^ (j + 1) := by
          rw [pow_succ]
          field_simp [hq.ne']
          ring

/-- Compare the actual native scalar to the physical causal scalar by
summing the quartic marks and absorbing the scalar feedback. The restart
forcing concerns the native scalar against its own prescribed prefix. -/
theorem packet8C3ScalarHistory_le_of_restartForcing
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) (g : ℝ)
    {d L A K E a : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (ha : 0 ≤ a) (haq : a < criticalTailRatio)
    (hsmall : E * (1 - a / criticalTailRatio)⁻¹ ≤ criticalTailRatio / 2)
    (hQuartic : ∀ j, ‖(l j : ℂ) - packet7C3ComplexQuartic D j g‖ ≤ L * d * criticalTailRatio ^ j)
    (hzero : ‖nativeStepRatio D g 0‖ ≤ A * d)
    (hRestart : ∀ j, ‖nativeStepRatio D g (j + 1) - criticalComplexPrefixScalar D j
      (fun k => packet7C3ComplexQuartic D k.val g, fun k => nativeStepRatio D g k.val)‖ ≤ A * d * a ^ j)
    (hVariation : ∀ j,
      let u := criticalComplexScalarHistory D (fun k => (l k : ℂ))
      let v := nativeStepRatio D g
      ‖criticalComplexPrefixScalar D j (fun k => (l k : ℂ), fun k => u k.val) -
        criticalComplexPrefixScalar D j
          (fun k => packet7C3ComplexQuartic D k.val g, fun k => v k.val)‖ ≤
        K * (∑ k ∈ Finset.range (j + 1), a ^ (j - k) * ‖(l k : ℂ) -
          packet7C3ComplexQuartic D k g‖) +
        E * (∑ k ∈ Finset.range (j + 1), a ^ (j - k) * ‖u k - v k‖)) :
    ∀ j, ‖criticalComplexScalarHistory D (fun k => (l k : ℂ)) (j + 1) -
      nativeStepRatio D g (j + 1)‖ ≤
      2 * (A + K * L * (1 - a / criticalTailRatio)⁻¹) * d * criticalTailRatio ^ j := by
  let q := criticalTailRatio
  let u := criticalComplexScalarHistory D (fun k => (l k : ℂ))
  let v := nativeStepRatio D g
  let M := (1 - a / q)⁻¹
  let H := (A + K * L * M) * d
  have hq : 0 < q := criticalTailRatio_pos
  have hM : 0 ≤ M := inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hq).mpr haq).le)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hAH : A * d ≤ H := by dsimp only [H]; nlinarith [mul_nonneg (mul_nonneg hK hL) (mul_nonneg hM hd)]
  have h0 : ‖u 0 - v 0‖ ≤ 2 * H / q := by
    have hu : u 0 = 0 := by simp only [u, criticalComplexScalarHistory]
    rw [hu, zero_sub, norm_neg]
    refine hzero.trans (hAH.trans ((le_div_iff₀ hq).mpr ?_))
    nlinarith [mul_nonneg hH (sub_nonneg.mpr criticalTailRatio_lt_one.le)]
  have hstep (j : ℕ) : ‖u (j + 1) - v (j + 1)‖ ≤ H * q ^ j +
      E * ∑ k ∈ Finset.range (j + 1), a ^ (j - k) * ‖u k - v k‖ := by
    let S := criticalComplexPrefixScalar D j
      (fun k => packet7C3ComplexQuartic D k.val g, fun k => v k.val)
    have hconv : (∑ k ∈ Finset.range (j + 1), a ^ (j - k) * ‖(l k : ℂ) -
        packet7C3ComplexQuartic D k g‖) ≤ (L * d) * (M * q ^ j) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (criticalBeta_memory_sum_le ha hq haq j) (mul_nonneg hL hd))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ =>
        (mul_le_mul_of_nonneg_left (hQuartic k) (pow_nonneg ha _)).trans_eq (by ring)
    calc
      _ ≤ ‖u (j + 1) - S‖ + ‖v (j + 1) - S‖ := by
        rw [norm_sub_rev (v (j + 1)) S]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (K * ((L * d) * (M * q ^ j)) +
          E * ∑ k ∈ Finset.range (j + 1), a ^ (j - k) * ‖u k - v k‖) + A * d * q ^ j := by
        apply add_le_add
        · rw [show u (j + 1) = criticalComplexPrefixScalar D j
              (fun k => (l k : ℂ), fun k => u k.val) from
              criticalComplexScalarHistory_succ_eq_prefix D _ j]
          exact (hVariation j).trans (add_le_add (mul_le_mul_of_nonneg_left hconv hK) le_rfl)
        · exact (hRestart j).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ha haq.le _) (mul_nonneg hA hd))
      _ = _ := by dsimp only [H]; ring
  intro j
  have h := packet8ScalarHistory_le_of_weighted_forcing (fun k => ‖u k - v k‖)
    (q := q) ha haq hH hE hsmall h0 hstep (j + 1)
  calc
    _ ≤ (2 * H / q) * q ^ (j + 1) := h
    _ = 2 * H * q ^ j := by
      rw [pow_succ, mul_left_comm (2 * H / q), div_mul_cancel₀ _ hq.ne', mul_comm]
    _ = _ := by dsimp only [H]; ring

/-- Assemble the two estimates on the same stopped run and matched
C.3 coupling. The family bounds supply one constant before temperature. -/
theorem packet8C3OrdinaryHistoryMarkOn_of_quartic_and_scalarBounds
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {B Z : ℝ} (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (hBounds : Packet8AtomicEventuallyOn P fun {β x y _hb hx} A J =>
      let T := A.trajectory
      let R := packet7C3ReferenceDensityHistory T.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
      let g := R.coupling T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      0 ≤ d ∧ |T.quarticLimit| < (packet8_stoppedReference_of_packet5On P).σ ∧
      ∀ j : ℕ, |T.history.lambda j - R.quartic g j| ≤ B * d * criticalTailRatio ^ j ∧
        ‖criticalComplexScalarHistory T.native (fun k => (T.history.lambda k : ℂ)) (j + 1) -
          nativeStepRatio T.native g (j + 1)‖ ≤ Z * d * criticalTailRatio ^ j) :
    Packet8C3OrdinaryHistoryMarkOn P := by
  refine ⟨1 + B + Z, by linarith, ?_⟩
  filter_upwards [hBounds] with β₀ hAt
  intro hbase β hβ hb x y hx
  obtain ⟨hd, hsmall, hDepth⟩ := hAt hbase β hβ hb x y hx
  intro T R g j
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  have hg : |g| < (packet8_stoppedReference_of_packet5On P).ρ := (J.inverse_spec _ hsmall).1
  obtain ⟨_, _, hMatched⟩ :=
    (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx).matched.member.ratios
  have hRatio := (hMatched (j + 1)).1
  change criticalComplexScalarHistory T.native (fun k => (T.history.lambda k : ℂ)) (j + 1) =
    (T.normalization.z (j + 1) : ℂ) at hRatio
  obtain ⟨hq, hz⟩ := hDepth j
  rw [hRatio] at hz
  rw [packet7C3ReferenceDensityHistory_field_succ_div_sub_one T.native J.inverse
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos hg (J.field_real g hg)]
  have hzReal : |T.normalization.z (j + 1) - (nativeStepRatio T.native g (j + 1)).re| ≤
      Z * P.nativeScale β ⟨(x, y), hx⟩ * criticalTailRatio ^ j := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans hz
  have hpow : criticalTailRatio ^ j = (2 : ℝ) ^ (-(j : ℝ) / 8) := by
    rw [criticalTailRatio_pow_eq]
    congr 1
    unfold criticalHistoryExponent
    ring
  rw [← hpow]
  exact (add_le_add hq hzReal).trans (by
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd)
      (pow_nonneg criticalTailRatio_pos.le _))

/-- The neutral ordinary C.3 prefix supplies the scalar endpoint defect
uniformly on the same selected member as the half-rate quartic increments. -/
theorem packet8C3NativeScalarForcing_of_quarticIncrementRate
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      Packet7R0QuarticIncrementRate D →
      ∃ r F : ℝ, 0 < r ∧ 0 < F ∧ ∀ i (g : ℂ), ‖g‖ < r →
        (∀ j, ‖nativeStepRatio (D i) g j‖ ≤ F * ‖g‖) ∧
        ∀ j, ‖nativeStepRatio (D i) g (j+1) - criticalComplexPrefixScalar (D i) j
          (fun k => packet7C3ComplexQuartic (D i) k.val g, fun k => nativeStepRatio (D i) g k.val)‖ ≤
            F * ‖g‖ * decay (3/4)^j := by
  obtain ⟨Sc, hSc, hCore⟩ := selectedNativeAllDepthComparison_of_neutralSeed support hsupport
  obtain ⟨Se, hSe, hEndpoint⟩ := selectedPositionTorusRun_scalarEndpoint_le_of_prefixComparison support hsupport
  refine ⟨min Sc Se, lt_min hSc hSe, ?_⟩
  intro W b s P hs D hR0
  obtain ⟨Γe, κe, hΓe, hκe, hEnd⟩ := hEndpoint P (hs.trans (min_le_right ..))
  obtain ⟨Γp, κp, hΓp, hκp, hPlane⟩ := selectedPositionPlaneTracks_mass_le_of_seed_and_guardsThrough P
  let Γ := max Γe Γp
  obtain ⟨r, κ, ρ, hr, hκ, hρ, u, v, _, _, _, _, _, _, _, _, hκcap, hρΓ, hTrim, B, hB, hRun⟩ :=
    hCore P (hs.trans (min_le_left ..)) Γ (min κe κp) (lt_min hκe hκp) hR0
  obtain ⟨rq, hrq, Q, hQ, hQat⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate P hR0
  have hWeight (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hTrimAt (G : ℝ) (hG : G ≤ Γ) :
      ENNReal.ofReal (512 * G / ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrim
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ)
  have hΓpρ : 16 * Real.sqrt Γp ≤ ρ := by
    linarith [hWeight Γp (le_max_right ..), Real.sqrt_nonneg Γp]
  have hTrimP : 512 * Γp / ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 := by
    have h := hTrimAt Γp (le_max_right ..)
    have hpos : 0 ≤ 512 * Γp / ρ^2 * nativePositionPlaneTrimConstant κ :=
      mul_nonneg (by positivity) (nativePositionPlaneTrimConstant_nonneg κ)
    have ht := ENNReal.toReal_mono (by norm_num : (1 / 25 : ℝ≥0∞) ≠ ⊤) h
    rw [ENNReal.toReal_ofReal hpos, ENNReal.toReal_div] at ht
    norm_num at ht
    exact ht.trans (by norm_num)
  obtain ⟨M, rp, hM, hrp, hMass⟩ := hPlane κ hκ (hκcap.trans (min_le_right ..))
    ρ hρ hΓpρ hTrimP Q B hQ hB.le
  obtain ⟨re, E, H, hre, hE, _, hEndpoint⟩ := hEnd κ hκ (hκcap.trans (min_le_left ..))
    ρ (hWeight Γe (le_max_left ..)) (hTrimAt Γe (le_max_left ..)) Q M hQ hM
  obtain ⟨ru, U, hru, hU, hUV⟩ := selectedNativeUV_kinetic_le P
  refine ⟨min r (min rq (min rp (min re ru))), max E (max U H),
    lt_min hr (lt_min hrq (lt_min hrp (lt_min hre hru))), hE.trans_le (le_max_left ..), ?_⟩
  intro i g hg
  have hgr := hg.trans_le (min_le_left ..)
  have hgq := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgp := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hge := hg.trans_le ((min_le_right ..).trans
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hgu := hg.trans_le ((min_le_right ..).trans
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  let g' : Metric.ball (0 : ℂ) r := ⟨g, mem_ball_zero_iff.mpr hgr⟩
  have hguard j := (hRun i g' j).1
  have hquartic j := (hQat i g hgq).2.2 j
  have hSeed := (hRun i g' 0).2.2.2.2
  simp only [pow_zero, inv_one] at hSeed
  have hEndpointAt := hEndpoint i g 1 (v i g') hge hguard hquartic
    (fun j => hMass i g 1 (v i g') j hgp (fun k _ => hguard k) hquartic hSeed)
    (fun j => ⟨fun L => nativePositionTorusTrack nativePositionOrdinaryTrackSeedLabels
      (D i) g 0 (u i g') j L, (hRun i g' j).2.2.1,
        ((hRun i g' j).2.1).mono (fun _ hL k hk => hL k (hk.trans (Nat.lt_succ_self j))),
        (hRun i g' j).2.2.2.1⟩)
  constructor
  · intro j
    cases j with
    | zero =>
      exact (hUV i g hgu).1.trans
        (mul_le_mul_of_nonneg_right ((le_max_left U H).trans (le_max_right ..)) (norm_nonneg _))
    | succ j =>
      exact (hEndpointAt j).2.1.trans
        (mul_le_mul_of_nonneg_right ((le_max_right U H).trans (le_max_right ..)) (norm_nonneg _))
  · intro j
    exact (hEndpointAt j).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
      (pow_nonneg (decay_pos _).le _))

/-- The two marked derivatives control the difference between prescribed
scalar updates for histories in the common polydisc. -/
theorem packet8C3ScalarPrefixVariation_of_marks
    {D : AdaptedInfraredCutoffData} {e R a A E : ℝ}
    (hAnalytic : ∀ j, AnalyticOnNhd ℂ (criticalComplexPrefixScalar D j)
      (Metric.ball 0 (4 * e) ×ˢ Metric.ball 0 R))
    (hQuartic : ∀ j v, v ∈ Metric.ball 0 (4 * e) ×ˢ Metric.ball 0 R → ∀ k : Fin (j + 1),
      ‖fderiv ℂ (criticalComplexPrefixScalar D j) v (Pi.single k 1, 0)‖ ≤
        (A * e) * a ^ (j - k.val))
    (hRatio : ∀ j v, v ∈ Metric.ball 0 (4 * e) ×ˢ Metric.ball 0 R → ∀ k : Fin (j + 1),
      ‖fderiv ℂ (criticalComplexPrefixScalar D j) v (0, Pi.single k 1)‖ ≤
        (E * e ^ 2) * a ^ (j - k.val))
    (j : ℕ) (q q' z z' : Fin (j + 1) → ℂ)
    (hq : q ∈ Metric.ball 0 (4 * e)) (hq' : q' ∈ Metric.ball 0 (4 * e))
    (hz : z ∈ Metric.ball 0 R) (hz' : z' ∈ Metric.ball 0 R) :
    ‖criticalComplexPrefixScalar D j (q, z) - criticalComplexPrefixScalar D j (q', z')‖ ≤
      (A * e) * (∑ k : Fin (j + 1), a ^ (j - k.val) * ‖q k - q' k‖) +
      (E * e ^ 2) * (∑ k : Fin (j + 1), a ^ (j - k.val) * ‖z k - z' k‖) := by
  let S := criticalComplexPrefixScalar D j
  let V := Fin (j + 1) → ℂ
  let flip := ContinuousLinearEquiv.prodComm ℂ V V
  have hQ := GMT17Printed.ratioDifference_le_sum_of_fderiv (S ∘ flip) z q' q hq' hq
    (fun k => (A * e) * a ^ (j - k.val))
    (fun w hw => flip.comp_right_differentiableAt_iff.mpr
      (hAnalytic j (w, z) ⟨hw, hz⟩).differentiableAt)
    (fun w hw k => by
      rw [flip.comp_right_fderiv]
      exact hQuartic j (w, z) ⟨hw, hz⟩ k)
  have hZ := GMT17Printed.ratioDifference_le_sum_of_fderiv S q' z' z hz' hz
    (fun k => (E * e ^ 2) * a ^ (j - k.val))
    (fun w hw => (hAnalytic j (q', w) ⟨hq', hw⟩).differentiableAt)
    (fun w hw k => hRatio j (q', w) ⟨hq', hw⟩ k)
  rw [Finset.mul_sum, Finset.mul_sum]
  simpa only [mul_assoc] using
    (norm_sub_le_norm_sub_add_norm_sub (S (q, z)) (S (q', z)) (S (q', z'))).trans
      (add_le_add hQ hZ)

/-- Select the scalar polydisc and feedback constant before the chart.
Both scalar partial derivatives retain at least the three-quarter decay
used by the native restart forcing. -/
theorem packet8C3SelectedScalarVariation
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e R K E : ℝ, 0 < S ∧ 0 < e ∧ 0 < R ∧ 0 < K ∧ 0 < E ∧
      E * (1 - decay (3/4) / criticalTailRatio)⁻¹ ≤ criticalTailRatio / 2 ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ i, let D := packet7C3SelectedChart P i
        (∀ l : ℕ → ℂ, (∀ k, ‖l k‖ ≤ e) →
          ∀ k, ‖criticalComplexScalarHistory D l k‖ < R) ∧
        ∀ j (q q' z z' : Fin (j + 1) → ℂ),
          ‖q‖ ≤ e → ‖q'‖ ≤ e → ‖z‖ < R → ‖z'‖ < R →
          ‖criticalComplexPrefixScalar D j (q, z) - criticalComplexPrefixScalar D j (q', z')‖ ≤
            K * (∑ k : Fin (j + 1), decay (3/4) ^ (j - k.val) * ‖q k - q' k‖) +
            E * (∑ k : Fin (j + 1), decay (3/4) ^ (j - k.val) * ‖z k - z' k‖) := by
  obtain ⟨S, m, C, hS, hm, hCalc, hShell⟩ :=
    Packet3.physicalPacketFour_referenceShellBounds_before_member support hsupport
  have hR := C.epsilon_pos
  have hRcap : C.ε₀ ≤ 1 / 96 :=
    (@JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C hCalc).trans (by norm_num)
  obtain ⟨r, hr, hAnalytic⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C hCalc hm hR hRcap
  obtain ⟨r₀, _, hr₀, _, hScalar⟩ :=
    coefficientRgReferenceScalarHistory_le_of_shellControl C hCalc hm hR hRcap
  obtain ⟨rQ, A, hrQ, hA, hQ⟩ :=
    coefficientRgPrescribedReferenceQuarticMarks_le_of_shellControl C hCalc hm
  obtain ⟨rZ, B, hrZ, hB, hZ⟩ :=
    coefficientRgPrescribedReferenceRatioMarks_le_of_shellControl C hCalc hm
  let a := decay (3/4)
  have ha : 0 < a := decay_pos _
  have haq : a < criticalTailRatio := by
    unfold a decay criticalTailRatio criticalHistoryExponent
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let M := (1 - a / criticalTailRatio)⁻¹
  have hM : 0 < M := inv_pos.mpr (sub_pos.mpr ((div_lt_one criticalTailRatio_pos).mpr haq))
  let e := min (min (r / 4) r₀) (min (min rQ rZ) (min 1 (criticalTailRatio / (2 * B * M))))
  have he : 0 < e := lt_min (lt_min (by positivity) hr₀)
    (lt_min (lt_min hrQ hrZ) (lt_min one_pos (div_pos criticalTailRatio_pos (by positivity))))
  have he₁ : e ≤ 1 := by dsimp [e]; exact (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hsmall : (B * e^2) * M ≤ criticalTailRatio / 2 := by
    have hs : e ≤ criticalTailRatio / (2 * B * M) := by
      dsimp [e]
      exact (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    have hs' := (le_div_iff₀ (by positivity : 0 < 2 * B * M)).mp hs
    have hsq : e ^ 2 ≤ e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
    nlinarith only [hs', mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hB.le) hM.le]
  refine ⟨S, e, C.ε₀, A * e, B * e^2, hS, he, hR, by positivity, by positivity, hsmall, ?_⟩
  intro W b s P hs i D
  obtain ⟨hlin, hControl⟩ := hShell W s b P hs i.1 i.2
  have hTree (u : ℂ) (hu : ‖u‖ ≤ 1 / 96) (j : ℕ) := (hControl (fun _ => u) j hu).1.2
  have hTree' (u : ℂ) (hu : ‖u‖ ≤ C.ε₀) (j : ℕ) := hTree u (hu.trans hRcap) j
  have he₀ : e ≤ r₀ := (min_le_left ..).trans (min_le_right ..)
  have heQ : e ≤ rQ := (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  have heZ : e ≤ rZ := (min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..))
  have her : e ≤ r / 4 := (min_le_left ..).trans (min_le_left ..)
  have heA : 4 * e ≤ r := by linarith
  refine ⟨fun l hl k => (hScalar D l e he.le he₀ hlin hl hTree' k).2, ?_⟩
  have hDecay : jetFlowDecay ≤ a := by
    unfold jetFlowDecay a decay
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hdec : 0 ≤ jetFlowDecay := by unfold jetFlowDecay; positivity
  intro j q q' z z' hq hq' hz hz'
  have hdom (u : Fin (j+1) → ℂ) (hu : ‖u‖ ≤ e) : u ∈ Metric.ball 0 (4 * e) :=
    mem_ball_zero_iff.mpr (hu.trans_lt (by linarith))
  refine packet8C3ScalarPrefixVariation_of_marks
    (fun j => (hAnalytic D (4 * e) (by positivity) heA hlin hTree' j).1)
    (fun j v hv k => ((hQ D e he heQ hlin hTree j v hv k).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdec hDecay _) (by positivity)))
    (fun j v hv k => ((hZ D e he heZ hlin hTree j v hv k).1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdec hDecay _) (by positivity)))
    j q q' z z' (hdom q hq) (hdom q' hq') (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hz')

/-- The matched flow's weighted critical increments give the physical
quartic tail at its own limiting quartic. -/
theorem packet8C3PhysicalQuarticTail_along_of_uniformFlowBounds
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (S : P188.Selection F W support) {B : ℝ} (hB : 0 < B)
    (hFlow : P188.Along S fun d T =>
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
          T.history = flow.flow.history) :
    P188.Along S fun d T => 0 ≤ d ∧
      ∀ j, |T.history.lambda j - T.quarticLimit| ≤ (criticalFlowHistoryDecayConstant * B) * d * criticalTailRatio ^ j := by
  filter_upwards [hFlow] with β hβ
  intro hStop ξ i sites
  let T := P188.run S β hStop ξ i sites
  obtain ⟨κ, ρ, flow, hBounds, hSize, hHistory⟩ := hβ hStop ξ i sites
  refine ⟨flow.dBeta_pos.le.trans hSize, ?_⟩
  have hInc (k : ℕ) : ‖T.history.lambda (k + 1) - T.history.lambda k‖ ≤
      (B * (coefficientRgMovingScale S.B.val S.q.val β)) * criticalTailRatio ^ k := by
    rw [Real.norm_eq_abs, hHistory]
    have h := hBounds.2.1 k
    have hNonnegative := (norm_nonneg ((flow.flow.history.q k).1)).trans
      (le_max_left _ ‖(flow.flow.history.q k).2‖)
    change 0 ≤ criticalFlowQuadraticCoefficientNorm (flow.flow.history.q k) at hNonnegative
    exact (show |flow.flow.history.lambda (k + 1) - flow.flow.history.lambda k| ≤
      B * flow.dBeta * criticalTailRatio ^ k by
      change criticalFlowQuadraticCoefficientNorm (flow.flow.history.q k) +
        |flow.flow.history.lambda (k + 1) - flow.flow.history.lambda k| +
        |flow.flow.history.lambda k - flow.flow.lambdaLimit| ≤ B * flow.dBeta * criticalTailRatio ^ k at h
      linarith [abs_nonneg (flow.flow.history.lambda k - flow.flow.lambdaLimit)]).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize hB.le)
        (pow_nonneg criticalTailRatio_pos.le _))
  intro j
  have hTail := matchedReferenceHistoryTail_of_incrementBound _ _ T.quarticLimit_tendsto
    criticalTailRatio_pos.le criticalTailRatio_lt_one hInc j
  rw [Real.norm_eq_abs, abs_sub_comm] at hTail
  exact hTail.trans_eq (by unfold criticalFlowHistoryDecayConstant criticalTailRatio; ring)

/-- The input supplies the C.3 reference side on a common scale cap.
The weighted increments are taken from the matched flow on the very
selection used by the stopped trace. -/
theorem packet8C3OrdinaryHistoryMarkOn_of_uniformFlowBounds_and_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {F : Family} {hF : Admissible F}
      (P : Packet10SectorLawStoppedProducerInputsForP8On F hF),
      P.hRun.support.val = support → P.hRun.selection.s.val ≤ S →
      ∀ B : ℝ, 0 < B →
      (P188.Along P.hRun.selection fun d T =>
        ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
          flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta ≤ d ∧
            T.history = flow.flow.history) →
      Packet8C3OrdinaryHistoryMarkOn P := by
  obtain ⟨_, _, SR, hSR, _, hMemberR0⟩ :=
    packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted
  obtain ⟨SN, hSN, hNative⟩ := packet8C3NativeScalarForcing_of_quarticIncrementRate support hsupport
  obtain ⟨SV, e, rZ, K, E, hSV, he, hrZ, hK, hE, hSmall, hVariation⟩ :=
    packet8C3SelectedScalarVariation support hsupport
  refine ⟨min SR (min SN SV), lt_min hSR (lt_min hSN hSV), ?_⟩
  intro F hF P hsupp hs B hB hFlow
  subst support
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let S := P.hRun.selection
  let R := packet8_stoppedReference_of_packet5On P
  let D := packet7C3SelectedChart S.P
  obtain ⟨rR, hrR, hInc, hSelect, _⟩ :=
    hMemberR0 P.weights S.s S.b S.P (hs.trans (min_le_left ..))
  have hInc : ∃ A : ℝ, ∀ i j g, g ∈ ball (0 : ℂ) rR →
      ‖packet7C3ComplexQuartic (D i) (j+1) g - packet7C3ComplexQuartic (D i) j g‖ ≤
        A * ‖g‖ * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    simpa only [D] using hInc
  have hSelect : Packet7C3NativeCouplingSelection D := by
    simpa only [D] using hSelect
  have hRate := packet7R0QuarticIncrementRate_of_ball hrR hInc
  obtain ⟨rI, A, hrI, hA, hInc⟩ := hRate
  have hRate : Packet7R0QuarticIncrementRate D := ⟨rI, A, hrI, hA, hInc⟩
  obtain ⟨rN, Fz, hrN, hFz, hNativeAt⟩ := hNative S.P
    (hs.trans ((min_le_right ..).trans (min_le_left ..))) (by simpa only [D] using hRate)
  obtain ⟨rQ, hrQ, BQ, hBQ, hBQAt⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate S.P hRate
  obtain ⟨rReal, _, _, hrReal, _, _, hRealAt⟩ := hSelect
  obtain ⟨G, σ, hG, hσ, hInv⟩ := packet8_quartic_preimage_le_of_selectedCoupling hSelect
  obtain ⟨βP, hPhysAt⟩ := along_stopped P.hRun
    (packet8C3PhysicalQuarticTail_along_of_uniformFlowBounds S hB hFlow)
  obtain ⟨βL, hLimitAt⟩ := along_stopped P.hRun
    (P188.quarticLimit_along_of_uniformFlowBounds S hB (by norm_num [criticalHistoryExponent]) hFlow)
  let X := criticalFlowHistoryDecayConstant * B
  let Y := 2 * B
  let Z := G * Y
  let L := X + A * Z * (1 - decay (1/2))⁻¹
  let U := 2 * (Fz * Z + K * L * (1 - decay (3/4) / criticalTailRatio)⁻¹)
  have hX : 0 ≤ X := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)) hB.le
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have ha : decay (3/4) < criticalTailRatio := by
    unfold decay criticalTailRatio criticalHistoryExponent
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hL : 0 ≤ L := add_nonneg hX (mul_nonneg (mul_nonneg hA hZ.le)
    (inv_nonneg.mpr (sub_nonneg.mpr (decay_lt_one (by norm_num)).le)))
  have hU : 0 ≤ U := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hFz.le hZ.le)
    (mul_nonneg (mul_nonneg hK.le hL) (inv_nonneg.mpr
      (sub_nonneg.mpr ((div_lt_one criticalTailRatio_pos).mpr ha).le))))
  let r := min rI (min rN (min rQ (min rReal (min (e / (BQ+1)) (rZ / Fz)))))
  have hr : 0 < r := lt_min hrI (lt_min hrN (lt_min hrQ (lt_min hrReal
    (lt_min (div_pos he (by linarith)) (div_pos hrZ hFz)))))
  obtain ⟨B₀, q₀, hq₀, hScale⟩ := P.nativeScale_decay
  have hCold (D ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β : ℝ in atTop, D * coefficientRgMovingScale B₀ q₀ β < ε :=
    (tendsto_order.1 (by simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero B₀ q₀ hq₀).const_mul D)).2 ε hε
  obtain ⟨βc, hColdAt⟩ := eventually_atTop.mp (hScale.and
    ((hCold Y (min σ R.σ) (lt_min hσ R.inverse_radius_pos)).and
      ((hCold Z r hr).and (hCold (X+Y) e he))))
  apply packet8C3OrdinaryHistoryMarkOn_of_quartic_and_scalarBounds P hL hU
  filter_upwards [eventually_ge_atTop (max P.hRun.cutoff (max βP (max βL βc)))]
    with β₀ hCut
  intro hbase β hβ hb x y hx
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx).trajectory
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let d := Q.nativeScale β ⟨(x, y), hx⟩
  let g := J.inverse T.quarticLimit
  have hRunCut : P.hRun.cutoff ≤ β₀ := (le_max_left ..).trans hCut
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hRunCut).trans hβ
  obtain ⟨i, hi⟩ := stopped_native_chart P.hRun β hβRun hb x y hx
  have hChart : T.native = D i := by
    have hSame : T =
        (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q
          P.hRun.cutoff hβRun hb hx).trajectory :=
      (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx).trans
        (packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q P.hRun.cutoff
          hβRun hb hx).symm
    exact (congrArg Packet8NativeTrajectoryAt.native hSame).trans hi
  have hPcut := (le_max_left βP (max βL βc)).trans ((le_max_right _ _).trans hCut)
  have hLcut := (le_max_left βL βc).trans ((le_max_right βP _).trans ((le_max_right _ _).trans hCut))
  have hcCut := (le_max_right βL βc).trans ((le_max_right βP _).trans ((le_max_right _ _).trans hCut))
  obtain ⟨hd, hPhys⟩ := hPhysAt β₀ hPcut β hβ hb x y hx
  have hLimit : |T.quarticLimit| ≤ Y * d := hLimitAt β₀ hLcut β hβ hb x y hx
  obtain ⟨hD, hColdY, hColdZ, hColdX⟩ := hColdAt β (hcCut.trans ((le_max_right ..).trans hβ))
  have hdβ := hD ⟨(x, y), hx⟩
  have hEll := (hLimit.trans (mul_le_mul_of_nonneg_left hdβ hY.le)).trans_lt hColdY
  have hSmallEll := hEll.trans_le (min_le_right _ _)
  obtain ⟨hgρ, hvalue⟩ := J.inverse_spec _ hSmallEll
  have hgBound : |g| ≤ Z * d := by
    have h := hInv i (hEll.trans_le (min_le_left _ _)) hgρ hvalue J.forward_injective
      (fun u hu => by
        change Tendsto (packet7C3Quartic (D i) u) atTop _
        rw [← hChart]
        exact J.quartic_forward u hu)
    exact (h.trans (mul_le_mul_of_nonneg_left hLimit hG.le)).trans_eq (by dsimp only [Z]; ring)
  have hgSmall : |g| < r := (hgBound.trans (mul_le_mul_of_nonneg_left hdβ hZ.le)).trans_lt hColdZ
  have hgR := hgSmall.trans_le (min_le_left ..)
  have hgN := hgSmall.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgQ := hgSmall.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgReal := hgSmall.trans_le ((min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..))))
  have hgr' := hgSmall.trans_le ((min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_right ..))))
  have hgNorm : ‖(g : ℂ)‖ = |g| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hinc (j : ℕ) : ‖packet7C3ComplexQuartic T.native (j+1) g -
      packet7C3ComplexQuartic T.native j g‖ ≤ A * |g| * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    rw [hChart]
    have hpow : (2 : ℝ) ^ (-(j : ℝ) / 2) = decay (1/2) ^ j := by
      rw [decay_pow]
      congr 1
      ring
    rw [hpow, ← hgNorm]
    exact hInc i j g (hgNorm.trans_lt hgR)
  have hQuartic := packet8C3QuarticHistory_le_of_tail_and_incrementRate
    T J R.radius_pos hSmallEll hA hPhys hgBound hinc
  have hReal (j : ℕ) : (packet7C3Quartic T.native g j).im = 0 := by
    rw [hChart]
    obtain ⟨_, _, _, _, _, hReal, _⟩ := hRealAt i
    exact (hReal g hgReal).2.1 j
  have hQ (j : ℕ) : ‖(T.history.lambda j : ℂ) - packet7C3ComplexQuartic T.native j g‖ ≤
      L * d * criticalTailRatio ^ j := by
    rw [packet7C3ComplexQuartic_real, ← Complex.re_add_im (packet7C3Quartic T.native g j),
      hReal j, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    simpa only [L, X, decay, packet7C3ReferenceDensityHistory, ite_eq_left hgρ] using hQuartic j
  have hPsmall (j : ℕ) : ‖(T.history.lambda j : ℂ)‖ ≤ e := by
    have ht := (hPhys j).trans
      (mul_le_of_le_one_right (mul_nonneg hX hd) (pow_le_one₀ criticalTailRatio_pos.le criticalTailRatio_lt_one.le))
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (show |T.history.lambda j| ≤ |T.history.lambda j - T.quarticLimit| + |T.quarticLimit| by
      simpa only [sub_add_cancel] using abs_add_le (T.history.lambda j - T.quarticLimit) T.quarticLimit).trans ?_
    exact ((add_le_add ht hLimit).trans_eq (by ring)).trans
      (((mul_le_mul_of_nonneg_left hdβ (add_nonneg hX hY.le)).trans_lt hColdX).le)
  have hQsmall (j : ℕ) : ‖packet7C3ComplexQuartic T.native j g‖ ≤ e := by
    rw [hChart]
    have hp := ((hBQAt i g (hgNorm.trans_lt hgQ)).2.2 j).trans
      (mul_le_mul_of_nonneg_right (show BQ ≤ BQ + 1 by linarith) (norm_nonneg _))
    have hgE := hgr'.trans_le (min_le_left _ _)
    exact hp.trans (by rw [hgNorm]; nlinarith [(lt_div_iff₀ (by linarith : 0 < BQ+1)).mp hgE])
  have hNativeBounds : (∀ j, ‖nativeStepRatio T.native g j‖ ≤ Fz * |g|) ∧
      ∀ j, ‖nativeStepRatio T.native g (j+1) - criticalComplexPrefixScalar T.native j
        (fun k => packet7C3ComplexQuartic T.native k.val g, fun k => nativeStepRatio T.native g k.val)‖ ≤
          Fz * |g| * decay (3/4)^j := by
    rw [hChart]
    simpa only [hgNorm, D] using hNativeAt i g (hgNorm.trans_lt hgN)
  have hZsmall (j : ℕ) : ‖nativeStepRatio T.native g j‖ < rZ :=
    (hNativeBounds.1 j).trans_lt (by
      have hh := (lt_div_iff₀ hFz).mp (hgr'.trans_le (min_le_right _ _)); linarith)
  obtain ⟨hCausal, hV⟩ := hVariation S.P
    (hs.trans ((min_le_right ..).trans (min_le_right ..))) i
  have hScalar := packet8C3ScalarHistory_le_of_restartForcing T.native T.history.lambda g
    hd hL (mul_nonneg hFz.le hZ.le) hK.le hE.le (decay_pos _).le ha hSmall hQ
    ((hNativeBounds.1 0).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgBound hFz.le))
    (fun j => (hNativeBounds.2 j).trans (by
      rw [mul_assoc Fz Z d]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgBound hFz.le)
        (pow_nonneg (decay_pos _).le _))) (by
      intro j u v
      dsimp only [u, v]
      rw [hChart] at hQsmall hZsmall ⊢
      have h := hV j (fun k => (T.history.lambda k : ℂ))
        (fun k => packet7C3ComplexQuartic (D i) k.val g)
        (fun k => criticalComplexScalarHistory (D i) (fun n => (T.history.lambda n : ℂ)) k.val)
        (fun k => nativeStepRatio (D i) g k.val)
        ((pi_norm_le_iff_of_nonneg he.le).mpr fun k => hPsmall k)
        ((pi_norm_le_iff_of_nonneg he.le).mpr fun k => hQsmall k)
        ((pi_norm_lt_iff hrZ).mpr fun k => hCausal _ hPsmall k)
        ((pi_norm_lt_iff hrZ).mpr fun k => hZsmall k)
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => decay (3/4) ^ (j-k) *
        ‖(T.history.lambda k : ℂ) - packet7C3ComplexQuartic (D i) k g‖),
        ← Fin.sum_univ_eq_sum_range (fun k : ℕ => decay (3/4) ^ (j-k) *
          ‖criticalComplexScalarHistory (D i) (fun n => (T.history.lambda n : ℂ)) k -
            nativeStepRatio (D i) g k‖)]
      exact h)
  exact ⟨hd, hSmallEll, fun j => ⟨by simpa only [L, X, decay] using hQuartic j, hScalar j⟩⟩

end TiltedIsing.Impl.RG.Weak51
