-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCanonicalBounds
public import TiltedIsing.Impl.Reference.QuarticRestartDefect
import all TiltedIsing.Impl.Reference.SelectedCausalQuarticDefect
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.Reference.QuarticEndpointNormalization
import TiltedIsing.Impl.Reference.PositionStepRatioRun
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceReadoutBound
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTerminalMarks
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CriticalFlowReferenceMarksAtRate
import all TiltedIsing.Impl.RG.CriticalFlowReferenceMemory
import all TiltedIsing.Impl.Reference.C3QuarticSelection
import Mathlib.Tactic

/-! # Causal quartic defect on a supplied window calendar -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem selectedPrescribed_calculusBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ (m : ℝ) (C : JetFlowConstants), 0 < m ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ i : W.weights × DressedSourceParameter s.val b,
        let D := packet7C3SelectedChart P i
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
        ∀ (z : ℕ → ℂ) j, ‖z j‖ ≤ 1/96 → Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true j))
          C.κ (infraredScale D.shell j) C.c₁ C.cΓ) := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hShell⟩ := selectedPrescribedPure_shellBounds_of_smallRatio P
  let sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κ₀, hκ₀, hChoose⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C, hCκ, hC₁, hCΓ, hCalc⟩ :=
    hChoose ⟨min κ₀ κ, lt_min hκ₀ hκ⟩ (min_le_left _ _) c₁ cΓ hc₁ hcΓ
  let I : ℝ := 1 + 8 * |support|
  have hI : 0 < I := by dsimp [I]; positivity
  refine ⟨I⁻¹, C, inv_pos.mpr hI, hCalc, ?_⟩
  intro i D
  have hLin : I⁻¹ ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
    let p := jetMomentumBasis 0
    have hp : ‖p‖ = 1 := by simp [p, jetMomentumBasis, Prod.norm_def]
    have h := D.A.symm.toContinuousLinearMap.le_opNorm (D.A p)
    change ‖D.A.symm (D.A p)‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A p‖ at h
    rw [D.A.symm_apply_apply, hp] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hI, mul_comm _ I]
    have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := by
      have hChart := (packet7C3SelectedChart_A_norm_le P i).1
      dsimp only [D, I]
      linarith [le_abs_self support]
    exact h.trans (mul_le_mul hInv (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  refine ⟨hLin, fun z j hz => ?_⟩
  obtain ⟨T⟩ := (hShell i z j hz).1.2
  rw [hC₁, hCΓ]
  exact coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le
    (hCκ.trans_le (min_le_right _ _))

/-- Recomputing the causal ratios on the same quartic prefix preserves a
half-rate quartic defect. The chart budgets hold on the supplied selected
member, and the two supplied histories can be the window entries. -/
theorem selectedPrescribedQuartic_halfRate_of_guardedEndpointForcing
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ e η : ℝ, 0 < e ∧ 0 < η ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (q z : ℕ → ℂ) (g : ℂ) (J : ℕ) (F : ℝ),
        let D := packet7C3SelectedChart P i
        let σ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
        let τ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
        0 ≤ F → (∀ k ≤ J, ‖q k‖ ≤ e) → (∀ k ≤ J, ‖z k‖ ≤ η) →
        ‖z 0‖ ≤ F * ‖g‖ →
        (∀ j ≤ J,
          ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => q k, fun k => z k)‖ ≤
            F * ‖g‖ * σ^j ∧
          ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j
            (fun k => q k, fun k => z k)‖ ≤ F * ‖g‖ * σ^j) →
        ‖(q (J+1) - q J) - coefficientRgComplexReferencePrefixBeta D J (fun k => q k.val)‖ ≤
          (F * (1 + τ/σ)) * ‖g‖ * τ^J := by
  obtain ⟨m, C, hm, hCalc, hShell⟩ := selectedPrescribed_calculusBounds P
  obtain ⟨e, η, he, hη, hDefect⟩ :=
    quartic_halfRate_of_guardedEndpointForcing_of_shellControl C hCalc hm
  refine ⟨e, η, he, hη, ?_⟩
  intro i q z g J F D σ τ
  obtain ⟨hLin, hTree⟩ := hShell i
  exact hDefect D hLin (fun u hu j => hTree (fun _ => u) j hu) q z g J F

/-- The scalar and quartic discrepancies of the undivided shell give the
normalized prescribed beta discrepancy. The raw quartic is in the same
units as the canonical readout, and it is divided by the window divisor
once in each field pair. -/
theorem selectedPrescribedQuartic_defect_le_of_undividedReadout
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (l z : ℕ → ℂ) (j : ℕ)
        (raw : ℂ) (E F : ℝ),
        let D := packet7C3SelectedChart P i
        let q : Fin (j+1) → ℂ := fun k => l k
        let u : Fin (j+1) → ℂ := fun k => z k
        let Q := criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix q)
          (criticalExtendComplexPrefix u) j
        (∀ k ≤ j, ‖l k‖ ≤ r) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
        l (j+1) = raw / (1 + z (j+1))^2 →
        ‖raw - Q‖ ≤ E →
        ‖z (j+1) - criticalComplexPrefixScalar D j (q, u)‖ ≤ F →
        ‖(l (j+1) - l j) - coefficientRgPrescribedReferencePrefixBeta D j (q, u)‖ ≤
          (201/200)^2 * E + 12 * M * F := by
  obtain ⟨m, C, hm, hCalc, hShell⟩ := selectedPrescribed_calculusBounds P
  obtain ⟨r₀, B, hr₀, hB, hTerminal⟩ :=
    coefficientRgPrescribedReferenceBeta_le_of_shellControl C hCalc hm
  obtain ⟨K, hK, hRead⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C hCalc
  let r := min r₀ C.ε₀
  have hr : 0 < r := lt_min hr₀ C.epsilon_pos
  let M := (r + K*r^2)*(201/200)^2
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨r, M, hr, hM, ?_⟩
  intro i l z j raw E F D q u Q hl hz hRaw hE hF
  let qExt := criticalExtendComplexPrefix q
  let uExt := criticalExtendComplexPrefix u
  have hq k (hk : k ≤ j) : ‖qExt k‖ ≤ r := by
    simpa only [qExt, q, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
      using hl k hk
  have hu k (hk : k ≤ j) : ‖uExt k‖ ≤ 1/96 := by
    simpa only [uExt, u, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
      using (hz k (hk.trans (Nat.le_succ _))).trans (by norm_num : (1 : ℝ)/201 ≤ 1/96)
  obtain ⟨hLin, hTree⟩ := hShell i
  have hControl k (hk : k ≤ j) := hTree uExt k (hu k hk)
  have hScalar := (hTerminal D qExt uExt j r hr.le (min_le_left ..) hLin hq hu hControl).1.2
  have hQ := (hRead D qExt uExt j r hr.le (min_le_right ..) hq hu hControl).2
  have hQuartic : ‖Q‖ ≤ r + K*r^2 := by
    calc
      _ = ‖qExt j + (Q - qExt j)‖ := by rw [add_sub_cancel]
      _ ≤ ‖qExt j‖ + ‖Q - qExt j‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hq j le_rfl) hQ
  have hζ := norm_le_of_norm_sub_one_le_smallDisc
    (norm_inv_one_add_sub_one_le_of_small (hz (j+1) le_rfl))
  have hInv : ‖((1 + z (j+1))⁻¹)‖^2 ≤ (201/200 : ℝ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hζ 2
  have hPure : ‖Q / (1 + z (j+1))^2‖ ≤ M := by
    rw [div_eq_mul_inv, norm_mul, ← inv_pow, norm_pow]
    exact mul_le_mul hQuartic hInv (sq_nonneg _) (by positivity)
  have hDiff : ‖l (j+1) - Q / (1 + z (j+1))^2‖ ≤ (201/200)^2 * E := by
    rw [hRaw, ← sub_div, div_eq_mul_inv, norm_mul, ← inv_pow, norm_pow, mul_comm]
    exact mul_le_mul hInv hE (norm_nonneg _) (by positivity)
  exact packet7C3Restart_prescribedDefect_le_of_commonDivisorReadout D l z j
    hM.le ((hz (j+1) le_rfl).trans (by norm_num)) hScalar hF hPure hDiff

/-- The causal defect and the flat-history beta bound give the increment
inequality on the supplied quartic prefix. The memory coefficient is
uniform over charts and over the terminal depth. -/
theorem selectedPrescribedQuartic_prefixIncrement_of_flatBeta_and_halfRateDefect
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (q : ℕ → ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let β := coefficientRgComplexReferencePrefixBeta D j
        let τ := (2 : ℝ) ^ (-(1/2 : ℝ))
        let σ := (2 : ℝ) ^ (-(3/4 : ℝ))
        ∀ {ε C F : ℝ}, 0 < ε → ε ≤ r → 0 ≤ C → 0 ≤ F →
        (∀ k ≤ j, ‖q k‖ ≤ ε) →
        ‖β (fun _ => q j)‖ ≤ C * ‖q j‖^2 * τ^j →
        ‖(q (j+1) - q j) - β (fun k => q k.val)‖ ≤ F * ‖g‖ * τ^j →
        ‖q (j+1) - q j‖ ≤ max (F+C) L * (‖g‖ + ‖q j‖^2) * τ^j +
          max (F+C) L * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ := by
  obtain ⟨m, C, hm, hCalc, hShell⟩ := selectedPrescribed_calculusBounds P
  let σ := (2 : ℝ) ^ (-(3/4 : ℝ))
  have hσ₀ : jetFlowDecay < σ := by
    unfold jetFlowDecay σ
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hσ₁ : σ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨r,A,hr,hA,hMarks⟩ := coefficientRgCausalReference_analytic_mark_atRate_of_shellControl
    C hCalc hm hσ₀
  refine ⟨r, A * (1-σ)⁻¹, hr, by positivity, ?_⟩
  intro i g q j D β τ σ' ε Cflat F hε hεr hFlatNonneg hF hPrefix hFlat hDefect
  let p : Fin (j+1) → ℂ := fun _ => q j
  let v : Fin (j+1) → ℂ := fun k => q k.val
  let B := max (F+Cflat) (A * (1-σ)⁻¹)
  have hV : ‖v‖ ≤ 3*ε := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
    (hPrefix k.val (Nat.le_of_lt_succ k.isLt)).trans (by linarith)
  have hP : ‖p‖ ≤ 3*ε :=
    (pi_norm_const_le (q j)).trans ((hPrefix j le_rfl).trans (by linarith))
  obtain ⟨hLin,hTree⟩ := hShell i
  obtain ⟨hAnalytic,hMark⟩ := hMarks D ε hε hεr hLin (fun u hu k => hTree (fun _ => u) k hu)
  have hMem : ‖β v - β p‖ ≤ (A * (1-σ)⁻¹) * ε *
      ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ := by
    have hMark' x (hx : ‖x‖ ≤ 3*ε) k :
        ‖fderiv ℂ β x (Pi.single k 1)‖ ≤ A * ε * memory (3/4) j k.val := by
      have hEq : memory (3/4) j k.val = σ^(j-k.val) := by
        unfold memory σ
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hEq, mul_right_comm]
      exact hMark j x hx k
    exact (referencePrefix_sub_le_of_marks β hε (hAnalytic j) hMark' p v hP hV).trans
      ((quarticPrefixMemory_le q (A*ε) (by positivity)).trans_eq (by ring))
  have hOne : F * ‖g‖ + Cflat * ‖q j‖^2 ≤ B * (‖g‖ + ‖q j‖^2) := by
    have hF' : F ≤ B := (le_add_of_nonneg_right hFlatNonneg).trans (le_max_left _ _)
    have hC' : Cflat ≤ B := (le_add_of_nonneg_left hF).trans (le_max_left _ _)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hF' (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hC' (sq_nonneg _))
  have hTwo : (A * (1-σ)⁻¹) * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ ≤
      B * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
      (Finset.sum_nonneg fun _ _ => by dsimp [σ]; positivity)
  calc
    ‖q (j+1) - q j‖ ≤ ‖(q (j+1) - q j) - β v‖ + ‖β v - β p‖ + ‖β p‖ := by
      calc
        _ ≤ ‖(q (j+1) - q j) - β v‖ + ‖β v‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith [norm_le_norm_sub_add (β v) (β p)]
    _ ≤ (F * ‖g‖ + Cflat * ‖q j‖^2) * τ^j +
        (A * (1-σ)⁻¹) * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ := by
      rw [add_mul]
      linarith
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hOne (by dsimp [τ]; positivity)) hTwo

end TiltedIsing.Impl.Reference.Packet7R1
