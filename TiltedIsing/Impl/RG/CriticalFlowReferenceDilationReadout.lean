-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceBetaRestart
public import TiltedIsing.Impl.RG.CriticalFlowReferenceDilationPrefix
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic

/-! # Local reference readouts under the dyadic momentum scaling -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped Topology

/-- The half-cutoff scaling on the signed quadratic and quartic symbols
preserves the dimensionless local readout. The quadratic factor at zero
is compensated by the half scale. The same factor along the momentum
line is compensated by the derivative's change of variable. -/
theorem physicalPacketFour_localReadout_halfCutoff_of_symbols
    {p : Fin 2 → ℝ × ℝ} (U U' : JetKernel p) (s : ℝ)
    (hMass : ∀ w, U'.symbol 1 (jetQuadraticLabels w) 0 =
      (1 / 2 : ℂ) * U.symbol 1 (jetQuadraticLabels w) 0)
    (hSlope : ∀ w a, ∀ᶠ t : ℝ in 𝓝 0,
      U'.symbol 1 (jetQuadraticLabels w) (fun _ => ((1 / 2 : ℝ) * t) • jetMomentumBasis a) =
        (1 / 2 : ℝ) • U.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a))
    (hQuartic : U'.symbol 3 id 0 = U.symbol 3 id 0) :
    U'.localReadout (s / 2) = U.localReadout s := by
  unfold JetKernel.localReadout
  congr 1
  · funext w
    rw [hMass w, Complex.ofReal_div]
    push_cast
    rw [div_div_eq_mul_div]
    congr 1
    ring
  · funext w a
    let f (K : JetKernel p) (t : ℝ) :=
      K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)
    have hnear : (fun t => f U' ((1 / 2 : ℝ) * t)) =ᶠ[𝓝 0]
        (fun t => (1 / 2 : ℝ) • f U t) := hSlope w a
    have h := hnear.deriv_eq
    rw [deriv_comp_mul_left, mul_zero, deriv_fun_const_smul_field] at h
    exact (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)

/-- Dyadically scaled symbols have the same dimensionless Taylor readout
on the two charts. The quadratic germ and quartic value are evaluated at
conserved momenta in the common interior. -/
theorem ReferenceDyadicSymbolScalingAt.localReadout
    {D : AdaptedInfraredCutoffData} {j : ℕ}
    {U : JetKernel (criticalHalfCutoff D).shell.p} {U₀ : JetKernel D.shell.p}
    (h : ReferenceDyadicSymbolScalingAt D j U U₀) :
    U.localReadout (infraredScale (criticalHalfCutoff D).shell (j+1)) =
      U₀.localReadout (infraredScale D.shell (j+1)) := by
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hZero : momentumNorm (D.A (0 : ℝ × ℝ)) < 2 * infraredScale D.shell j := by
    rw [map_zero]
    simpa [momentumNorm] using mul_pos two_pos hs
  have hLine (w : Fin 2) (q : ℝ × ℝ) (hq : momentumNorm (D.A q) < 2 * infraredScale D.shell j) :
      U.symbol 1 (jetQuadraticLabels w) (fun _ => (1 / 2 : ℝ) • q) =
        (1 / 2 : ℂ) * U₀.symbol 1 (jetQuadraticLabels w) (fun _ => q) := by
    have hb : ∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) (fun _ => q) i = 0 := by
      have hz : ∑ i, referenceFlavorCharge (jetQuadraticLabels w i) = 0 := by
        fin_cases w <;> decide
      rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hz, zero_add]
      fin_cases w <;> simp [jetQuasiMomentum, Fin.sum_univ_two, jetQuadraticLabels,
        jetLabelSign, jetBlackLabel, jetWhiteLabel]
    simpa only [Function.comp_def, LinearMap.smul_apply, LinearMap.id_apply, Nat.zero_div, pow_zero]
      using h 0 (jetQuadraticLabels w) (fun _ => q) (fun _ => hq) hb
  rw [criticalHalfCutoff_scale, infraredScale_succ]
  apply physicalPacketFour_localReadout_halfCutoff_of_symbols
  · intro w
    have hLeft : (fun _ : Fin 2 => (1 / 2 : ℝ) • (0 : ℝ × ℝ)) = 0 := by
      funext i
      exact smul_zero _
    have hRight : (fun _ : Fin 2 => (0 : ℝ × ℝ)) = 0 := rfl
    have hM := hLine w (0 : ℝ × ℝ) hZero
    rw [hLeft,hRight] at hM
    exact hM
  · intro w a
    have hCont : Continuous (fun t : ℝ => momentumNorm (D.A (t • jetMomentumBasis a))) :=
      (by fun_prop [momentumNorm] : Continuous momentumNorm).comp
        (D.A.continuous.comp (continuous_id.smul continuous_const))
    have hNear : ∀ᶠ t : ℝ in 𝓝 0,
        momentumNorm (D.A (t • jetMomentumBasis a)) < 2 * infraredScale D.shell j :=
      hCont.continuousAt.eventually_lt continuousAt_const (by simpa only [zero_smul] using hZero)
    filter_upwards [hNear] with t ht
    rw [← smul_smul, Complex.real_smul,
      show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl]
    exact hLine w (t • jetMomentumBasis a) ht
  · have hz : ∑ i, referenceFlavorCharge (id (α := Fin 4) i) = 0 := by decide
    have hMom : ∑ i, infraredPhysicalMomenta D.shell.p id (0 : Fin 4 → ℝ × ℝ) i = 0 := by
      rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hz, zero_add]
      simp [jetQuasiMomentum]
    have hq := h 2 id 0 (fun _ => hZero) hMom
    have hMap : ((1 / 2 : ℝ) • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) ∘
        (0 : Fin 4 → ℝ × ℝ) = 0 := funext fun _ => map_zero _
    change U.symbol 3 id (((1 / 2 : ℝ) • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) ∘
      (0 : Fin 4 → ℝ × ℝ)) = ((2 : ℂ) ^ (1 : ℕ) / 2) * U₀.symbol 3 id 0 at hq
    rw [hMap] at hq
    norm_num at hq
    exact hq

/-- Equality of the unrescaled local readouts on a single prescribed ratio
prefix gives same-depth equality of the causal normalized beta at the two
cutoffs. Every half-cutoff ratio is recomputed by its scalar equation. -/
theorem physicalPacketFour_referencePrefixBeta_halfCutoff_of_prescribedReadouts
    (D : AdaptedInfraredCutoffData) (J : ℕ) (q : Fin (J + 1) → ℂ) :
    let Dh := criticalHalfCutoff D
    let l := criticalExtendComplexPrefix q
    let z := criticalComplexScalarHistory D l
    (∀ j ≤ J,
      (criticalComplexCanonicalUnrescaled Dh (criticalComplexPureHistory l)
        (JetKernel.zero Dh.shell.p) z true j).localReadout (infraredScale Dh.shell (j + 1)) =
      (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
        (JetKernel.zero D.shell.p) z true j).localReadout (infraredScale D.shell (j + 1))) →
    coefficientRgComplexReferencePrefixBeta Dh J q =
      coefficientRgComplexReferencePrefixBeta D J q := by
  intro Dh l z h
  let zh := criticalComplexScalarHistory Dh l
  have hRaw (j : ℕ) (hj : j ≤ J) :
      criticalComplexPrescribedScalar Dh l z j = criticalComplexPrescribedScalar D l z j ∧
      criticalComplexPrescribedQuartic Dh l z j = criticalComplexPrescribedQuartic D l z j := by
    constructor
    · unfold criticalComplexPrescribedScalar
      dsimp only
      rw [sourceRGAction_localPart_mk, sourceRGAction_localPart_mk, h j hj]
      rfl
    · unfold criticalComplexPrescribedQuartic
      dsimp only
      rw [sourceRGAction_localPart_mk, sourceRGAction_localPart_mk, h j hj]
  have hCausal (j : ℕ) (hj : j ≤ J + 1) : zh j = z j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp only [zh,z,criticalComplexScalarHistory]
      | succ n =>
        have hn : n ≤ J := Nat.le_of_succ_le_succ hj
        have hP := criticalComplexCanonicalUnrescaled_congr_prefix Dh
          (criticalComplexPureHistory l) (JetKernel.zero Dh.shell.p) (z := zh) (z' := z) true n
          (fun k hk => ih k (Nat.lt_succ_of_le hk) ((hk.trans hn).trans (Nat.le_succ _)))
        change criticalComplexScalarHistory Dh l (n + 1) =
          criticalComplexScalarHistory D l (n + 1)
        rw [criticalComplexScalarHistory_eq_prescribedScalar, criticalComplexScalarHistory_eq_prescribedScalar]
        change criticalComplexPrescribedScalar Dh l zh n = criticalComplexPrescribedScalar D l z n
        unfold criticalComplexPrescribedScalar
        rw [hP]
        exact (hRaw n hn).1
  have hP := criticalComplexCanonicalUnrescaled_congr_prefix Dh
    (criticalComplexPureHistory l) (JetKernel.zero Dh.shell.p) (z := zh) (z' := z) true J
    (fun k hk => hCausal k (hk.trans (Nat.le_succ _)))
  unfold coefficientRgComplexReferencePrefixBeta
  change criticalComplexPrescribedReferenceBeta Dh l zh J = criticalComplexPrescribedReferenceBeta D l z J
  unfold criticalComplexPrescribedReferenceBeta
  rw [← criticalComplexScalarHistory_eq_prescribedScalar, ← criticalComplexScalarHistory_eq_prescribedScalar]
  change criticalComplexPrescribedQuartic Dh l zh J / (1 + zh (J+1))^2 - l J =
    criticalComplexPrescribedQuartic D l z J / (1 + z (J+1))^2 - l J
  rw [hCausal (J+1) le_rfl]
  have hL : criticalComplexPrescribedQuartic Dh l zh J = criticalComplexPrescribedQuartic Dh l z J := by
    unfold criticalComplexPrescribedQuartic
    rw [hP]
  rw [hL, (hRaw J le_rfl).2]

private theorem referenceShellBounds_halfCutoff
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {κ c₁ cΓ : ℝ}
    (h : SourceRGShellBounds D (j+1) κ c₁ cΓ
      (criticalComplexShells D (fun _ => z j) true (j+1))) :
    SourceRGShellBounds (criticalHalfCutoff D) j κ c₁ cΓ
      (criticalComplexShells (criticalHalfCutoff D) z true j) := by
  have hm : criticalComplexShells (criticalHalfCutoff D) z true j =
      criticalComplexShells D (fun _ => z j) true (j+1) := by
    funext w q
    rw [criticalComplexShells_reference_eq]
    have hr := physicalPacketFour_referenceMultiplier_rebase D (fun _ => z j) j w q
    rw [criticalComplexShells_reference_eq] at hr
    exact hr
  rw [hm]
  obtain ⟨⟨hSupport,hTree⟩,hSmooth⟩ := h
  refine ⟨⟨?_,?_⟩,hSmooth⟩
  · intro w
    have hAnnulus : adaptedInfraredMomentumAnnulus (criticalHalfCutoff D) j =
        adaptedInfraredMomentumAnnulus D (j+1) := by
      unfold adaptedInfraredMomentumAnnulus
      rw [criticalHalfCutoff_scale]
      rfl
    rw [hAnnulus]
    exact hSupport w
  · rw [criticalHalfCutoff_scale]
    exact hTree

/-- The actual causal reference readouts at the full and half cutoffs
agree at equal depth. The scale and quartic ceilings are uniform over
the supplied native charts. -/
theorem physicalPacketFour_referencePrefixBeta_sameDepth_on_member
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (J : ℕ) (q : Fin (J+1) → ℂ), ‖q‖ ≤ r →
            coefficientRgComplexReferencePrefixBeta (criticalHalfCutoff D) J q =
              coefficientRgComplexReferencePrefixBeta D J q := by
  obtain ⟨S,m,C,hS,hm,hC,hMember⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨r₀,hr₀,hScaling⟩ :=
    physicalPacketFour_referenceUnrescaled_dyadic_of_shellBounds C.κ_pos C.c₁_pos C.cΓ_pos
  obtain ⟨r₁,_,hr₁,_,hScalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl
    C hC hm (by norm_num : (0 : ℝ) < 1/96) le_rfl
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨S,r,hS,hr,?_⟩
  intro W s b P hs i y D J q hq
  obtain ⟨hLinear,hShell⟩ := hMember W s b P hs i y
  let l := criticalExtendComplexPrefix q
  have hl (k : ℕ) : ‖l k‖ ≤ r := by
    by_cases hk : k < J+1
    · simpa only [l,criticalExtendComplexPrefix,dite_eq_left hk] using
        (norm_le_pi_norm q ⟨k,hk⟩).trans hq
    · simp only [l,criticalExtendComplexPrefix,dite_eq_right hk,norm_zero,hr.le]
  let z := criticalComplexScalarHistory D l
  have hz (k : ℕ) : ‖z k‖ ≤ 1/96 :=
    (hScalar D l r hr.le (min_le_right _ _) hLinear hl
      (fun u hu k => (hShell (fun _ => u) k hu).1.2) k).2.le
  apply physicalPacketFour_referencePrefixBeta_halfCutoff_of_prescribedReadouts
  intro j hj
  exact (hScaling D l z j r hr.le (min_le_left _ _) (fun k _ => hl k) (fun k _ => hz k)
    (fun k _ => referenceShellBounds_halfCutoff D z k (hShell (fun _ => z k) (k+1) (hz k)))
    (fun k _ => hShell z k (hz k))).localReadout

/-- The signed upper-shell comparison gives the dyadic increment rate
once the two cutoffs' same-depth readouts have been identified. -/
theorem physicalPacketFour_referenceBeta_dyadicShift_of_sameDepth
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (t : ℂ), ‖t‖ ≤ e₀ →
          (∀ j, coefficientRgComplexReferencePrefixBeta (criticalHalfCutoff D) j (fun _ => t) =
            coefficientRgComplexReferencePrefixBeta D j (fun _ => t)) →
          ∀ j,
            ‖coefficientRgComplexReferencePrefixBeta D (j+1) (fun _ => t) -
              coefficientRgComplexReferencePrefixBeta D j (fun _ => t)‖ ≤
              C * ‖t‖ ^ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  obtain ⟨S,e₀,C,hS,he₀,hC,hComparison⟩ :=
    physicalPacketFour_referenceBeta_halfCutoffError_on_member support hsupport
  refine ⟨S,e₀,C,hS,he₀,hC,?_⟩
  intro W s b P hs i y D t ht hEq j
  have h := hComparison W s b P hs i y t ht j
  change ‖coefficientRgComplexReferencePrefixBeta D (j+1) (fun _ => t) -
    coefficientRgComplexReferencePrefixBeta (criticalHalfCutoff D) j (fun _ => t)‖ ≤ _ at h
  rw [hEq j] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (sq_nonneg _)))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold memory
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast [Nat.sub_zero]
  linarith [Nat.cast_nonneg (α := ℝ) j]

end TiltedIsing.Impl.RG.Packet3
