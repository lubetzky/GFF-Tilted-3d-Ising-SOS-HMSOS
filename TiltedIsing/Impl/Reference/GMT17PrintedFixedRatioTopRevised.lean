-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorResizeBudget
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioBudget
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioNative
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingWindow
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import all TiltedIsing.Impl.Reference.GMT17PrintedTaylorRatioFamily
import Mathlib.Tactic

/-! # The fixed-ratio comparison at the top shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- The determinant bounds for canonical and physical activity conversion
are uniform over the native charts and their eligible resizes (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedPhysicalQuartic_detBounds_on_resizes (support : ℝ) (hsupport : 0 < support) :
    ∃ S d M : ℝ, 0 < S ∧ 0 < d ∧ 0 < M ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let E := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val),
            let D := criticalResizeCutoff E cut hcut
            d ≤ |D.A.toLinearEquiv.toLinearMap.det| ∧ |D.A.toLinearEquiv.toLinearMap.det| ≤ M := by
  obtain ⟨I, M, S, _, _, _, _, hI, hM, hS, _, _, _, _, H⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  refine ⟨S, (2 * I ^ 2)⁻¹, 2 * M ^ 2, hS, by positivity, by positivity, ?_⟩
  intro W s b P hs i y E cut hcut D
  have h := H i.val (P.fast i) rfl (P.support_eq i).le hs y (P.O i y) (P.chart i y)
  exact ⟨coefficientRgAdaptedChart_det_lower_of_inverseNorm D hI h.1,
    criticalReference_det_le_of_chartNorm D hM.le h.2.1⟩

/-- The common top-shell scalar and raw quartic estimates with Taylor history
`Δ * u` and the quartic readout divided by `Δ` (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioTop_of_shellControlV2
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ r R A Q : ℝ, 0 < r ∧ 0 < R ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : AdaptedInfraredCutoffData),
        let Δ := |D.A.toLinearEquiv.toLinearMap.det|
        Δ ≤ M →
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing D (fun _ => 0) 0)
          C.κ (infraredScale D.shell 0) C.c₁ C.cΓ) →
        ∀ (a : ℝ), |a| < r → ∀ (u : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ R →
          bareCoordinate a = 4 * u 0 → |u 0| ≤ e →
          ∀ (U : Action 1) (ell z : ℝ),
            Functional.Step a 0 (fun _ => (bareCoordinate a, 0)) U → Jets 1 U ell z →
            ‖criticalComplexPrescribedScalar D (fun k => ((Δ * u k : ℝ) : ℂ)) (fun _ => 0) 0 - (z : ℂ)‖ ≤
              A * e ∧
            ‖canonicalReferenceRawQuartic D (fun k => Δ * u k) (fun _ => 0) 0 / (Δ : ℂ) - (ell : ℂ) / 4‖ ≤ Q * e^2 := by
  obtain ⟨r, A, B, hr, hA, hB, hNative⟩ := printedFixedRatioTop_native
  obtain ⟨K, hK, hTaylor⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C bounds
  refine ⟨r, min (C.ε₀ / M) 1, K / m * M ^ 2 + 4 * A, K * M + 4 * B, hr,
    lt_min (div_pos C.epsilon_pos hM) one_pos, by positivity, by positivity, ?_⟩
  intro D Δ hΔM hlin hShell a ha u e he her uBare hu V ell z hStep hJets
  have hΔ : 0 < Δ := abs_pos.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  let t := fun k => Δ * u k
  have hsmall : Δ * e ≤ C.ε₀ := by
    refine (mul_le_mul_of_nonneg_right hΔM he).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (her.trans (min_le_left _ _))
  have hvc : ‖(t 0 : ℂ)‖ ≤ Δ * e := by
    rw [Complex.norm_real, Real.norm_eq_abs, show t 0 = Δ * u 0 by rfl,
      abs_mul, abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_left hu hΔ.le
  let g := fun _ : ℕ => (0 : ℝ)
  let w := fun k => (t k : ℂ)
  have hShell' (k : ℕ) (hk : k ≤ 0) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (fun _ => 0) true k))
      C.κ (infraredScale D.shell k) C.c₁ C.cΓ) := by
    have hz : g 0 = 0 := rfl
    have hcast : (fun k => (g k : ℂ)) = fun _ => 0 := by simp [g]
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rw [← hcast, ← criticalCanonicalReferencePairing_eq_complex D g hz]
    exact hShell
  obtain ⟨hS, hQ⟩ := hTaylor D w (fun _ => 0) 0 (Δ * e) (mul_nonneg hΔ.le he) hsmall
    (fun k hk => by simpa only [w, Nat.eq_zero_of_le_zero hk] using hvc)
    (fun _ _ => by norm_num) hShell'
  obtain ⟨hZ, hEll⟩ := hNative a ha V ell z hStep hJets
  have hbare : |bareCoordinate a| ≤ 4 * e := by
    rw [uBare, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    gcongr
  have hsz : |z| ≤ 4 * A * e :=
    hZ.trans ((mul_le_mul_of_nonneg_left hbare hA.le).trans_eq (by ring))
  have he1 : e ≤ 1 := her.trans (min_le_right _ _)
  have he2 : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]
  have eU := criticalCanonicalReferenceUnrescaled_eq_complex D t g rfl 0
  have hcast : (fun k => (g k : ℂ)) = fun _ => 0 := by simp [g]
  rw [hcast] at eU
  have hT : ‖criticalComplexPrescribedScalar D w (fun _ => 0) 0‖ ≤ K / m * M ^ 2 * e := by
    refine hS.trans ?_
    calc
      K * (Δ * e)^2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤
          K * (Δ * e)^2 / m := div_le_div_of_nonneg_left (by positivity) hm hlin
      _ = K / m * (Δ ^ 2 * e ^ 2) := by ring
      _ ≤ K / m * (M ^ 2 * e) := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ hΔ.le hΔM 2) he2 (sq_nonneg e) (sq_nonneg M))
        (by positivity)
      _ = _ := by ring
  have hQT : ‖canonicalReferenceRawQuartic D t g 0 / (Δ : ℂ) - (u 0 : ℂ)‖ ≤ K * M * e^2 := by
    have hQ' : ‖canonicalReferenceRawQuartic D t g 0 - (t 0 : ℂ)‖ ≤ K * (Δ * e)^2 := by
      simpa only [canonicalReferenceRawQuartic, eU, criticalComplexPrescribedQuartic,
        sourceRGAction_localPart_mk, w] using hQ
    rw [show (u 0 : ℂ) = (t 0 : ℂ) / (Δ : ℂ) by
      dsimp only [t]
      rw [Complex.ofReal_mul, mul_comm, mul_div_cancel_right₀ _ hΔc],
      ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
    calc
      _ ≤ K * (Δ * e)^2 / Δ := div_le_div_of_nonneg_right hQ' hΔ.le
      _ = K * Δ * e^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔM hK.le) (sq_nonneg _)
  have hQN : ‖(u 0 : ℂ) - (ell : ℂ) / 4‖ ≤ 4 * B * e^2 := by
    have hEq : (u 0 : ℂ) - (ell : ℂ) / 4 =
        -(((ell - bareCoordinate a : ℝ) : ℂ) / 4) := by
      push_cast
      rw [show (bareCoordinate a : ℂ) = 4 * (u 0 : ℂ) from by exact_mod_cast uBare]
      ring
    rw [hEq, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact (div_le_div_of_nonneg_right
      (hEll.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbare 2) hB.le))
      (by norm_num)).trans_eq (by ring)
  have hsz' : ‖(z : ℂ)‖ ≤ 4 * A * e := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsz
  exact ⟨(norm_sub_le _ _).trans ((add_le_add hT hsz').trans_eq (by ring)),
    (norm_sub_le_norm_sub_add_norm_sub _ (u 0 : ℂ) _).trans
      ((add_le_add hQT hQN).trans_eq (by ring))⟩

/-- The comparison on the actual top prefix, on each eligible resize. -/
theorem printedFixedRatioTopPrefixV2_on_resizes (support : ℝ) (hsupport : 0 < support) :
    ∃ S r A Q : ℝ, 0 < S ∧ 0 < r ∧ 0 < A ∧ 0 < Q ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let E := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val) (e : ℝ),
          0 ≤ e → e ≤ r → ∀ (u z : ℕ → ℝ), |u 0| ≤ e → z 0 = 0 →
            let a := plaquetteParameter (4 * u 0)
            let D := criticalResizeCutoff E cut hcut
            let Δ := |D.A.toLinearEquiv.toLinearMap.det|
            let t : ℕ → ℝ := fun k => Δ * u k
            ∀ (V : Action 1) (ell out : ℝ),
              Functional.Step a 0 (fun k => (4 * u k.val, z k.val)) V → Jets 1 V ell out →
              ‖criticalComplexPrefixScalar D 0 ((fun k => (t k.val : ℂ)), (fun k => (z k.val : ℂ))) -
                (out : ℂ)‖ ≤ A * e ∧
              ‖canonicalReferenceRawQuartic D t z 0 / (Δ : ℂ) - (ell : ℂ) / 4‖ ≤ Q * e^2 := by
  obtain ⟨S₁, _, M, hS₁, _, hM, Hdet⟩ := printedPhysicalQuartic_detBounds_on_resizes support hsupport
  obtain ⟨S₂, m, C, hS₂, hm, hC, Hshell⟩ := printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  obtain ⟨Ra, Rq, A, Q, hRa, hRq, hA, hQ, H⟩ := printedFixedRatioTop_of_shellControlV2 C hC hm hM
  refine ⟨min S₁ S₂, min 4 (min Ra Rq), A, Q, lt_min hS₁ hS₂,
    lt_min (by norm_num) (lt_min hRa hRq), hA, hQ, ?_⟩
  intro W s b P hs i y E cut hcut e he her u z hu hz a D Δ t V ell out hStep hJets
  have hΔM := (Hdet W s b P (hs.trans (min_le_left _ _)) i y cut hcut).2
  obtain ⟨hlin, Hsh⟩ := Hshell W s b P (hs.trans (min_le_right _ _)) i y cut hcut
  have hpair := criticalCanonicalReferencePairing_eq_complex D (fun _ => 0) rfl 0
  simp only [Complex.ofReal_zero] at hpair
  have hsh := hpair.symm ▸ Hsh 0 (by norm_num) 0
  have hu4 : |u 0| ≤ 4 := hu.trans (her.trans (min_le_left _ _))
  have ha : |a| < Ra := by
    have h := abs_plaquetteParameter_four_mul_le hu4
    have h₁ : e ≤ Ra := her.trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [a]
    linarith
  have hRq' : e ≤ Rq := her.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha₀ : bareCoordinate a = 4 * u 0 := bareCoordinate_plaquetteParameter (by linarith [le_abs_self (u 0)])
  have hkZero (k : Fin 1) : k.val = 0 := by have := k.isLt; omega
  have hP : (fun k : Fin 1 => (4 * u k.val, z k.val)) = fun _ => (bareCoordinate a, 0) := by
    funext k
    rw [hkZero k, ha₀, hz]
  rw [hP] at hStep
  let q : Fin 1 → ℝ := fun k => t k.val
  let t' := criticalExtendPrefix (j := 0) q
  let u' := criticalExtendPrefix (j := 0) (fun i : Fin 1 => u i.val)
  have ht' : (fun k => Δ * u' k) = t' := by
    funext k
    by_cases hk : k < 1
    · simp only [u', t', criticalExtendPrefix, dite_eq_left hk, q, t]
    · simp only [u', t', criticalExtendPrefix, dite_eq_right hk, mul_zero]
  have hu₀ : u' 0 = u 0 := rfl
  obtain ⟨hR, hL⟩ := H D hΔM hlin hsh a ha u' e he hRq'
    (ha₀.trans (congrArg (4 * ·) hu₀.symm)) (hu₀.symm ▸ hu) V ell out hStep hJets
  change ‖criticalComplexPrescribedScalar D (fun k => ((Δ * u' k : ℝ) : ℂ)) (fun _ => 0) 0 -
      (out : ℂ)‖ ≤ _ at hR
  change ‖canonicalReferenceRawQuartic D (fun k => Δ * u' k) (fun _ => 0) 0 /
      (Δ : ℂ) - (ell : ℂ) / 4‖ ≤ _ at hL
  have htC : (fun k => ((Δ * u' k : ℝ) : ℂ)) = fun k => (t' k : ℂ) :=
    congrArg (fun x : ℕ → ℝ => fun k => (x k : ℂ)) ht'
  rw [htC] at hR
  rw [ht'] at hL
  have hz' : criticalExtendComplexPrefix (fun k : Fin 1 => (z k.val : ℂ)) = fun _ => 0 := by
    funext k
    by_cases hk : k < 1
    · simp only [criticalExtendComplexPrefix, dite_eq_left hk]
      rw [show k = 0 by omega, hz, Complex.ofReal_zero]
    · rw [criticalExtendComplexPrefix, dite_eq_right hk]
  refine ⟨?_, ?_⟩
  · rw [criticalComplexPrefixScalar, hz', ← realPrefix_to_complex q]
    exact hR
  · unfold canonicalReferenceRawQuartic at hL ⊢
    rw [criticalCanonicalReferenceUnrescaled_congr_prefix D 0 (l' := t') (z' := fun _ => 0)
      (fun k hk => Nat.eq_zero_of_le_zero hk ▸ (show t 0 = t' 0 from rfl))
      (fun k hk => Nat.eq_zero_of_le_zero hk ▸ hz)]
    exact hL

end TiltedIsing.Impl.Reference.GMT17Printed
