-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCounterterm
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumHistory
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCertifiedCorrection
public import Mathlib.Analysis.SpecialFunctions.Exponential
import all TiltedIsing.Impl.Transfer.LastModeF54SampledRestart
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
import all TiltedIsing.Impl.Transfer.WitnessEndpointCausalChartUnits
import all TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import all TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! # The same sampled counterterm in the witness and vacuum histories -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- A finite correction with the certified local jets has the same
retained polynomial as the kinetic correction, including shell zero.
The identity holds before the choice of insertion (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledCorrection_eq_kinetic_of_localJets
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (correction : ℕ → JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let s := infraredScale D.shell
    ∀ (hfinite : ∀ j, (correction j).FiniteAt κ ρ (s j)),
    correction 0 = JetKernel.zero D.shell.p →
    (∀ j, correction (j + 1) =
      JetKernel.localize D.shell.p (s (j + 1))
        ⟨fun _ => 0, fun w i => -(R.z (j + 1) : ℂ) *
          linearDispersion D.shell w (jetMomentumBasis i) / (1 + (R.z (j + 1) : ℂ)), 0⟩) →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := coefficientRgRetainedCutoffModes D j q
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ (hphase : ∀ a γ, ‖phase a γ‖ = 1),
    let sampled j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
      ((correction j).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j) hκ hρ
        (div_pos D.shell.dStar.property (by positivity)) (hfinite j))
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (q i))
    ∀ j, ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j)) (sampled j) =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j)) (kinetic j) := by
  intro R s hfinite hzero hsucc τ q active phase hphase sampled kinetic j
  let chart j (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ (s j)) :=
    K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j) hκ hρ
      (div_pos D.shell.dStar.property (by positivity)) hK
  have hchart (j : ℕ) {K L : JetKernel D.shell.p}
      (hK : K.FiniteAt κ ρ (s j)) (hL : L.FiniteAt κ ρ (s j)) (h : K = L) :
      chart j K hK = chart j L hL := by subst L; rfl
  cases j with
  | zero =>
    have hzeroFinite : (JetKernel.zero D.shell.p).FiniteAt κ ρ (s 0) :=
      hzero ▸ hfinite 0
    have heq := hchart 0 (hfinite 0) hzeroFinite
      hzero
    have hchartZero : chart 0 (JetKernel.zero D.shell.p) hzeroFinite = 0 := by
      apply lp.ext
      funext i
      rcases i with ⟨n, a, x⟩
      change (finiteVolumeJetChartWeight Γ κ ρ (s 0) ⟨n, a, x⟩ : ℂ) *
        (JetKernel.zero D.shell.p).periodizedRelativeRow Γ (n + 1) a (fun i => phase (a i.succ).1) x = 0
      simp [JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization, JetKernel.zero]
    have hread := finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s 0) 0 0
    rw [zero_add, left_eq_add] at hread
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active 0))
    change E (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s 0)
      (chart 0 (correction 0) (hfinite 0))) = E 0
    rw [heq, hchartZero, hread]
  | succ j =>
    let z : ℂ := R.z (j + 1)
    let coeff : JetLocalCoefficients := ⟨fun _ => 0,
      fun w a => -z * linearDispersion D.shell w (jetMomentumBasis a) / (1 + z), 0⟩
    let zero : JetLocalCoefficients := ⟨fun _ => 0, fun _ _ => 0, 0⟩
    have hcomp :
        correction (j + 1) = (JetKernel.localize D.shell.p (s (j + 1)) coeff).add
          ((JetKernel.localize D.shell.p (s (j + 1)) zero).smul (-1)) := by
      rw [hsucc j]
      apply JetKernel.ext_value
      funext n a x
      simp [coeff, zero, z, R, s, JetKernel.localize, JetKernel.finSum, JetKernel.add, JetKernel.smul,
        jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
    have hτ (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (D.shell.p w) x * θ x‖ = 1
      rw [norm_mul, hθ, mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    have hs : 0 < s (j + 1) := div_pos D.shell.dStar.property (by positivity)
    obtain ⟨hfin, hcorr⟩ := localizedKineticCorrection_periodized D z coeff zero Γ τ hτ
      κ ρ (s (j + 1)) (s (j + 1)) hκ hρ hs (fun _ => rfl) rfl
      (fun w a => sub_zero (coeff.slope w a))
      (fun _ a i γ => hphase (a i.succ).1 γ)
    rw [show sampled (j + 1) = finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s (j + 1))
        (chart (j + 1) (correction (j + 1)) (hfinite (j + 1))) from rfl,
      hchart (j + 1) (hfinite (j + 1)) hfin hcomp]
    change chart (j + 1) _ hfin = _ at hcorr
    rw [hcorr]
    let K := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1)) (z / (1 + z))
    obtain ⟨hb, _, hp⟩ :=
      lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1) (z / (1 + z))
    have halt := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
      (s (j + 1)) hρ hs K
      ((witnessGridChartBalanced_iff_decode Γ κ ρ (s (j + 1)) hρ hs K).mp hb) hτ
    rw [halt]
    exact hp

/-- The former output-indexed correction reads the same sampled
interaction and history as the certified finite correction. -/
theorem witnessEndpoint_sampledGridCorrection_eq_certified
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal) :
    O.gridCorrection = witnessSampledCertifiedGridCorrection D O.initialInteraction O.flow.history := by
  obtain ⟨_, _, _, _, _, hH, _, _, hG, hA, _⟩ := hO
  funext j
  unfold CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection witnessSampledCertifiedGridCorrection
  rw [hA, hG, hH]

set_option backward.isDefEq.respectTransparency false in
/-- The proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The periodized
counterterm of the sampled matched member has the same retained
polynomial as the kinetic counterterm of the finite vacuum history.
This identifies the corrections shell by shell, including at the
signed ultraviolet seed, for every unit boundary character. -/
theorem witnessEndpoint_sampledCorrection_eq_vacuumCorrection
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (hO : O.FlowIsCausal) (hV : O.initialInteraction.PhysicalReal)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    let s := infraredScale D.shell
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := coefficientRgRetainedCutoffModes D j q
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ (hphase : ∀ a γ, ‖phase a γ‖ = 1),
    let sampled j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
      ((O.gridCorrection j).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
        (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j) hκ hρ
        (div_pos D.shell.dStar.property (by positivity)) (O.gridCorrection_finiteAt j κ ρ))
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (q i))
    O.referenceNormalization = R.Z ∧
    ∀ j, ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j)) (sampled j) =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j)) (kinetic j) := by
  intro R s τ q active phase hphase sampled kinetic
  have hCausal := hO
  obtain ⟨_, _, _, _, _, hH, _, hZ, _, hA, _⟩ := hCausal
  rw [← hH] at hZ hA
  refine ⟨hZ, ?_⟩
  apply witnessEndpoint_sampledCorrection_eq_kinetic_of_localJets D O.flow.history O.gridCorrection
    Γ θ hθ grid κ ρ hκ hρ (fun j => O.gridCorrection_finiteAt j κ ρ)
    (O.gridCorrection_zero_of_causal hO) ?_ hphase
  intro j
  have h := O.gridCorrection_succ_eq_of_causal_and_real hO hV j
  dsimp only at h
  rw [hA] at h
  simpa only [criticalOuterHistory, sourceCriticalPrescribedHistory] using h

/-- The unnormalized finite history descends to the retained fields for
every initial polynomial. In particular the equality of the sampled
and kinetic counterterms applies to the entire marked pencil and to
the unmarked vacuum on the same prefix (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_retainedHistory_eq_of_activeCorrections {d : ℕ}
    (active : ℕ → Finset (Fin d)) (g : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (A B : ℕ → Algebra d) (J : ℕ)
    (hsub : ∀ j < J, active (j + 1) ⊆ active j)
    (hsupp : ∀ j < J, ∀ i, i ∉ active j → g j i = 0)
    (hA : ∀ j < J, IsNilpotent (A j)) (hB : ∀ j < J, IsNilpotent (B j)) :
    let P j := finiteVolumeActiveModeProjection (active j)
    let E j := ExteriorAlgebra.map (P j)
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    (∀ j < J, E j (A j) = E j (B j)) →
    ∀ (X Y : Algebra d), E 0 X = E 0 Y → ∀ j ≤ J,
      E j (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X j) =
      E j (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B Y j) := by
  intro P E C f hcorr X Y hseed j hj
  induction j with
  | zero => exact hseed
  | succ j ih =>
    have hj' := Nat.lt_of_succ_le hj
    let Z := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X j
    let W := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B Y j
    have hproj (F : Algebra d) :
        E (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j) F) =
          finiteVolumeShellMoment (C j) LinearMap.id (t j • P (j + 1)) (E j F) :=
      projectedShellMoment_eq_of_subset _ _ (hsub j hj') _ (hsupp j hj') _ _
    change E (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
        (Z * IsNilpotent.exp (A j))) =
      E (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
        (W * IsNilpotent.exp (B j)))
    rw [hproj, hproj, map_mul, map_mul, IsNilpotent.map_exp (hA j hj'),
      IsNilpotent.map_exp (hB j hj'), hcorr j hj', ih hj'.le]

/-- The nonzero shell vacua supplied by the unnormalized prefix give
units for the normalized marked recursion. The retained chart at a
given shell has the same normalized polynomial up to a nonzero scalar.
The units here are units of the partial slow-field polynomial, whose
scalar is the vacuum, and apply at every twist (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_normalizedPrefix_of_vacuumReadout {d : ℕ}
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (Z₀ : Algebra d) (J : ℕ)
    (P : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (U : ℕ → Algebra d) (vacuum : ℕ → ℂ) (hZ₀ : GrassmannEven Z₀)
    (hA : ∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j)) :
    let E j := ExteriorAlgebra.map (P j)
    let H := witnessUnnormalizedShellHistory C ξ ψ A Z₀
    let Z := finiteVolumeNormalizedPartitionHistory C ξ ψ A Z₀
    let step j := finiteVolumeShellMoment (C j) (ξ j) (ψ j) (Z j * IsNilpotent.exp (A j))
    (∀ j ≤ J, E j (H j) = Complex.exp (vacuum j) • E j (U j)) →
    (∀ j ≤ J, grassmannScalarPart d (U j) = 1) →
    (∀ j ≤ J, GrassmannEven (Z j) ∧
      ∃ z : ℂ, z ≠ 0 ∧ E j (Z j) = z • E j (U j)) ∧
    ∀ j < J, IsUnit (step j) := by
  intro E H Z step hret hU
  have hscalar (j : ℕ) (hj : j ≤ J) : grassmannScalarPart d (H j) = Complex.exp (vacuum j) := by
    have h := congrArg (grassmannScalarPart d) (hret j hj)
    simpa only [E, grassmannScalarPart_exteriorMap, map_smul, smul_eq_mul, hU j hj, mul_one] using h
  have hstep (j : ℕ) (u : ℂ) (h : H j = u • Z j) : H (j + 1) = u • step j := by
    change finiteVolumeShellMoment (C j) (ξ j) (ψ j) (H j * IsNilpotent.exp (A j)) = _
    rw [h, smul_mul_assoc]
    simp only [step, finiteVolumeShellMoment, map_smul]
  have hstepScalar (j : ℕ) (hj : j < J) (u : ℂ) (h : H j = u • Z j) :
      grassmannScalarPart d (step j) ≠ 0 := by
    intro hz
    apply Complex.exp_ne_zero (vacuum (j + 1))
    rw [← hscalar (j + 1) (Nat.succ_le_of_lt hj), hstep j u h, map_smul, hz, smul_zero]
  have hstepEven (j : ℕ) (hj : j < J) (hZ : GrassmannEven (Z j)) : GrassmannEven (step j) := by
    have h := hA j hj
    have he : GrassmannEven (IsNilpotent.exp (A j)) := by
      rw [grassmannEven_iff_parityMap, IsNilpotent.map_exp h.1,
        (grassmannEven_iff_parityMap _).mp h.2]
    exact endpoint_shellParity_fixed _ _ _ _ (hZ.mul he)
  have hprefix (j : ℕ) (hj : j ≤ J) :
      GrassmannEven (Z j) ∧ ∃ u : ℂ, u ≠ 0 ∧ H j = u • Z j := by
    induction j with
    | zero => exact ⟨hZ₀, 1, one_ne_zero, by simp [H, Z, witnessUnnormalizedShellHistory,
        finiteVolumeNormalizedPartitionHistory]⟩
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      obtain ⟨he, u, hu, h⟩ := ih hj'.le
      let v := grassmannScalarPart d (step j)
      have hv : v ≠ 0 := hstepScalar j hj' u h
      change GrassmannEven (v⁻¹ • step j) ∧ ∃ u' : ℂ, u' ≠ 0 ∧ H (j + 1) = u' • (v⁻¹ • step j)
      exact ⟨(hstepEven j hj' he).smul _, u * v, mul_ne_zero hu hv, by
        rw [hstep j u h, smul_smul, mul_assoc, mul_inv_cancel₀ hv, mul_one]⟩
  constructor
  · intro j hj
    obtain ⟨he, u, hu, h⟩ := hprefix j hj
    refine ⟨he, u⁻¹ * Complex.exp (vacuum j), mul_ne_zero (inv_ne_zero hu) (Complex.exp_ne_zero _), ?_⟩
    calc
      _ = u⁻¹ • E j (H j) := by rw [h, map_smul, smul_smul, inv_mul_cancel₀ hu, one_smul]
      _ = _ := by rw [hret j hj, smul_smul]
  · intro j hj
    obtain ⟨he, u, _, h⟩ := hprefix j hj.le
    exact witnessEndpoint_even_isUnit_of_scalar_ne_zero _ (hstepEven j hj he) (hstepScalar j hj u h)

set_option backward.isDefEq.respectTransparency false in
/-- Adding the common correction to the retained unmarked chart gives
the exponential input of the marked shell, with the same vacuum
scalar. This identity is in the active fields (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_correctedChart_of_normalizedPrefix {d : ℕ}
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (Z U A B : Algebra d) (μ : ℂ)
    (hu : IsNilpotent U) (ha : IsNilpotent A) (hb : IsNilpotent B)
    (hU : GrassmannEven U) :
    let E : Algebra d →ₐ[ℂ] Algebra d := ExteriorAlgebra.map P
    E Z = μ • E (IsNilpotent.exp U) → E A = E B →
    E (Z * IsNilpotent.exp A) = μ • NormedSpace.exp (E (U + B)) := by
  intro E hZ hAB
  have hc : Commute U B := hU.commute B
  rw [map_mul, hZ, smul_mul_assoc, IsNilpotent.map_exp ha E, hAB,
    ← IsNilpotent.map_exp hb E, ← map_mul, ← IsNilpotent.exp_add_of_commute hc hu hb,
    IsNilpotent.map_exp (hc.isNilpotent_add hu hb) E,
    endpoint_exp_eq_nilpotent_exp _ ((hc.isNilpotent_add hu hb).map E)]

set_option backward.isDefEq.respectTransparency false in
/-- The vacuum chart's absolutely summable connected orders also supply
the projected ordinary logarithm used by the endpoint BBF derivative.
The projection is an exact restriction of the incoming moments and
the outgoing fields on the same covariance (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_activeGridLog_summable_of_vacuumChart {d : ℕ}
    (S T : Finset (Fin d)) (hTS : T ⊆ S) (g : Fin d → ℂ)
    (hg : ∀ i, i ∉ S → g i = 0) (t : ℂ) (U : Algebra d)
    (hlog : Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (Matrix.diagonal g)
      (t • LinearMap.id) U r‖)) :
    Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (Matrix.diagonal g)
      (t • finiteVolumeActiveModeProjection T)
      (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) U) r‖) := by
  let C := Matrix.diagonal g
  let P : Algebra d →ₐ[ℂ] Algebra d := ExteriorAlgebra.map (finiteVolumeActiveModeProjection S)
  let Q : Algebra d →ₐ[ℂ] Algebra d := ExteriorAlgebra.map (finiteVolumeActiveModeProjection T)
  let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
  let b : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • finiteVolumeActiveModeProjection T
  let moment (M : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :=
    (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod M)).toLinearMap
  have hseries :
      PowerSeries.map Q.toRingHom (firstSourceExternalMomentSeries (moment f) U) =
        firstSourceExternalMomentSeries (moment b) (P U) := by
    ext n
    simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
    apply congrArg (((n.factorial : ℂ)⁻¹) • ·)
    change Q (finiteVolumeShellMoment C LinearMap.id f (U ^ n)) =
      finiteVolumeShellMoment C LinearMap.id b ((P U) ^ n)
    rw [projectedShellMoment_eq_of_subset S T hTS g hg t, map_pow]
  have hcoeff (r : ℕ) : Q (finiteVolumeBBFGridLogCoefficient C f U r) =
      finiteVolumeBBFGridLogCoefficient C b (P U) r := by
    change Q (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (moment f) U) r) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries (moment b) (P U)) r
    rw [firstSourceOrdinaryLogCoefficient_map, hseries]
  change Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient C b (P U) r‖)
  let L : Algebra d →L[ℂ] Algebra d := Q.toLinearMap.toContinuousLinearMap
  have hL (r : ℕ) : ‖finiteVolumeBBFGridLogCoefficient C b (P U) r‖ ≤
      ‖L‖ * ‖finiteVolumeBBFGridLogCoefficient C f U r‖ := by
    rw [← hcoeff]
    exact L.le_opNorm _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hL (hlog.mul_left ‖L‖)

end TiltedIsing.Impl.Transfer
