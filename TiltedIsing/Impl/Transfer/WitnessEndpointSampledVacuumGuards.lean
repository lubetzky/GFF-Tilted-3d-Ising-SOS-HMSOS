-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMatchedScalar
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSharedCorrection
public import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCertifiedCorrection
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import all TiltedIsing.Impl.Transfer.WitnessEndpointMovingTerminalActive
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSignedSeed
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Tactic

/-! # Active normalized shell guards from the sampled vacuum history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem witnessSampledGridLog_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d b : ℕ}
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) (u : FiniteVolumeJetChart Γ)
    (hu : WitnessGridChartBalanced u) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let read s := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let order := finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u
    let log := finiteVolumeBBFGridLogCoefficient C (t • LinearMap.id) (read s u)
    Summable (fun r => ‖order r‖) →
    Summable (fun r => ‖grassmannScalarPart d (log r)‖) →
    Summable (fun r => ‖log r‖) := by
  intro τ C read order log horder hvac
  apply firstSourceExternal_norm_summable_of_coordinates
  intro I
  let α : Fin 4 × AddChar Q[Γ] ℂ → Fin 4 := Prod.fst
  let q (a : Fin 4 × AddChar Q[Γ] ℂ) :=
    finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2)
  let η (a : Fin 4 × AddChar Q[Γ] ℂ) := finiteVolumeBBFGridField Γ grid a.1 a.2
  let w (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
  let probe := finiteVolumeJetChartCoefficientCLM Γ κ ρ (s / 2) p α q η w LinearMap.id I
  let scalar := (monomialBasis d).coord I (1 : Algebra d)
  have hcoord (r : ℕ) : (monomialBasis d).coord I (log r) =
      probe (order r) + grassmannScalarPart d (log r) * scalar := by
    have he := finiteVolumeBBFGridLogCoefficient_eq_chart_add_vacuum Γ p θ hθ g grid site
      κ ρ s cΓ hρ hs hcΓ ζ t ht u ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs u).mp hu) r
    change log r = read (s / 2) (order r) + grassmannScalarPart d (log r) • 1 at he
    conv_lhs => rw [he, map_add, map_smul, smul_eq_mul]
    simp only [probe, finiteVolumeJetChartCoefficientCLM_apply,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
    rfl
  simp_rw [hcoord]
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
  exact (((horder.mul_left ‖probe‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun r => probe.le_opNorm (order r))).add
    (by simpa only [norm_mul] using hvac.mul_right ‖scalar‖))

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The signed vacuum prefix supplies
the active normalized history, its shell units and the ordinary logarithm
on the canonical shells and local jets of the same history. The identity of retained histories
holds on every initial polynomial, including each marked pencil. -/
theorem witnessEndpoint_sampledActiveGuards_of_localJets_and_vacuumPrefix
    (C₀ : JetFlowConstants)
    (D : AdaptedInfraredCutoffData) (Hflow : SourceCriticalHistory)
    (K : ℕ → JetKernel D.shell.p)
    (hfinite : ∀ j, (K j).FiniteAt (C₀.κ / 2) C₀.ρ (infraredScale D.shell j))
    (hzero : K 0 = JetKernel.zero D.shell.p)
    (hsucc :
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
      ∀ j, K (j + 1) = JetKernel.localize D.shell.p (infraredScale D.shell (j + 1))
        ⟨fun _ => 0, fun w i => -(R.z (j + 1) : ℂ) *
          linearDispersion D.shell w (jetMomentumBasis i) / (1 + (R.z (j + 1) : ℂ)), 0⟩)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let Zmatched := R.Z
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, 0 < Zmatched j) →
    let t (j : ℕ) : ℂ := Real.sqrt (Zmatched j / Zmatched (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    ∀ {d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (_site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d) (u A : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ),
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (momentum i))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let ζ j := (Zmatched (j + 1) : ℂ) / (Zmatched j : ℂ)
    GrassmannEven Z₀ →
    (∀ j ≤ J, E j (history Z₀ j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    (∀ j < J, E j (kinetic j) = E j (readChart j (A j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      C₀.cΓ (zero_lt_one.trans_le C₀.rho_ge_one)
      (div_pos D.shell.dStar.property (by positivity)) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    let hρ : 0 < ρ := zero_lt_one.trans_le C₀.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
      simp [θ, torusFirstStepOrientationCharacter_norm]
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    let hphase (a : Fin 4) (γ : Γ) : ‖phase a γ‖ = 1 := by
      have ht (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
        rw [norm_mul, hθ, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      dsimp only [phase, finiteVolumeBBFGridRowPhase]
      split_ifs <;> simp [ht]
    let chart (j : ℕ) := (K j).periodizedChart Γ
      (fun _ a i => phase (a i.succ).1) (fun _ a i γ => hphase (a i.succ).1 γ)
      κ ρ (s j) (half_pos C₀.κ_pos).le hρ (hs j) (hfinite j)
    let correction j := readChart j (chart j)
    let sampled := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f correction
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
    (∀ (S : Algebra d) j, j ≤ J → E j (sampled S j) = E j (history S j)) ∧
    (∀ j ≤ J, GrassmannEven (Z j)) ∧
    (∀ j < J, IsNilpotent (correction j) ∧ GrassmannEven (correction j)) ∧
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j)
      (Z j * IsNilpotent.exp (correction j)))) ∧
    (∀ j < J, ∃ μ : ℂ, μ ≠ 0 ∧ E j (Z j * IsNilpotent.exp (correction j)) =
      μ • NormedSpace.exp (E j (readChart j (u j + A j)))) ∧
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
      (t j • finiteVolumeActiveModeProjection (active (j + 1)))
      (E j (readChart j (u j + A j))) r‖)) := by
  intro Γ p R Zmatched Dh g hZ t κ ρ d b grid site Z₀ u A vacuum hu hA s θ τ momentum active C E f
    kinetic readChart history ζ hZ₀ hprefix hkinRead horder hvac hρ hs hθ phase hphase chart correction sampled Z
  have hcorr (j : ℕ) : E j (correction j) = E j (kinetic j) :=
    witnessEndpoint_sampledCorrection_eq_kinetic_of_localJets D Hflow K Γ θ hθ grid κ ρ
      (half_pos C₀.κ_pos).le hρ hfinite hzero hsucc hphase j
  have hcorrection (j : ℕ) : IsNilpotent (correction j) ∧ GrassmannEven (correction j) := by
    have hbal : WitnessGridChartBalanced (chart j) :=
      witnessGridChart_periodizedChart_balanced (K j) Γ _ _ κ ρ (s j)
        (half_pos C₀.κ_pos).le hρ (hs j) _
    exact (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ (hs j)
      (chart j) hbal).symm
  have hkin (j : ℕ) : IsNilpotent (kinetic j) := by
    cases j with
    | zero => exact ⟨1, pow_one _⟩
    | succ j =>
      exact grassmannEven_zeroScalar_isNilpotent _ (bilinearForm_even _)
        (grassmannScalarPart_bilinearForm_eq_zero _)
  let eigen (j : ℕ) (i : Fin d) := g j (grid i).1 (momentum i)
  have hsupport (j : ℕ) (i : Fin d) (hi : i ∉ active j) : eigen j i = 0 := by
    have hz : adaptedInfraredCutoff D j (momentum i) = 0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩)
    exact witnessSampledCertifiedShells_support D Hflow j (grid i).1 (momentum i) hz
  have hsub (j : ℕ) : active (j + 1) ⊆ active j :=
    coefficientRgRetainedCutoffModes_succ_subset D j momentum
  have hhist (S : Algebra d) (j : ℕ) (hj : j ≤ J) :
      E j (sampled S j) = E j (history S j) :=
    witnessEndpoint_retainedHistory_eq_of_activeCorrections active eigen t correction kinetic J
      (fun k _ => hsub k) (fun k _ => hsupport k) (fun k _ => (hcorrection k).1)
      (fun k _ => hkin k) (fun k _ => hcorr k) S S rfl j hj
  have hUnil (j : ℕ) (hj : j ≤ J) :=
    witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ (hs j) (u j) (hu j hj)
  have hprefix' (j : ℕ) (hj : j ≤ J) :
      E j (sampled Z₀ j) = Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j))) :=
    (hhist Z₀ j hj).trans (hprefix j hj)
  have hscalar (j : ℕ) (hj : j ≤ J) : grassmannScalarPart d
      (IsNilpotent.exp (readChart j (u j))) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (IsNilpotent.exp (readChart j (u j))) = 1
    rw [IsNilpotent.map_exp (hUnil j hj).2,
      isNilpotent_iff_eq_zero.mp ((hUnil j hj).2.map
        (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)), IsNilpotent.exp_zero]
  obtain ⟨hnorm, hunit⟩ :=
    witnessEndpoint_normalizedPrefix_of_vacuumReadout C (fun _ => LinearMap.id) f
      correction Z₀ J (fun j => finiteVolumeActiveModeProjection (active j))
      (fun j => IsNilpotent.exp (readChart j (u j))) vacuum hZ₀
      (fun j _ => hcorrection j) hprefix' hscalar
  have hcorrected (j : ℕ) (hj : j < J) :
      ∃ μ : ℂ, μ ≠ 0 ∧
        E j (Z j * IsNilpotent.exp (correction j)) =
          μ • NormedSpace.exp (E j (readChart j (u j + A j))) := by
    obtain ⟨_, μ, hμ, hZ⟩ := hnorm j hj.le
    have hAnil := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ (s j) hρ
      (hs j) (A j) (hA j hj)).2
    refine ⟨μ, hμ, ?_⟩
    rw [show readChart j (u j + A j) = readChart j (u j) + readChart j (A j) from
      finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s j) _ _]
    exact witnessEndpoint_correctedChart_of_normalizedPrefix
      (finiteVolumeActiveModeProjection (active j)) (Z j) (readChart j (u j))
      (correction j) (readChart j (A j)) μ (hUnil j hj.le).2
      (hcorrection j).1 hAnil (hUnil j hj.le).1 hZ ((hcorr j).trans (hkinRead j hj))
  have ht (j : ℕ) : t j ^ 2 = (ζ j)⁻¹ := by
    change (↑(Real.sqrt (Zmatched j / Zmatched (j + 1))) : ℂ) ^ 2 =
      ((Zmatched (j + 1) : ℂ) / (Zmatched j : ℂ))⁻¹
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg
      (hZ j).le (hZ (j + 1)).le),
      Complex.ofReal_div, inv_div]
  have hlog (j : ℕ) (hj : j < J) :
      Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
        (t j • finiteVolumeActiveModeProjection (active (j + 1)))
        (E j (readChart j (u j + A j))) r‖) :=
    witnessEndpoint_activeGridLog_summable_of_vacuumChart (active j) (active (j + 1))
      (hsub j) (eigen j) (hsupport j) (t j) (readChart j (u j + A j))
      (witnessSampledGridLog_summable Γ p θ hθ (g j) grid site κ ρ (s j) C₀.cΓ hρ
        (hs j) C₀.cΓ_pos (ζ j) (t j) (ht j) (u j + A j) ((hu j hj.le).add (hA j hj))
        (horder j hj) (hvac j hj))
  exact ⟨hhist, fun j hj => (hnorm j hj).1, fun j _ => hcorrection j, hunit, hcorrected, hlog⟩

set_option backward.isDefEq.respectTransparency false in
/-- View the sampled vacuum-prefix guards on an existing matched output. -/
theorem witnessEndpoint_sampledActiveGuards_of_vacuumPrefix
    (C₀ : JetFlowConstants)
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (hO : O.FlowIsCausal) (hV : O.initialInteraction.PhysicalReal)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let Zmatched := O.referenceNormalization
    let g := O.normalizedShells
    let t (j : ℕ) : ℂ := Real.sqrt (Zmatched j / Zmatched (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    ∀ {d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (_site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d) (u A : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ),
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (momentum i))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let ζ j := (Zmatched (j + 1) : ℂ) / (Zmatched j : ℂ)
    GrassmannEven Z₀ →
    (∀ j ≤ J, E j (history Z₀ j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    (∀ j < J, E j (kinetic j) = E j (readChart j (A j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      C₀.cΓ (zero_lt_one.trans_le C₀.rho_ge_one)
      (div_pos D.shell.dStar.property (by positivity)) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    let hρ : 0 < ρ := zero_lt_one.trans_le C₀.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
      simp [θ, torusFirstStepOrientationCharacter_norm]
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    let hphase (a : Fin 4) (γ : Γ) : ‖phase a γ‖ = 1 := by
      have ht (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
        rw [norm_mul, hθ, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      dsimp only [phase, finiteVolumeBBFGridRowPhase]
      split_ifs <;> simp [ht]
    let chart (j : ℕ) := (O.gridCorrection j).periodizedChart Γ
      (fun _ a i => phase (a i.succ).1) (fun _ a i γ => hphase (a i.succ).1 γ)
      κ ρ (s j) (half_pos C₀.κ_pos).le hρ (hs j) (O.gridCorrection_finiteAt j κ ρ)
    let correction j := readChart j (chart j)
    let sampled := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f correction
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
    (∀ (S : Algebra d) j, j ≤ J → E j (sampled S j) = E j (history S j)) ∧
    (∀ j ≤ J, GrassmannEven (Z j)) ∧
    (∀ j < J, IsNilpotent (correction j) ∧ GrassmannEven (correction j)) ∧
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j)
      (Z j * IsNilpotent.exp (correction j)))) ∧
    (∀ j < J, ∃ μ : ℂ, μ ≠ 0 ∧ E j (Z j * IsNilpotent.exp (correction j)) =
      μ • NormedSpace.exp (E j (readChart j (u j + A j)))) ∧
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
      (t j • finiteVolumeActiveModeProjection (active (j + 1)))
      (E j (readChart j (u j + A j))) r‖)) := by
  intro Γ p Zmatched g t κ ρ d b grid site Z₀ u A vacuum hu hA s θ τ momentum active C E f R
    kinetic readChart history ζ hZ₀ hprefix hkinRead horder hvac hρ hs hθ phase hphase chart correction sampled Z
  have hCausal := hO
  obtain ⟨_, _, _, _, _, hH, _, hZref, hg, hPrescribed, _⟩ := hCausal
  rw [← hH] at hZref hg hPrescribed
  change O.referenceNormalization = R.Z at hZref
  have hZ (j : ℕ) : 0 < R.Z j := hZref ▸ O.referenceNormalization_pos j
  have hsucc (j : ℕ) : O.gridCorrection (j + 1) =
      JetKernel.localize D.shell.p (infraredScale D.shell (j + 1))
        ⟨fun _ => 0, fun w i => -(R.z (j + 1) : ℂ) *
          linearDispersion D.shell w (jetMomentumBasis i) / (1 + (R.z (j + 1) : ℂ)), 0⟩ := by
    have he := O.gridCorrection_succ_eq_of_causal_and_real hO hV j
    dsimp only at he
    rw [hPrescribed] at he
    simpa only [criticalOuterHistory, sourceCriticalPrescribedHistory] using he
  have guards := witnessEndpoint_sampledActiveGuards_of_localJets_and_vacuumPrefix C₀ D
    O.flow.history O.gridCorrection (fun j => O.gridCorrection_finiteAt j κ ρ)
    (O.gridCorrection_zero_of_causal hO) hsucc T y J hZ grid site Z₀ u A vacuum hu hA
  rw [← hg, ← hZref] at guards
  exact guards hZ₀ hprefix hkinRead horder hvac

/-- Scalar response for every balanced insertion on the specified corrected
shell series. The signed seed includes its scalar part. -/
@[expose] def WitnessSampledInsertionScalarOnShellPrefix
    (P : JetFlowConstants) (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (Zref : ℕ → ℝ) (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Z₀ : Algebra d) (correction : ℕ → Algebra d) : Prop :=
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let κ := P.κ / 2
    let ρ := P.ρ
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
      (Real.sqrt (Zref j / Zref (j + 1)) : ℂ) • LinearMap.id
    ∀ {n : ℕ} (cut : TorusFirstStepCutoff)
      (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra n)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)),
      SpatialKernelColourBalanced out Y → n ≤ d →
      ∀ a c q : ℝ, 2 * κ * Real.sqrt (s 0) ≤ a → 2 * (ρ * Real.sqrt (s 0)) ≤ c →
      singleInsertionNorm out a c x Y ≤ q →
      let Q := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp
        (lastModeSpatialGridMap y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) out grid p)) Y
      let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f correction Z₀ Q
      let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
      let inc j :=
        let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
        grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift
          (lift (Z j * IsNilpotent.exp (correction j))) (R j))
      (∀ j < J, ‖inc j‖ ≤ 2 * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) ∧
      ‖grassmannScalarPart d
        (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q J)‖ ≤
        (29 / 5) * q

/-- The scalar history of a balanced insertion on the sampled member
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). This includes the scalar
already present in the post-ultraviolet insertion. All scalar increments
use the same corrected unmarked kernel and the same field normalization. -/
@[expose] def WitnessSampledInsertionScalarOnPrefix
    (P : JetFlowConstants) {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Z₀ : Algebra d) : Prop :=
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let κ := P.κ / 2
    let ρ := P.ρ
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let hρ : 0 < ρ := zero_lt_one.trans_le P.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
      simp [θ, torusFirstStepOrientationCharacter_norm]
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    let hphase (a : Fin 4) (γ : Γ) : ‖phase a γ‖ = 1 := by
      have ht (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
        rw [norm_mul, hθ, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      dsimp only [phase, finiteVolumeBBFGridRowPhase]
      split_ifs <;> simp [ht]
    let chart (j : ℕ) := (O.gridCorrection j).periodizedChart Γ
      (fun _ a i => phase (a i.succ).1) (fun _ a i γ => hphase (a i.succ).1 γ)
      κ ρ (s j) (half_pos P.κ_pos).le hρ (hs j) (O.gridCorrection_finiteAt j κ ρ)
    let correction j := readChart j (chart j)
    WitnessSampledInsertionScalarOnShellPrefix P D O.normalizedShells O.referenceNormalization
      T y J grid Z₀ correction

set_option backward.isDefEq.respectTransparency false in
/-- Statement, the proof of Lemma 5.47 [`lem:one-insertion-rg`].
On the same sampled vacuum prefix and signed initial polynomial, the
scalar shells of every balanced insertion are bounded by 2*q*2^(-3j/4)
and the accumulated scalar is at most (29/5)*q. The bounds hold
for every twist, anchor and support. The unit conditions in the
normalized finite Grassmann history follow from the vacuum readout. -/
theorem witnessEndpoint_sampledScalar_of_vacuumPrefix
    (P : JetFlowConstants) (H lo : ℝ)
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (hO : O.FlowIsCausal) (hV : O.initialInteraction.PhysicalReal)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H lo P)
    (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ H)
    (y : Fin 3 → ℂ) (J : ℕ) (hstop : lo ≤ (T.scale : ℝ) * infraredScale D.shell J) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let Zmatched := O.referenceNormalization
    let g := O.normalizedShells
    let t (j : ℕ) : ℂ := Real.sqrt (Zmatched j / Zmatched (j + 1))
    let κ := P.κ / 2
    let ρ := P.ρ
    ∀ {d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (_site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d) (u A : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ),
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (momentum i))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let ζ j := (Zmatched (j + 1) : ℂ) / (Zmatched j : ℂ)
    (∀ j < J, (P.c₁ / P.cΓ) * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    GrassmannEven Z₀ →
    (∀ j ≤ J, E j (history Z₀ j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    (∀ j < J, E j (kinetic j) = E j (readChart j (A j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      P.cΓ (zero_lt_one.trans_le P.rho_ge_one)
      (div_pos D.shell.dStar.property (by positivity)) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    WitnessSampledInsertionScalarOnPrefix P O T y J grid Z₀ := by
  intro Γ p Zmatched g t κ ρ d b grid site Z₀ u A vacuum hu hA s θ τ momentum active C E f R
    kinetic readChart history ζ hsmall hZ₀ hprefix hkinRead horder hvac
  obtain ⟨_, _, _, hunit, hcorrected, hlog⟩ :=
    witnessEndpoint_sampledActiveGuards_of_vacuumPrefix P O hO hV T y J grid site Z₀ u A vacuum
      hu hA hZ₀ hprefix hkinRead horder hvac
  unfold WitnessSampledInsertionScalarOnPrefix WitnessSampledInsertionScalarOnShellPrefix
  dsimp only
  intro n cut out Y x hY hd a c q ha hc hq
  let flip (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      QuotientHexVertex (rgPeriodLattice T.basis) := (-v.1, !v.2)
  obtain ⟨Y', hY', hnorm, hseed⟩ :=
    witnessEndpoint_sampledSignedSeed_norm_eq y cut out grid p x Y hY a c
  have hnorm' : singleInsertionNorm (flip ∘ out) a c (flip x) Y' ≤ q := hnorm.le.trans hq
  have hbalanced : ∀ j < J, WitnessGridChartBalanced (u j + A j) :=
    fun j hj => (hu j hj.le).add (hA j hj)
  have ha' : 2 * κ * Real.sqrt D.shell.dStar.val ≤ a := by
    simpa only [infraredScale, Nat.cast_zero, pow_zero, div_one] using ha
  have hc' : 2 * (ρ * Real.sqrt D.shell.dStar.val) ≤ c := by
    simpa only [infraredScale, Nat.cast_zero, pow_zero, div_one] using hc
  have h := witnessEndpoint_sampledMatchedScalarDecay_of_activePrefix O hO H lo P hbudget
    T hT y J hstop grid site Z₀ cut (flip ∘ out) Y' hY' hd (flip x) (fun j => u j + A j)
    a c q ha' hc' hnorm' hsmall hbalanced hunit hcorrected hlog
  dsimp only at h
  rw [← hseed] at h
  exact h.2

/-- The signed scalar-shell estimate with the finite correction determined
by the certified sampled history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] def WitnessSampledInsertionScalarOnCertifiedPrefix
    (P : JetFlowConstants) (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (Hflow : SourceCriticalHistory)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (J : ℕ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Z₀ : Algebra d) : Prop :=
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let κ := P.κ / 2
    let ρ := P.ρ
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let hphase : ∀ (a : Fin 4) (γ : Γ), ‖finiteVolumeBBFGridRowPhase Γ τ a γ‖ = 1 := by
      have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
        simp [θ, torusFirstStepOrientationCharacter_norm]
      have ht (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
        rw [norm_mul, hθ, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      intro a γ
      unfold finiteVolumeBBFGridRowPhase
      split_ifs <;> simp [ht]
    let correction (j : ℕ) := readChart j
      ((witnessSampledCertifiedGridCorrection D V Hflow j).periodizedChart Γ
        (fun _ a i => finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1)
        (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j)
        (half_pos P.κ_pos).le (zero_lt_one.trans_le P.rho_ge_one)
        (div_pos D.shell.dStar.property (by positivity))
        (witnessSampledCertifiedGridCorrection_finiteAt D V Hflow j κ ρ))
    WitnessSampledInsertionScalarOnShellPrefix P D g R.Z T y J grid Z₀ correction

set_option backward.isDefEq.respectTransparency false in
/-- The scalar-shell and accumulated scalar estimates of an arbitrary
insertion on the certified corrected prefix (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledScalar_of_certifiedVacuumPrefix
    (P : JetFlowConstants) (H lo : ℝ)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (Hflow : SourceCriticalHistory) (MP : CoefficientRgMatchedFlowParameters) (β : ℝ)
    (hHistory : LastModeSampledTunedHistoryAt D V Hflow MP β) (hV : V.PhysicalReal)
    (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ H)
    (y : Fin 3 → ℂ) (J : ℕ) (hstop : lo ≤ (T.scale : ℝ) * infraredScale D.shell J) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, 0 < R.Z j) →
    LastModeSampledF54ShellBudget D g (fun j => 1 + (R.z (j + 1) : ℂ)) H lo P →
    let t (j : ℕ) : ℂ := Real.sqrt (R.Z j / R.Z (j + 1))
    let κ := P.κ / 2
    let ρ := P.ρ
    ∀ {d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d) (u A : ℕ → FiniteVolumeJetChart Γ) (vacuum : ℕ → ℂ),
    (∀ j ≤ J, WitnessGridChartBalanced (u j)) →
    (∀ j < J, WitnessGridChartBalanced (A j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (momentum i))
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let history := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f kinetic
    let ζ j := (R.Z (j + 1) : ℂ) / (R.Z j : ℂ)
    (∀ j < J, (P.c₁ / P.cΓ) * ‖u j + A j‖ / 2 ≤ 1 / 32) →
    GrassmannEven Z₀ →
    (∀ j ≤ J, E j (history Z₀ j) =
      Complex.exp (vacuum j) • E j (IsNilpotent.exp (readChart j (u j)))) →
    (∀ j < J, E j (kinetic j) = E j (readChart j (A j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j)
      P.cΓ (zero_lt_one.trans_le P.rho_ge_one)
      (div_pos D.shell.dStar.property (by positivity)) (ζ j) (u j + A j) r‖)) →
    (∀ j < J, Summable (fun r => ‖grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (f j) (readChart j (u j + A j)) r)‖)) →
    WitnessSampledInsertionScalarOnCertifiedPrefix P D V Hflow T y J grid Z₀ := by
  intro Γ p R Dh g hZ hbudget t κ ρ d b grid site Z₀ u A vacuum hu hA
    s θ τ momentum active C E f kinetic readChart history ζ hsmall hZ₀ hprefix hkinRead horder hvac
  obtain ⟨hzero, hsucc⟩ := witnessSampledCertifiedGridCorrection_eq_of_tunedHistory
    D V Hflow MP β hHistory hV
  obtain ⟨_, _, _, hunit, hcorrected, hlog⟩ :=
    witnessEndpoint_sampledActiveGuards_of_localJets_and_vacuumPrefix P D Hflow
      (witnessSampledCertifiedGridCorrection D V Hflow)
      (fun j => witnessSampledCertifiedGridCorrection_finiteAt D V Hflow j κ ρ)
      hzero hsucc T y J hZ grid site Z₀ u A vacuum hu hA hZ₀ hprefix hkinRead horder hvac
  unfold WitnessSampledInsertionScalarOnCertifiedPrefix WitnessSampledInsertionScalarOnShellPrefix
  dsimp only
  intro n cut out Y x hY hd a c q ha hc hq
  let flip (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      QuotientHexVertex (rgPeriodLattice T.basis) := (-v.1, !v.2)
  obtain ⟨Y', hY', hnorm, hseed⟩ :=
    witnessEndpoint_sampledSignedSeed_norm_eq y cut out grid p x Y hY a c
  have hnorm' : singleInsertionNorm (flip ∘ out) a c (flip x) Y' ≤ q := hnorm.le.trans hq
  have hbalanced : ∀ j < J, WitnessGridChartBalanced (u j + A j) :=
    fun j hj => (hu j hj.le).add (hA j hj)
  have ha' : 2 * κ * Real.sqrt D.shell.dStar.val ≤ a := by
    simpa only [infraredScale, Nat.cast_zero, pow_zero, div_one] using ha
  have hc' : 2 * (ρ * Real.sqrt D.shell.dStar.val) ≤ c := by
    simpa only [infraredScale, Nat.cast_zero, pow_zero, div_one] using hc
  have h := witnessEndpoint_sampledScalarDecay_of_supportedShells D g R.Z hZ
    (witnessSampledCertifiedShells_support D Hflow) H lo P
    (witnessSampledCertifiedZ_ratio D Hflow hZ ▸ hbudget)
    T hT y J hstop grid site Z₀ cut (flip ∘ out) Y' hY' hd (flip x) (fun j => u j + A j)
    a c q ha' hc' hnorm' hsmall hbalanced _ hunit hcorrected hlog
  dsimp only at h
  rw [← hseed] at h
  exact h.2

set_option backward.isDefEq.respectTransparency false in
/-- For the signed shell convention, the alternating correction chart
is balanced and reads to the kinetic counterterm on the active modes
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). This is pointwise in the normalization ratios. -/
theorem witnessEndpoint_sampledAlternatingCorrection_activeReadout
    (P : JetFlowConstants) (D : AdaptedInfraredCutoffData)
    (T : RGTorusShape) (y : Fin 3 → ℂ) {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (z : ℕ → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell
    let κ := P.κ / 2
    let ρ := P.ρ
    let hρ : 0 < ρ := zero_lt_one.trans_le P.rho_ge_one
    let hs j : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1),
    let readChart j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j)
    let momentum i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let E j := ExteriorAlgebra.map
      (finiteVolumeActiveModeProjection (coefficientRgRetainedCutoffModes D j momentum))
    let A : ℕ → FiniteVolumeJetChart Γ
      | 0 => 0
      | j + 1 => witnessGridChartAlternating Γ τ hτ κ ρ (s (j + 1)) hρ (hs (j + 1))
        (lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1)) (z j))
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (momentum i) = 0 then 0
          else -(z j) * linearDispersion D.shell (grid i).1 (momentum i))
    ∀ j, WitnessGridChartBalanced (A j) ∧ E j (kinetic j) = E j (readChart j (A j)) := by
  intro Γ θ τ s κ ρ hρ hs hτ readChart momentum E A kinetic j
  have hθ (l : ℤ × ℤ) : ‖θ l‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  cases j with
  | zero =>
    refine ⟨by simp [A, WitnessGridChartBalanced], ?_⟩
    change E 0 0 = E 0 (readChart 0 0)
    have hzero := finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ grid κ ρ (s 0) 0 0
    rw [zero_add, left_eq_add] at hzero
    exact congrArg (E 0) hzero.symm
  | succ j =>
    let chart := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ (s (j + 1)) (z j)
    obtain ⟨hbal, _, he⟩ :=
      lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ grid κ ρ hρ (j + 1) (z j)
    refine ⟨witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s (j + 1)) hρ
      (hs (j + 1)) chart hbal, ?_⟩
    have he' := witnessGridChartAlternating_polynomial_eq Γ D.shell.p θ hθ grid κ ρ
      (s (j + 1)) hρ (hs (j + 1)) chart
      ((witnessGridChartBalanced_iff_decode Γ κ ρ (s (j + 1)) hρ (hs (j + 1)) chart).mp hbal) hτ
    change E (j + 1) (kinetic (j + 1)) =
      E (j + 1) (readChart (j + 1) (witnessGridChartAlternating Γ τ hτ κ ρ
        (s (j + 1)) hρ (hs (j + 1)) chart))
    rw [show readChart (j + 1) _ = readChart (j + 1) chart from he']
    exact he.symm

end TiltedIsing.Impl.Transfer
