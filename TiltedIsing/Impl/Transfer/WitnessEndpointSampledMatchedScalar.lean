-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledScalarIteration
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledInitialRows
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Scalar shells on the matched prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge
open scoped Classical FirstSourceGaussianBanach InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledWitness_scalarReserve
    (Z : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (C₀ : JetFlowConstants)
    (hbudget : ∀ j, ‖(Z (j + 1) : ℂ) / (Z j : ℂ) - 1‖ ≤ C₀.ε₀) (j : ℕ) :
    ‖(Real.sqrt (Z j / Z (j + 1)) : ℂ) / (Real.sqrt 2 : ℝ)‖ +
      Real.sqrt C₀.cΓ / C₀.ρ ≤ 3 / 4 := by
  let r := Z (j + 1) / Z j
  have h0 : 0 < Z j := hZ j
  have h1 : 0 < Z (j + 1) := hZ (j + 1)
  have hr : 0 < r := div_pos h1 h0
  have hε : C₀.ε₀ ≤ 1 / 96 := C₀.epsilon_le.trans (min_le_left _ _)
  have hsmall := hbudget j
  change ‖(Z (j + 1) : ℂ) / (Z j : ℂ) - 1‖ ≤ C₀.ε₀ at hsmall
  rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hsmall
  change |r - 1| ≤ C₀.ε₀ at hsmall
  have hr' : (95 / 96 : ℝ) ≤ r := by linarith [(abs_le.mp hsmall).1]
  have hrecip : Z j / Z (j + 1) = r⁻¹ := by
    dsimp [r]
    rw [inv_div]
  have ha : ‖(Real.sqrt (Z j / Z (j + 1)) : ℂ) / (Real.sqrt 2 : ℝ)‖ ≤ 18 / 25 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [div_pow, Real.sq_sqrt (div_nonneg h0.le h1.le),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hrecip]
    have hv := (inv_le_inv₀ hr (by norm_num : (0 : ℝ) < 95 / 96)).mpr hr'
    linarith
  linarith [C₀.gram_reserve]

set_option backward.isDefEq.respectTransparency false in
/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the sampled member's exact shifted
shells and field normalization, the finite scalar-shell operator has
rate `2^(-3j/4)`. The inputs specify the retained chart and initial
anchored site coefficients on this prefix. The bound uses the initial
mass in physical units, with no factor depending on the torus, twist,
anchor or the endpoint's support. -/
theorem witnessEndpoint_sampledScalarDecay_of_supportedShells
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (Zref : ℕ → ℝ) (hZref : ∀ j, 0 < Zref j)
    (hSupport : ∀ j w q, adaptedInfraredCutoff D j q = 0 → g j w q = 0)
    (H cstar : ℝ) (C₀ : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D g
      (fun j => (Zref (j + 1) : ℂ) / (Zref j : ℂ))
      H cstar C₀)
    (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ H)
    (y : Fin 3 → ℂ)
    (J : ℕ) (hstop : cstar ≤ (T.scale : ℝ) * infraredScale D.shell J) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let Zmatched := Zref
    let t (j : ℕ) : ℂ := Real.sqrt (Zmatched j / Zmatched (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    let s₀ := D.shell.dStar.1
    let Λ := C₀.c₁ / C₀.cΓ
    ∀ {n d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d)
    (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (_hY : SpatialKernelColourBalanced out Y) (_hd : n ≤ d)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (u : ℕ → FiniteVolumeJetChart Γ)
    (a c q : ℝ),
    2 * κ * Real.sqrt s₀ ≤ a → 2 * (ρ * Real.sqrt s₀) ≤ c →
    singleInsertionNorm out a c x Y ≤ q →
    (∀ j < J, Λ * ‖u j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, WitnessGridChartBalanced (u j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let Q₀ := ExteriorAlgebra.map (lastModeSpatialGridMap y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) out grid p) Y
    let anchor := -torusFirstStepModeQuotientEquiv T x.1
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    ∀ correction : ℕ → Algebra d,
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
    let X j := Z j * IsNilpotent.exp (correction j)
    let U j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (u j)
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let v (x : JetLeg × Q[Γ]) := if decide (x.1.1.val % 2 = 0) then blackVector (idx x) else whiteVector (idx x)
    let node (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((word i).map (fun x => ExteriorAlgebra.ι ℂ (F (v x)))).prod
    let W j (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let mass j (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) := ∑ i, W j i * ‖m i‖
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (X j))) →
    (∀ j < J, ∃ μ : ℂ, μ ≠ 0 ∧ E j (X j) = μ • NormedSpace.exp (E j (U j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
      (t j • finiteVolumeActiveModeProjection (active (j + 1))) (E j (U j)) r‖)) →
    let inc j :=
      let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
      grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift (X j)) (R j))
    (∀ j ≤ J, ∃ m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ,
      (∀ i, m i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
      E j (∑ i, m i • node i) = E j (R j) ∧ mass j m ≤ (q / s₀ ^ 2) * (7 / 3 : ℝ) ^ j) ∧
    (∀ j < J, ‖inc j‖ ≤ 2 * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) ∧
    ‖grassmannScalarPart d
      (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀ J)‖ ≤
      (29 / 5) * q := by
  intro Γ p Zmatched t κ ρ s₀ Λ n d b grid site Z₀ cut out Y hY hd
    x u a c q ha hc hQ hsmall hu s θ Q₀ anchor τ momentum active C E f correction
    R Z X U word idx F v node W mass hunit hchart hlog inc
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  let cGram := C₀.cΓ
  have hactive (j : ℕ) (_ : j < J) : active (j + 1) ⊆ active j :=
    coefficientRgRetainedCutoffModes_succ_subset D j momentum
  have hsupport (j : ℕ) (_ : j < J) (i : Fin d) (hi : i ∉ active j) :
      g j (grid i).1 (momentum i) = 0 := by
    have hz : adaptedInfraredCutoff D j (momentum i) = 0 := by
      by_contra hn
      apply hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩
    exact hSupport j (grid i).1 (momentum i) hz
  let P j := finiteVolumeJetBBFUnitPairing Γ τ (g j) (s j) (cGram * s j)
  let E₀ := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ))
  have hpair : ∀ j, ∃ (A B : JetLeg × Q[Γ] → E₀), j < J →
      (∀ l m, P j l m = ⟪A l, B m⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1) := by
    intro j
    by_cases hj : j < J
    · obtain ⟨_, _, _, _, A, B, hA⟩ := hbudget.2.2 T hT θ hθ J hstop j hj.le
      exact ⟨A, B, fun _ => hA⟩
    · exact ⟨0, 0, fun h => (hj h).elim⟩
  choose A B hab using hpair
  have hρ : 0 < ρ := zero_lt_one.trans_le C₀.rho_ge_one
  have hgram : Real.sqrt cGram / ρ ≤ 1 / 16 := by
    change Real.sqrt C₀.cΓ / C₀.ρ ≤ _
    linarith [C₀.gram_reserve]
  have hs₀ : 0 < s₀ := D.shell.dStar.property
  have hc₀ : 0 ≤ c := (by positivity : 0 ≤ 2 * (ρ * Real.sqrt s₀)).trans hc
  have hscalar : ‖(monomialBasis n).coord ∅ Y‖ ≤ q := by
    exact (le_add_of_nonneg_right (Finset.sum_nonneg
      (fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hc₀ _))
        (Real.exp_pos _).le))).trans hQ
  have hq : 0 ≤ q := (norm_nonneg _).trans hscalar
  let m₀ : FiniteVolumeBBFSiteWordIndex Γ d → ℂ := witnessEndpointSampledInitialRows y cut out Y
  have hcolour i (hi : m₀ i ≠ 0) :=
    (witnessEndpoint_sampledInitialRows_support y cut out Y hY i hi).1
  have hconstant : grassmannScalarPart d Q₀ = (monomialBasis n).coord ∅ Y := by
    dsimp only [Q₀]
    rw [grassmannScalarPart_exteriorMap]
    rfl
  have hread : E 0 (∑ i, m₀ i • node i) = E 0 (R 0) := by
    let field (w : JetLeg × Q[Γ]) := ExteriorAlgebra.ι ℂ
      (finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) w.1.1 w.1.2 w.2)
    have hfield (w : JetLeg × Q[Γ]) : ExteriorAlgebra.ι ℂ (F (v w)) = field w := by
      simpa only [F, v, idx, field, decide_eq_true_eq] using congrArg (ExteriorAlgebra.ι ℂ)
        (finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site w)
    have hr := witnessEndpoint_sampledInitialRows_readout y cut out grid p Y hY hd
    change (∑ i, m₀ i • ((word i).map field).prod) = Q₀ - (monomialBasis n).coord ∅ Y • 1 at hr
    have hcoord : (monomialBasis d).coord ∅ Q₀ = (monomialBasis n).coord ∅ Y := by
      simpa only [grassmannScalarPart] using hconstant
    apply congrArg (E 0)
    simpa only [node, hfield, R, witnessEndpointScalarFreeHistory, hcoord] using hr
  have hmass : mass 0 m₀ ≤ q / s₀ ^ 2 := by
    let r := x.1.out
    have hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1 := Quotient.out_eq _
    have hanchor : ((-torusFirstStepModeCoordinates r : HexCoord) : Q[Γ]) = anchor := by
      rw [QuotientAddGroup.mk_neg, ← torusFirstStepModeQuotientEquiv_mk T r, hr]
    have hm := witnessEndpoint_sampledInitialRows_mass_le y cut out grid p Y hY x r hr
      (fun i => (out i).1.out) (fun i => Quotient.out_eq (out i).1)
      a c κ ρ s₀ (half_pos C₀.κ_pos).le hρ.le hs₀ ha hc
    dsimp only at hm
    rw [hanchor] at hm
    have hstart : s 0 = s₀ := by simp [s, s₀, infraredScale]
    calc
      mass 0 m₀ ≤ (s₀ ^ 2)⁻¹ * singleInsertionNorm out a c x Y := by
        simpa only [mass, W, hstart] using hm
      _ ≤ q / s₀ ^ 2 := by rw [div_eq_mul_inv, mul_comm q]; gcongr
  have hcomm (j : ℕ) (hj : j < J) : Commute (E j (U j)) (E j (R j)) := by
    have hs : 0 < s j := div_pos hs₀ (by positivity)
    have hU : GrassmannEven (U j) := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ
      (s j) hρ hs (u j) (hu j hj)).1
    exact (hU.commute (R j)).map (E j)
  have hq' : 0 ≤ q / s₀ ^ 2 := div_nonneg hq (sq_nonneg _)
  have h := witnessEndpoint_sampledScalarDecay_of_activePrefix Γ p θ hθ g grid site active
    t correction Z₀ Q₀ u J κ ρ s₀ cGram Λ (q / s₀ ^ 2) (half_pos C₀.κ_pos).le hρ
    hs₀ C₀.cΓ_pos (div_nonneg C₀.c₁_pos.le C₀.cΓ_pos.le) hq' hgram anchor
    (fun j _ => sampledWitness_scalarReserve Zmatched hZref C₀
      (fun k => (hbudget.2.1 k).1) j)
    hsmall hu A B hactive hsupport hcomm hunit hchart hlog
    (fun j hj => by
      obtain ⟨_, _, _, hline, _⟩ := hbudget.2.2 T hT θ hθ J hstop j hj.le
      exact hline)
    (fun j hj => (hab j hj).1) (fun j hj => (hab j hj).2.1) (fun j hj => (hab j hj).2.2)
    m₀ hcolour hread hmass
  have hcancel : s₀ ^ 2 * (q / s₀ ^ 2) = q := by
    field_simp [hs₀.ne']
  refine ⟨h.1, fun j hj => ?_, ?_⟩
  · simpa only [inc, X, R, Z, C, f, finiteVolumeBBFGridCovariance,
      mul_assoc (2 : ℝ) (s₀ ^ 2) (q / s₀ ^ 2), hcancel] using h.2.1 j hj
  · have hstop' : ‖grassmannScalarPart d
        (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀ J) -
        grassmannScalarPart d Q₀‖ ≤ (24 / 5) * q := by
      simpa only [C, f, finiteVolumeBBFGridCovariance,
        mul_assoc (24 / 5 : ℝ), hcancel] using h.2.2
    let z := grassmannScalarPart d
      (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀ J)
    let z₀ := grassmannScalarPart d Q₀
    have hz₀ : ‖z₀‖ ≤ q := by simpa only [z₀, hconstant] using hscalar
    change ‖z‖ ≤ _
    calc
      ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ (24 / 5) * q + q := add_le_add hstop' hz₀
      _ = (29 / 5) * q := by ring

set_option backward.isDefEq.respectTransparency false in
/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the sampled member's exact shifted
shells and field normalization, the finite scalar-shell operator has
rate `2^(-3j/4)`. The inputs specify the retained chart and initial
anchored site coefficients on this prefix. The bound uses the initial
mass in physical units, with no factor depending on the torus, twist,
anchor or the endpoint's support. -/
theorem witnessEndpoint_sampledMatchedScalarDecay_of_activePrefix
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀) (hO : O.FlowIsCausal)
    (H cstar : ℝ) (C₀ : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun j => (O.referenceNormalization (j + 1) : ℂ) / (O.referenceNormalization j : ℂ))
      H cstar C₀)
    (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ H)
    (y : Fin 3 → ℂ)
    (J : ℕ) (hstop : cstar ≤ (T.scale : ℝ) * infraredScale D.shell J) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := D.shell.p
    let Zmatched := O.referenceNormalization
    let g := O.normalizedShells
    let t (j : ℕ) : ℂ := Real.sqrt (Zmatched j / Zmatched (j + 1))
    let κ := C₀.κ / 2
    let ρ := C₀.ρ
    let s₀ := D.shell.dStar.1
    let Λ := C₀.c₁ / C₀.cΓ
    ∀ {n d b : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin b ≃ FiniteVolumeBBFGridLeg Γ)
    (Z₀ : Algebra d)
    (cut : TorusFirstStepCutoff) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y) (hd : n ≤ d)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (u : ℕ → FiniteVolumeJetChart Γ)
    (a c q : ℝ),
    2 * κ * Real.sqrt s₀ ≤ a → 2 * (ρ * Real.sqrt s₀) ≤ c →
    singleInsertionNorm out a c x Y ≤ q →
    (∀ j < J, Λ * ‖u j‖ / 2 ≤ 1 / 32) →
    (∀ j < J, WitnessGridChartBalanced (u j)) →
    let s := infraredScale D.shell
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let Q₀ := ExteriorAlgebra.map (lastModeSpatialGridMap y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) out grid p) Y
    let anchor := -torusFirstStepModeQuotientEquiv T x.1
    let τ := finiteVolumeBBFFlavorTwist p θ
    let momentum (i : Fin d) := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active (j : ℕ) := coefficientRgRetainedCutoffModes D j momentum
    let C k := finiteVolumeBBFGridCovariance Γ τ grid (g k)
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j •
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    let hphase (a : Fin 4) (γ : Γ) : ‖phase a γ‖ = 1 := by
      have h (w : Fin 2) (x : ℤ × ℤ) : ‖τ w x‖ = 1 := by
        change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
        rw [norm_mul, show ‖θ x‖ = 1 by simp [θ, torusFirstStepOrientationCharacter_norm], mul_one]
        exact Complex.norm_exp_I_mul_ofReal _
      dsimp only [phase, finiteVolumeBBFGridRowPhase]
      split_ifs <;> simp [h]
    let correction j :=
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
        ((O.gridCorrection j).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
          (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ (s j)
          (half_pos C₀.κ_pos).le (zero_lt_one.trans_le C₀.rho_ge_one)
          (div_pos D.shell.dStar.property (by positivity)) (O.gridCorrection_finiteAt j κ ρ))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f correction Z₀
    let X j := Z j * IsNilpotent.exp (correction j)
    let U j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (u j)
    let word := finiteVolumeBBFSiteWord (Γ := Γ) (d := d)
    let idx (l : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ l)
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (site i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (site i) (grid l))
    let v (x : JetLeg × Q[Γ]) := if decide (x.1.1.val % 2 = 0) then blackVector (idx x) else whiteVector (idx x)
    let node (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      ((word i).map (fun x => ExteriorAlgebra.ι ℂ (F (v x)))).prod
    let W j (i : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ (s j) anchor
        (i.1.val + 2) (finiteVolumeBBFSiteWordCoordinates Γ i.1 i.2)
    let mass j (m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) := ∑ i, W j i * ‖m i‖
    (∀ j < J, IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (X j))) →
    (∀ j < J, ∃ μ : ℂ, μ ≠ 0 ∧ E j (X j) = μ • NormedSpace.exp (E j (U j))) →
    (∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridLogCoefficient (C j)
      (t j • finiteVolumeActiveModeProjection (active (j + 1))) (E j (U j)) r‖)) →
    let inc j :=
      let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
      grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift (X j)) (R j))
    (∀ j ≤ J, ∃ m : FiniteVolumeBBFSiteWordIndex Γ d → ℂ,
      (∀ i, m i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
      E j (∑ i, m i • node i) = E j (R j) ∧ mass j m ≤ (q / s₀ ^ 2) * (7 / 3 : ℝ) ^ j) ∧
    (∀ j < J, ‖inc j‖ ≤ 2 * q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j)) ∧
    ‖grassmannScalarPart d
      (witnessEndpointShellHistory C (fun _ => LinearMap.id) f correction Z₀ Q₀ J)‖ ≤
      (29 / 5) * q := by
  intro Γ p Zmatched g t κ ρ s₀ Λ n d b grid site Z₀ cut out Y hY hd x u a c q
    ha hc hQ hsmall hu s θ Q₀ anchor τ momentum active C E f phase hphase correction
  exact witnessEndpoint_sampledScalarDecay_of_supportedShells D O.normalizedShells
    O.referenceNormalization O.referenceNormalization_pos
    (fun j w q hq => by
      rw [O.normalizedShells_eq_gridMultiplier_of_causal hO j]
      exact jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero D j _ _ _ _ false _ hq)
    H cstar C₀ hbudget T hT y J hstop grid site Z₀ cut out Y hY hd x u a c q
    ha hc hQ hsmall hu correction

end TiltedIsing.Impl.Transfer
