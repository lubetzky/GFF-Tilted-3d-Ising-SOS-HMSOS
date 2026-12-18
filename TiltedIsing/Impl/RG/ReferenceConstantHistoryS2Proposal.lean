-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
public import TiltedIsing.Impl.RG.CriticalFlowSampledCausalBeta
public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity
public import TiltedIsing.Impl.RG.MovingFirstIntegrationFermiPoints
import TiltedIsing.Impl.RG.CriticalDataMovingNormalization
import TiltedIsing.Impl.RG.CriticalFlowReferenceFirstStepBound
import TiltedIsing.Impl.RG.JetKernelTreeLocalZeroTerms
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-!
# Proposal for reference constant-history cancellation

## Statement for `S2At` and `S2`

The declarations below are the exact proposal.
eq. (5.17) [`eq:reference-constant-history`], GMT17 Prop. 9, (6.76), GMT20 (6.96), and BM05 Thm. 3.1, (3.3).
The papers concern the continuum reference estimate. The proposed inequality is on
the project's integration with zero initial irrelevant term, local quartic
endpoints, linear shells and scalar absorption computed on that same history.
In `S2At`, one pair `ε, C` serves all real `|t| ≤ ε` and all `j`, with exponent `1/2`.
In `S2`, the source identity selects the Kasteleyn family. The six chart equalities
fix its scale, Fermi points, dispersion, linearization, coordinate map and cutoff.
The constants are chosen after the chart.

Its stated risk: it assumes that the sampled, Taylor-subtracted lattice integration has the continuum cancellation after p = Aq (the signed all-order identification `hId` it replaces); constants per chart (moving-family uniformity remains an obligation; putting the constants ahead of the family would be a stronger assumption).
-/

public section

open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Proposed constant-history estimate on a single adapted chart. -/
@[expose] def S2At (D : AdaptedInfraredCutoffData) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε → ∀ j : ℕ,
    |normalizedPureReferenceBeta D (fun _ => t) j| ≤
      C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)

/-- Proposal on physical Kasteleyn charts. -/
@[expose] def S2 : Prop :=
  ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
    F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w →
    ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
      let P := sourceFastSetup F y
      D.shell.dStar = F.s₀ → D.shell.p = movingFirstStepFermiPoints F y →
      (∀ k, D.shell.D k = physicalDressedDispersion P k) →
      (∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus P q) →
      (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
      (∀ q, D.shell.chi q = P.chi q) → S2At D

/-- The six physical chart equalities in the proposal, grouped for use in the helpers. -/
@[expose] def S2PhysicalChart (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData) : Prop :=
  let P := sourceFastSetup F y
  D.shell.dStar = F.s₀ ∧ D.shell.p = movingFirstStepFermiPoints F y ∧
    (∀ k, D.shell.D k = physicalDressedDispersion P k) ∧
    (∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus P q) ∧
    (∀ q, D.A q = physicalDispersionCoordinateMap P q) ∧
    (∀ q, D.shell.chi q = P.chi q)

/-- Specialize the proposal at a chart of the actual Kasteleyn family. -/
theorem s2At_of_S2 (hS2 : S2) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData)
    (hchart : S2PhysicalChart F y D) : S2At D := by
  obtain ⟨hs, hp, hD, hL, hA, hχ⟩ := hchart
  exact hS2 w F hsource y D hs hp hD hL hA hχ

/-- Control at zero coupling, on every adapted chart and at every scale. -/
theorem normalizedPureReferenceBeta_zero_history (D : AdaptedInfraredCutoffData) (j : ℕ) :
    normalizedPureReferenceBeta D (fun _ => 0) j = 0 := by
  let inst : JetSamplingKernel := jetF54SamplingKernel D
  let K₀ := JetKernel.zero D.shell.p
  have hloc (s : ℝ) : JetKernel.localize D.shell.p s ⟨0, 0, 0⟩ = K₀ := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
      JetKernel.finSum, JetKernel.add, K₀, JetKernel.zero]
  have htrim (k : ℕ) : K₀.trim D.shell k = K₀ := by
    simpa only [hloc] using JetKernel.trim_localize D.shell.p 0 ⟨0, 0, 0⟩ D.shell k
  have hnorm (ζ : ℂ) : K₀.normalize ζ = K₀ := by
    apply JetKernel.ext_value
    funext n a x
    exact mul_zero _
  have hadd : K₀.add K₀ = K₀ := by
    apply JetKernel.ext_value
    funext n a x
    exact add_zero (0 : ℂ)
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D (fun _ => 0))
  let g := criticalCanonicalReferencePairing D R.z
  let G := jetKernelCanonicalIntegration g
  have hstep (k : ℕ) : G.integration k K₀ = K₀ := by
    unfold JetKernelIntegration.integration JetKernelIntegration.selfPart
      JetKernelIntegration.branchingPart
    have hself (a : G.selfDatum k) : G.self k a K₀ = K₀ :=
      jetKernelTreeCanonicalSelf_zero (g k) a
    have hbranch (r : ℕ) (a : G.branchingDatum k (r + 2)) :
        G.branching k (r + 2) a (fun _ => K₀) = K₀ := by
      apply JetKernel.ext_value
      funext n α x
      exact JetKernel.oneStepColorContraction_value_zero_of_input_zero
        (g k) a (fun _ => K₀) 0 (fun _ _ _ => rfl) n α x
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.tsum, JetKernel.smul, JetKernel.add, hself, hbranch]
    simp [K₀, JetKernel.zero]
  let H := criticalCanonicalReadoutHistory (fun _ => 0) R.z j
  have hloc' (k : ℕ) :
      JetKernel.localize D.shell.p (infraredScale D.shell k) (H.localCoefficients k) = K₀ := by
    simpa only [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, Complex.ofReal_zero]
      using hloc (infraredScale D.shell k)
  have hflow (k : ℕ) : G.irrelevantFlow D.shell H K₀ k = K₀ := by
    induction k with
    | zero => exact htrim 0
    | succ k ih =>
      rw [JetKernelIntegration.irrelevantFlow, hloc', ih, hadd, hstep, hnorm, htrim]
  have hU : criticalCanonicalReferenceUnrescaled D (fun _ => 0) R.z j = K₀ := by
    change G.integration j (G.flowInput D.shell H K₀ j) = K₀
    rw [JetKernelIntegration.flowInput, hloc', hflow, hadd, hstep]
  unfold normalizedPureReferenceBeta
  dsimp only
  rw [hU, sourceRGAction_localPart_mk]
  simp [JetKernel.localReadout, JetKernel.symbol, K₀, JetKernel.zero]

/-- Control at shell zero in the closed-ball units of the proposal. -/
theorem normalizedPureReferenceBeta_shell_zero_bound (D : AdaptedInfraredCutoffData) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε →
      |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C * |t| ^ 2 := by
  obtain ⟨ε, hε, C, hC, hbound⟩ := normalizedPureReferenceBeta_zero_le D
  refine ⟨ε / 2, C + 1, by positivity, by positivity, fun t ht => ?_⟩
  rw [sq_abs]
  exact (hbound t (lt_of_le_of_lt ht (by linarith))).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg t))

/-- The flat quartic difference for the two-history telescope (§5.4.2 [`sec:critical-flow`]).
The second-derivative bound on the enlarged real interval is supplied separately. -/
theorem normalizedPureReferenceBeta_flat_difference_of_S2
    (hS2 : S2) (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData)
    (hchart : S2PhysicalChart F y D) (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ ε : ℝ, 0 < ε → 2 * ε ≤ ε₀ → ∀ j : ℕ,
    let f := fun t => normalizedPureReferenceBeta D (fun _ => t) j
    (∀ s, |s| ≤ 2 * ε → DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧
      |deriv (deriv f) s| ≤ M) →
    ∀ t t', |t| ≤ ε → |t'| ≤ ε →
      |f t - f t'| ≤ C * ε * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j) * |t - t'| :=
  normalizedPureReferenceBeta_flat_difference_of_cancellation D
    (s2At_of_S2 hS2 w F hsource y D hchart) M hM

/-- Choose an eligible physical base chart before transferring S2 to the canonical
base `B₀` and back to the moving charts (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The first premise
beyond the family and S2 is `hbaseChart`. The same determinant scaling identity
covers the base chart and each target chart. The base bound is in the units of `B₀`,
so the common physical radius is `ε * Δmin` and its constant is `C / Δmin`. -/
theorem criticalMovingReferenceBeta_uniform_of_S2
    (hS2 : S2) (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hbaseChart : ∃ y, S2PhysicalChart F y (D y))
    (B₀ : ℝ → ℕ → ℝ) (Δmin : ℝ) (hmin : 0 < Δmin)
    (hΔ : ∀ y, S2PhysicalChart F y (D y) →
      Δmin ≤ |LinearMap.det (D y).A.toLinearEquiv.toLinearMap|)
    (hscale : ∀ y, S2PhysicalChart F y (D y) → ∀ t j,
      let Δ := |LinearMap.det (D y).A.toLinearEquiv.toLinearMap|
      normalizedPureReferenceBeta (D y) (fun _ => t) j = Δ * B₀ (t / Δ) j) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      (∀ t, |t| ≤ ε → ∀ j, |B₀ t j| ≤ C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) ∧
      ∀ y, S2PhysicalChart F y (D y) → ∀ t, |t| ≤ ε * Δmin → ∀ j,
        |normalizedPureReferenceBeta (D y) (fun _ => t) j| ≤
          (C / Δmin) * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  let Δ := fun y => |LinearMap.det (D y).A.toLinearEquiv.toLinearMap|
  let decay := fun j : ℕ => (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)
  obtain ⟨y₀, hy₀⟩ := hbaseChart
  have hΔ₀ : 0 < Δ y₀ := hmin.trans_le (hΔ y₀ hy₀)
  obtain ⟨ε₀, C₀, hε₀, hC₀, hflat⟩ := s2At_of_S2 hS2 w F hsource y₀ (D y₀) hy₀
  have hbase : ∀ t : ℝ, |t| ≤ ε₀ / Δ y₀ → ∀ j,
      |B₀ t j| ≤ (C₀ * Δ y₀) * |t| ^ 2 * decay j := by
    intro t ht j
    have ht' : |Δ y₀ * t| ≤ ε₀ := by
      rw [abs_mul, abs_of_pos hΔ₀, mul_comm]
      exact (le_div_iff₀ hΔ₀).mp ht
    have hb := hflat (Δ y₀ * t) ht' j
    change _ ≤ C₀ * |Δ y₀ * t| ^ 2 * decay j at hb
    have hs : normalizedPureReferenceBeta (D y₀) (fun _ => Δ y₀ * t) j =
        Δ y₀ * B₀ t j := by
      rw [show _ = Δ y₀ * B₀ (Δ y₀ * t / Δ y₀) j from hscale y₀ hy₀ _ _,
        mul_div_cancel_left₀ _ hΔ₀.ne']
    rw [hs, abs_mul, abs_of_pos hΔ₀, abs_mul, abs_of_pos hΔ₀] at hb
    apply le_of_mul_le_mul_left _ hΔ₀
    calc
      Δ y₀ * |B₀ t j| ≤ C₀ * (Δ y₀ * |t|) ^ 2 * decay j := hb
      _ = Δ y₀ * ((C₀ * Δ y₀) * |t| ^ 2 * decay j) := by ring
  refine ⟨ε₀ / Δ y₀, C₀ * Δ y₀, by positivity, by positivity, hbase, ?_⟩
  exact criticalMovingReferenceBeta_uniform_of_determinant_scaling
    {y | S2PhysicalChart F y (D y)} Δ Δmin _ _ hmin (by positivity) hΔ
    (fun y t j => normalizedPureReferenceBeta (D y) (fun _ => t) j) B₀ decay
    (fun j => by dsimp [decay]; positivity) hscale hbase

private theorem s2_historyWeight_mul_decay_le_one (a : ℝ)
    (ha : criticalHistoryExponent ≤ a) (j : ℕ) :
    criticalFlowHistoryWeight j * (2 : ℝ) ^ (-a * j) ≤ 1 := by
  unfold criticalFlowHistoryWeight
  rw [← Real.rpow_natCast (2 ^ criticalHistoryExponent) j,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_zero (2 : ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  linarith

private theorem s2_terminalQuartic_le (H H' : SourceCriticalHistory)
    (h₀ : H.lambda 0 = H'.lambda 0) (j : ℕ) :
    ENNReal.ofReal |H.lambda j - H'.lambda j| ≤
      ENNReal.ofReal criticalFlowHistoryDecayConstant * sourceCriticalHistoryDistance H H' := by
  let r := (2 : ℝ) ^ (-criticalHistoryExponent)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr₁ : r < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    norm_num [criticalHistoryExponent]
  let l := fun k => H.lambda k - H'.lambda k
  let d := sourceCriticalHistoryDistance H H'
  have hstep (k : ℕ) : ENNReal.ofReal |l (k + 1) - l k| ≤ ENNReal.ofReal (r ^ k) * d := by
    have hw : 0 ≤ criticalFlowHistoryWeight k := by unfold criticalFlowHistoryWeight; positivity
    have hweight : r ^ k * criticalFlowHistoryWeight k = 1 := by
      dsimp [r, criticalFlowHistoryWeight]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_pow, inv_mul_cancel₀]
      positivity
    have he : l (k + 1) - l k =
        (H.lambda (k + 1) - H.lambda k) - (H'.lambda (k + 1) - H'.lambda k) := by
      dsimp [l]
      ring
    have hentry : ENNReal.ofReal (criticalFlowHistoryWeight k * |l (k + 1) - l k|) ≤ d := by
      rw [he]
      have hk := le_iSup (fun i => ENNReal.ofReal (criticalFlowHistoryWeight i *
        max ‖H.q i - H'.q i‖
          |(H.lambda (i + 1) - H.lambda i) - (H'.lambda (i + 1) - H'.lambda i)|)) k
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right _ _) hw)).trans hk
    calc
      _ = ENNReal.ofReal (r ^ k) *
          ENNReal.ofReal (criticalFlowHistoryWeight k * |l (k + 1) - l k|) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_assoc, hweight, one_mul]
      _ ≤ _ := mul_le_mul_right hentry _
  have hsum (n : ℕ) :
      ENNReal.ofReal |l n| ≤ ENNReal.ofReal (∑ k ∈ Finset.range n, r ^ k) * d := by
    induction n with
    | zero => simp [l, h₀]
    | succ n ih =>
      have he : l (n + 1) = l n + (l (n + 1) - l n) := by ring
      calc
        _ ≤ ENNReal.ofReal (|l n| + |l (n + 1) - l n|) :=
          ENNReal.ofReal_le_ofReal ((congrArg abs he).le.trans (abs_add_le _ _))
        _ = ENNReal.ofReal |l n| + ENNReal.ofReal |l (n + 1) - l n| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := by
          rw [Finset.sum_range_succ, ENNReal.ofReal_add (Finset.sum_nonneg fun k _ =>
            pow_nonneg hr.le k) (pow_nonneg hr.le n), add_mul]
          exact add_le_add ih (hstep n)
  refine (hsum j).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) d)
  calc
    (∑ k ∈ Finset.range j, r ^ k) ≤ ∑' k : ℕ, r ^ k :=
      (summable_geometric_of_lt_one hr.le hr₁).sum_le_tsum _ (fun k _ => pow_nonneg hr.le k)
    _ = criticalFlowHistoryDecayConstant := tsum_geometric_of_lt_one hr.le hr₁

/-- Insert the canonical flat reference term into the sampled half-chart two-history
estimates (§5.4.2 [`sec:critical-flow`]). `hsize` and `hdiffResidual` concern the full vector
after subtracting the terminal `normalizedPureReferenceBeta` from its quartic
coordinate. The bounds capture the reference-history variation, the
full-minus-reference estimates and the normalization drift. The conclusion feeds
`sourceCriticalFlow_backwardTailContraction_of_twoHistory`.
`sourceCriticalFlow_sharpRepresented_of_twoHistory_and_treeStatements` also
uses the zero-endpoint estimates and tree statements. -/
theorem sourceCausalCriticalTwoHistory_of_S2
    (hS2 : S2) (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData)
    (hchart : S2PhysicalChart F y D) (M : ℝ) (hM : 0 ≤ M)
    (V : JetKernel D.shell.p) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ ε ρ δ A : ℝ, 0 < ε → 2 * ε ≤ ε₀ → 0 ≤ ρ → 0 ≤ δ → 0 ≤ A →
      let d := criticalHalfCutoff D
      let f := fun j t => normalizedPureReferenceBeta D (fun _ => t) j
      let Q : SourceCriticalHistory → ℕ → JetFlowLocalVector := fun H j =>
        (0, 0, (f j (H.lambda j) : ℂ))
      let R := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j) - Q H j
      let size := δ + ε * (ρ + infraredScale d.shell 0) + ε ^ 2
      let lip := ε + infraredScale d.shell 0 + δ / ε
      (∀ j s, |s| ≤ 2 * ε → DifferentiableAt ℝ (f j) s ∧
        DifferentiableAt ℝ (deriv (f j)) s ∧ |deriv (deriv (f j)) s| ≤ M) →
      (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
        ∀ j, criticalFlowHistoryWeight j * ‖R H j‖ ≤ A * size) →
      (∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
        SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
        H.lambda 0 = H'.lambda 0 → ∀ j,
        ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) ≤
          ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H') →
      SourceCausalCriticalTwoHistory D V ε ρ δ (A + C) := by
  obtain ⟨εs, Cs, hεs, hCs, hflat⟩ := s2At_of_S2 hS2 w F hsource y D hchart
  obtain ⟨εd, Cd, hεd, hCd, hdiff⟩ :=
    normalizedPureReferenceBeta_flat_difference_of_S2 hS2 w F hsource y D hchart M hM
  let c := criticalFlowHistoryDecayConstant
  let C := max Cs (Cd * c)
  have hC : 0 < C := hCs.trans_le (le_max_left _ _)
  refine ⟨min εs εd, C, lt_min hεs hεd, hC, ?_⟩
  intro ε ρ δ A hε hball hρ hδ hA d f Q R size lip hderiv
    hsize hdiffResidual
  have hεs' : ε ≤ εs := (by linarith : ε ≤ 2 * ε).trans
    (hball.trans (min_le_left _ _))
  have hεd' : 2 * ε ≤ εd := hball.trans (min_le_right _ _)
  have hs : 0 ≤ infraredScale d.shell 0 := (div_pos d.shell.dStar.property (by positivity)).le
  have hsq : ε ^ 2 ≤ size := le_add_of_nonneg_left (by positivity)
  have hlip : ε ≤ lip := (le_add_of_nonneg_right hs).trans
    (le_add_of_nonneg_right (div_nonneg hδ hε.le))
  have hw (j : ℕ) : 0 ≤ criticalFlowHistoryWeight j := by unfold criticalFlowHistoryWeight; positivity
  let B := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j)
  have hsplit (H : SourceCriticalHistory) (j : ℕ) : B H j = R H j + Q H j :=
    (sub_add_cancel (B H j) (Q H j)).symm
  constructor
  · intro H hreal hsmall
    apply iSup_le
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hQ : ‖Q H j‖ = |f j (H.lambda j)| := by
      simp [Q, Prod.norm_def, Complex.norm_real]
    have hf := hflat (H.lambda j) ((hsmall.1 j).trans hεs') j
    change |f j (H.lambda j)| ≤ _ at hf
    change criticalFlowHistoryWeight j * ‖B H j‖ ≤ (A + C) * size
    calc
      _ ≤ criticalFlowHistoryWeight j * (‖R H j‖ + ‖Q H j‖) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)
      _ ≤ A * size + C * size := by
        rw [mul_add]
        apply add_le_add (hsize H hreal hsmall j)
        rw [hQ]
        calc
          _ ≤ criticalFlowHistoryWeight j * (Cs * |H.lambda j| ^ 2 *
              (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := mul_le_mul_of_nonneg_left hf (hw j)
          _ = (Cs * |H.lambda j| ^ 2) *
              (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := by ring
          _ ≤ Cs * |H.lambda j| ^ 2 := mul_le_of_le_one_right (by positivity)
            (s2_historyWeight_mul_decay_le_one _ (by norm_num [criticalHistoryExponent]) j)
          _ ≤ C * size :=
            mul_le_mul (le_max_left _ _) ((pow_le_pow_left₀ (abs_nonneg _) (hsmall.1 j) 2).trans hsq)
              (sq_nonneg _) hC.le
      _ = _ := by ring
  · intro H H' hreal hreal' hsmall hsmall' h₀
    apply iSup_le
    intro j
    change ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j - B H' j‖) ≤
      ENNReal.ofReal ((A + C) * lip) * sourceCriticalHistoryDistance H H'
    have hQ : ‖Q H j - Q H' j‖ = |f j (H.lambda j) - f j (H'.lambda j)| := by
      simp [Q, Prod.norm_def, ← Complex.ofReal_sub, Complex.norm_real]
    have hf := hdiff ε hε hεd' j (hderiv j) (H.lambda j) (H'.lambda j) (hsmall.1 j) (hsmall'.1 j)
    change |f j (H.lambda j) - f j (H'.lambda j)| ≤ _ at hf
    have hQ' : criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖ ≤
        (Cd * ε) * |H.lambda j - H'.lambda j| := by
      rw [hQ]
      calc
        _ ≤ criticalFlowHistoryWeight j * _ := mul_le_mul_of_nonneg_left hf (hw j)
        _ = (Cd * ε * |H.lambda j - H'.lambda j|) *
            (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (s2_historyWeight_mul_decay_le_one _ (by norm_num [criticalHistoryExponent]) j)
    have hQdist : ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) ≤
        ENNReal.ofReal (C * lip) * sourceCriticalHistoryDistance H H' := by
      refine (ENNReal.ofReal_le_ofReal hQ').trans ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      refine (mul_le_mul_right (s2_terminalQuartic_le H H' h₀ j) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      calc
        Cd * ε * c = (Cd * c) * ε := by ring
        _ ≤ C * lip := mul_le_mul (le_max_right _ _) hlip hε.le hC.le
    have he : B H j - B H' j = (R H j - R H' j) + (Q H j - Q H' j) := by
      rw [hsplit H, hsplit H']
      abel
    calc
      _ ≤ ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) +
          ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (hw j) (norm_nonneg _))
          (mul_nonneg (hw j) (norm_nonneg _)), ← mul_add, he]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j))
      _ ≤ ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H' +
          ENNReal.ofReal (C * lip) * sourceCriticalHistoryDistance H H' :=
        add_le_add (hdiffResidual H H' hreal hreal' hsmall hsmall' h₀ j) hQdist
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC.le (hε.le.trans hlip)),
          ← add_mul]

/-- Diagnostic recovery of the literal half-chart two-history estimates
(§5.4.2 [`sec:critical-flow`]) from the raw residual bounds. The comparison
`hflatReadout` relates the raw and canonical constant-history betas
on the physical interval. -/
theorem sourceCausalCriticalLiteralTwoHistory_of_S2
    (hS2 : S2) (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData)
    (hchart : S2PhysicalChart F y D) (M : ℝ) (hM : 0 ≤ M)
    (V : JetKernel D.shell.p) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ ε ρ δ A : ℝ, 0 < ε → 2 * ε ≤ ε₀ → 0 ≤ ρ → 0 ≤ δ → 0 ≤ A →
      let d := criticalHalfCutoff D
      let full := criticalMatchingShell d (adaptedInfraredCutoff D 0) false
      let reference := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
      let f := fun j t => normalizedPureReferenceBeta D (fun _ => t) j
      let fRaw := fun j t => sourceCausalReferenceBeta d reference (fun _ => t) j
      let Q : SourceCriticalHistory → ℕ → JetFlowLocalVector := fun H j =>
        (0, 0, (fRaw j (H.lambda j) : ℂ))
      let R := fun H j => jetFlowLocalEncode (sourceCausalCriticalBeta d full reference V H j) - Q H j
      let size := δ + ε * (ρ + infraredScale d.shell 0) + ε ^ 2
      let lip := ε + infraredScale d.shell 0 + δ / ε
      (∀ j s, |s| ≤ 2 * ε → DifferentiableAt ℝ (f j) s ∧
        DifferentiableAt ℝ (deriv (f j)) s ∧ |deriv (deriv (f j)) s| ≤ M) →
      (∀ j t, |t| ≤ ε → fRaw j t = f j t) →
      (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
        ∀ j, criticalFlowHistoryWeight j * ‖R H j‖ ≤ A * size) →
      (∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
        SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
        H.lambda 0 = H'.lambda 0 → ∀ j,
        ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) ≤
          ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H') →
      SourceCausalCriticalLiteralTwoHistory d full reference V ε ρ δ (A + C) := by
  obtain ⟨εs, Cs, hεs, hCs, hflat⟩ := s2At_of_S2 hS2 w F hsource y D hchart
  obtain ⟨εd, Cd, hεd, hCd, hdiff⟩ :=
    normalizedPureReferenceBeta_flat_difference_of_S2 hS2 w F hsource y D hchart M hM
  let c := criticalFlowHistoryDecayConstant
  let C := max Cs (Cd * c)
  have hC : 0 < C := hCs.trans_le (le_max_left _ _)
  refine ⟨min εs εd, C, lt_min hεs hεd, hC, ?_⟩
  intro ε ρ δ A hε hball hρ hδ hA d full reference f fRaw Q R size lip hderiv
    hflatReadout hsize hdiffResidual
  have hεs' : ε ≤ εs := (by linarith : ε ≤ 2 * ε).trans
    (hball.trans (min_le_left _ _))
  have hεd' : 2 * ε ≤ εd := hball.trans (min_le_right _ _)
  have hs : 0 ≤ infraredScale d.shell 0 := (div_pos d.shell.dStar.property (by positivity)).le
  have hsq : ε ^ 2 ≤ size := le_add_of_nonneg_left (by positivity)
  have hlip : ε ≤ lip := (le_add_of_nonneg_right hs).trans
    (le_add_of_nonneg_right (div_nonneg hδ hε.le))
  have hw (j : ℕ) : 0 ≤ criticalFlowHistoryWeight j := by unfold criticalFlowHistoryWeight; positivity
  let B := fun H j => jetFlowLocalEncode (sourceCausalCriticalBeta d full reference V H j)
  have hsplit (H : SourceCriticalHistory) (j : ℕ) : B H j = R H j + Q H j :=
    (sub_add_cancel (B H j) (Q H j)).symm
  constructor
  · intro H hreal hsmall
    apply iSup_le
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hQ : ‖Q H j‖ = |f j (H.lambda j)| := by
      simp [Q, Prod.norm_def, Complex.norm_real, hflatReadout j _ (hsmall.1 j)]
    have hf := hflat (H.lambda j) ((hsmall.1 j).trans hεs') j
    change |f j (H.lambda j)| ≤ _ at hf
    change criticalFlowHistoryWeight j * ‖B H j‖ ≤ (A + C) * size
    calc
      _ ≤ criticalFlowHistoryWeight j * (‖R H j‖ + ‖Q H j‖) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)
      _ ≤ A * size + C * size := by
        rw [mul_add]
        apply add_le_add (hsize H hreal hsmall j)
        rw [hQ]
        calc
          _ ≤ criticalFlowHistoryWeight j * (Cs * |H.lambda j| ^ 2 *
              (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := mul_le_mul_of_nonneg_left hf (hw j)
          _ = (Cs * |H.lambda j| ^ 2) *
              (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)) := by ring
          _ ≤ Cs * |H.lambda j| ^ 2 := mul_le_of_le_one_right (by positivity)
            (s2_historyWeight_mul_decay_le_one _ (by norm_num [criticalHistoryExponent]) j)
          _ ≤ C * size :=
            mul_le_mul (le_max_left _ _) ((pow_le_pow_left₀ (abs_nonneg _) (hsmall.1 j) 2).trans hsq)
              (sq_nonneg _) hC.le
      _ = _ := by ring
  · intro H H' hreal hreal' hsmall hsmall' h₀
    apply iSup_le
    intro j
    change ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j - B H' j‖) ≤
      ENNReal.ofReal ((A + C) * lip) * sourceCriticalHistoryDistance H H'
    have hQ : ‖Q H j - Q H' j‖ = |f j (H.lambda j) - f j (H'.lambda j)| := by
      simp [Q, Prod.norm_def, ← Complex.ofReal_sub, Complex.norm_real,
        hflatReadout j _ (hsmall.1 j), hflatReadout j _ (hsmall'.1 j)]
    have hf := hdiff ε hε hεd' j (hderiv j) (H.lambda j) (H'.lambda j) (hsmall.1 j) (hsmall'.1 j)
    change |f j (H.lambda j) - f j (H'.lambda j)| ≤ _ at hf
    have hQ' : criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖ ≤
        (Cd * ε) * |H.lambda j - H'.lambda j| := by
      rw [hQ]
      calc
        _ ≤ criticalFlowHistoryWeight j * _ := mul_le_mul_of_nonneg_left hf (hw j)
        _ = (Cd * ε * |H.lambda j - H'.lambda j|) *
            (criticalFlowHistoryWeight j * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (s2_historyWeight_mul_decay_le_one _ (by norm_num [criticalHistoryExponent]) j)
    have hQdist : ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) ≤
        ENNReal.ofReal (C * lip) * sourceCriticalHistoryDistance H H' := by
      refine (ENNReal.ofReal_le_ofReal hQ').trans ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      refine (mul_le_mul_right (s2_terminalQuartic_le H H' h₀ j) _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cd * ε)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      calc
        Cd * ε * c = (Cd * c) * ε := by ring
        _ ≤ C * lip := mul_le_mul (le_max_right _ _) hlip hε.le hC.le
    have he : B H j - B H' j = (R H j - R H' j) + (Q H j - Q H' j) := by
      rw [hsplit H, hsplit H']
      abel
    calc
      _ ≤ ENNReal.ofReal (criticalFlowHistoryWeight j * ‖R H j - R H' j‖) +
          ENNReal.ofReal (criticalFlowHistoryWeight j * ‖Q H j - Q H' j‖) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (hw j) (norm_nonneg _))
          (mul_nonneg (hw j) (norm_nonneg _)), ← mul_add, he]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j))
      _ ≤ ENNReal.ofReal (A * lip) * sourceCriticalHistoryDistance H H' +
          ENNReal.ofReal (C * lip) * sourceCriticalHistoryDistance H H' :=
        add_le_add (hdiffResidual H H' hreal hreal' hsmall hsmall' h₀ j) hQdist
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC.le (hε.le.trans hlip)),
          ← add_mul]

end TiltedIsing.Impl.RG
