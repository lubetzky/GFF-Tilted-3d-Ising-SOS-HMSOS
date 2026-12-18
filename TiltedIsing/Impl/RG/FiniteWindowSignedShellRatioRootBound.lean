-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioScalarSeries
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioVacuum
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherPolarization
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherDerivative
import all TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot
import all TiltedIsing.Impl.RG.FiniteWindowStagedHigherFactoring
import TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.ReceivingScalar
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Positive scalar derivatives at a prescribed ordinary shell ratio -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The scalar of one regular shell with an independently prescribed ratio,
written on prepared coordinates and centered at the input vacuum. -/
noncomputable def stagedSignedScalarRoot (w : Window) (j : ℕ) (ζ : ℂ)
    (X Y : PreparedCoords w) : ℂ :=
  let C := stagedShellCov w j ζ
  Complex.log (scalarPart (integrate C (packet9ShellOfCoordinates Y)) /
    scalarPart (integrate C (packet9ShellOfCoordinates X))) - Y ∅

private theorem stagedSignedScalarRoot_analyticAt (w : Window) (j : ℕ) (ζ : ℂ)
    (X : PreparedCoords w)
    (h : scalarPart (integrate (stagedShellCov w j ζ) (packet9ShellOfCoordinates X)) ≠ 0) :
    AnalyticAt ℂ (stagedSignedScalarRoot w j ζ X) X := by
  have hCoords : Packet9FiniteWindowAlgCoordsAnalytic packet9ShellOfCoordinates X := by
    intro S
    simp only [stagedShell_coord w]
    exact (ContinuousLinearMap.proj S : PreparedCoords w →L[ℂ] ℂ).analyticAt X
  have hi := packet9PilotCoordsLinearMap (partialWick (stagedShellCov w j ζ))
    (packet9PilotCoordsExpTrunc (packet9PilotCoordsLinearMap substitute.toLinearMap hCoords))
  have hLog := packet9FiniteWindowLogRatio_analyticAt_of_coords
    (fun a => integrate (stagedShellCov w j ζ) (packet9ShellOfCoordinates a)) X hi h
  exact hLog.fun_sub ((ContinuousLinearMap.proj ∅ : PreparedCoords w →L[ℂ] ℂ).analyticAt X)

private theorem scalarPart_integrate_eq_exp_of_scalarSummable (w : Window) (j : ℕ) (ζ : ℂ)
    {Y : PreparedCoords w} (hY : Y ∈ PreparedTame w) :
    let C := stagedShellCov w j ζ
    let A := substitute (packet9ShellOfCoordinates Y)
    Summable (fun r => ‖scalarPart (stepLogCoefficient C A r)‖) →
    scalarPart (integrate C (packet9ShellOfCoordinates Y)) =
      Complex.exp (∑' r, scalarPart (stepLogCoefficient C A r)) := by
  intro C A hSeries
  have hA : scalarPart A = 0 := by
    rw [scalarPart_substitute]
    exact (stagedShell_coord w Y ∅).trans (hY ∅ (Or.inl rfl))
  have hEven : Packet9ReferenceEven (packet9ShellOfCoordinates Y) := by
    apply stagedShell_even_of_odd_coord_zero
    intro S hS
    rw [stagedShell_coord w]
    exact hY S (Or.inr hS)
  have hParity : parityMap _ (splitAlg A) = splitAlg A := by
    unfold Packet9ReferenceEven at hEven
    unfold A splitAlg substitute
    rw [Packet7R1.parityMap_exteriorMap, Packet7R1.parityMap_exteriorMap, hEven]
  let m := irDim (packet7InitialRadius w.D) w.L
  letI : FiniteDimensional ℂ (Alg m) := resumFinite m
  letI : NormedRing (Alg m) := resumNormed m
  letI : NormedAlgebra ℂ (Alg m) := resumAlgebra m
  letI : CompleteSpace (Alg m) := resumComplete m
  have hNorm := summable_norm_stepLogCoefficient_of_vacuumLog C hA hParity hSeries
  letI : IsTopologicalAddGroup (Alg m) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI : IsBoundedSMul ℂ (Alg m) := IsBoundedSMul.of_norm_smul_le (resumAlgebra m).norm_smul_le
  letI : ContinuousSMul ℂ (Alg m) := IsBoundedSMul.continuousSMul
  have hAll (S : Finset (Fin (4*m))) :
      Summable (fun r => ‖(basis m).coord S (stepLogCoefficient C A r)‖) := by
    let r := (basis m).coord S
    exact (hNorm.of_norm.hasSum.map r r.continuous_of_finiteDimensional).summable.norm
  refine (partialWick_expTrunc_of_summable C hA hAll).1.trans ?_
  exact congrArg Complex.exp (coord_stepLogSum C A ∅)

private theorem stagedSignedScalarRoot_path_hasSum
    (w : Window) (j : ℕ) (ζ : ℂ) (X Y : PreparedCoords w) (hX : X ∈ PreparedTame w)
    (hY : Y ∈ PreparedTame w) (k : ℕ) (hk : 0 < k) {ρ : ℝ} (hρ : 0 < ρ) :
    let p (r : ℕ) (z : ℂ) := stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ r
      (fun _ => X + z • Y)
    (∃ M : ℕ → ℝ, Summable M ∧ ∀ r (z : ℂ), ‖z‖ < ρ → ‖p r z‖ ≤ M r) →
    HasSum (fun r => iteratedDeriv k (p r) 0)
      (iteratedDeriv k (fun z : ℂ => stagedSignedScalarRoot w j ζ X (X + z • Y)) 0) := by
  intro p ⟨M, hM, hBound⟩
  let C := stagedShellCov w j ζ
  let B := Metric.ball (0 : ℂ) ρ
  let Q (z : ℂ) := ∑' r, p r z
  have hT (z : ℂ) : X + z • Y ∈ PreparedTame w := by
    intro S hS
    change X S + z * Y S = 0
    simp only [hX S hS, hY S hS, mul_zero, add_zero]
  have hP (r n : ℕ) : ContDiff ℂ n (p r) := by
    dsimp only [p]
    simp_rw [stagedMultilinearPath_expand]
    exact ContDiff.sum fun s _ => (contDiff_id.pow _).mul contDiff_const
  have hD (r : ℕ) (z : ℂ) (hz : z ∈ B) : ‖p r z‖ ≤ M r :=
    hBound r z (by simpa only [B, Metric.mem_ball, dist_zero_right] using hz)
  have hQ : ContinuousAt Q 0 :=
    (continuousOn_tsum (fun r => (hP r 0).continuous.continuousOn) hM hD).continuousAt
      (Metric.ball_mem_nhds 0 hρ)
  have hExp (z : ℂ) (hz : z ∈ B) :
      scalarPart (integrate C (packet9ShellOfCoordinates (X + z • Y))) = Complex.exp (Q z) := by
    have hSum := hM.of_nonneg_of_le (fun r => norm_nonneg (p r z)) (fun r => hD r z hz)
    have hSum' : Summable (fun r => ‖scalarPart (stepLogCoefficient C
        (substitute (packet9ShellOfCoordinates (X + z • Y))) r)‖) := by
      simpa only [p, C, scalarPart, stagedCumulantTestWithCovariance_diag] using hSum
    simpa only [Q, p, C, scalarPart, stagedCumulantTestWithCovariance_diag] using
      scalarPart_integrate_eq_exp_of_scalarSummable w j ζ (hT z) hSum'
  have hBase := hExp 0 (Metric.mem_ball_self hρ)
  rw [zero_smul, add_zero] at hBase
  have hIm : ContinuousAt (fun z => (Q z - Q 0).im) 0 :=
    Complex.continuous_im.continuousAt.comp (hQ.sub continuousAt_const)
  have hNear : ∀ᶠ z in 𝓝 0, (Q z - Q 0).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    hIm.eventually (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  have hEq : (fun z : ℂ => stagedSignedScalarRoot w j ζ X (X + z • Y)) =ᶠ[𝓝 0]
      fun z => Q z - Q 0 := by
    filter_upwards [hNear, Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz hzB
    change Complex.log (scalarPart (integrate C (packet9ShellOfCoordinates (X + z • Y))) /
      scalarPart (integrate C (packet9ShellOfCoordinates X))) - (X + z • Y) ∅ = _
    rw [hExp z hzB, hBase, ← Complex.exp_sub, Complex.log_exp hz.1 hz.2.le, hT z ∅ (Or.inl rfl),
      sub_zero]
  have hCentered : iteratedDeriv k (fun z => Q z - Q 0) 0 = iteratedDeriv k Q 0 := by
    rw [show (fun z => Q z - Q 0) = (fun z => -Q 0 + Q z) from
      funext fun z => by rw [sub_eq_add_neg, add_comm]]
    exact iteratedDeriv_const_add hk (-Q 0)
  rw [hEq.iteratedDeriv_eq k, hCentered]
  let Ppartial (s : Finset ℕ) (z : ℂ) := ∑ r ∈ s, p r z
  have hDL (n : ℕ) : TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (Ppartial s))
      (iteratedDeriv n Q) atTop B := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using (tendstoUniformlyOn_tsum hM hD).tendstoLocallyUniformlyOn
    | succ n ih =>
      have hs (s : Finset ℕ) : ContDiff ℂ (n+1) (Ppartial s) :=
        ContDiff.sum fun r _ => hP r _
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun s =>
        ((hs s).differentiable_iteratedDeriv' n).differentiableOn) Metric.isOpen_ball
  change Tendsto (fun s : Finset ℕ => ∑ r ∈ s, iteratedDeriv k (p r) 0) atTop _
  convert (hDL k).tendsto_at (Metric.mem_ball_self hρ) using 1
  ext s
  exact (iteratedDeriv_fun_sum fun r _ => (hP r k).contDiffAt).symm

/-- On the complex ratio disc, the ordinary cap supplies a bound on
all positive derivatives of the actual centered scalar shell. Its size
depends on the number of marked directions and their staged seminorms.
It is independent of the period. -/
theorem stagedSignedScalarRoot_bound_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖ζ‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
      ∀ H κ t : ℝ, 20 * Real.sqrt stagedWordConst ≤ H →
      16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₀ →
      ∀ X : PreparedCoords w, X ∈ PreparedTame w →
        stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
      AnalyticAt ℂ (stagedSignedScalarRoot w j ζ X) X ∧
      ∀ (n : ℕ), 0 < n → ∀ y : Fin n → PreparedCoords w, (∀ a, y a ∈ PreparedTame w) →
        ‖iteratedFDeriv ℂ n (stagedSignedScalarRoot w j ζ X) X y‖ ≤
          (2^(n+1) * (n : ℝ)^n) * ∏ a, stagedSeminormOf w H j (y a) := by
  classical
  obtain ⟨A, hA, hPrice⟩ := stagedRootOrder_deriv_le_of_cap_atPrescribedRatio P
  obtain ⟨Γ, t₁, _, hΓ, ht₁, hLog⟩ := packet9SignedShell_vacuumLog_summable_atRatio_of_ordinaryCap P
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨min (1 / (4*A)) t₁, lt_min (by positivity) ht₁, ?_⟩
  intro i ζ j L hL N w hζ hSide H κ t hH hH' hκ ht ht₀ X hX hCap
  have hAt : A * t ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * A)).mp (ht₀.trans (min_le_left _ _))
    linarith
  have hΓH := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ) (by norm_num : 0 ≤ (16 : ℝ))).trans hH'
  have hVac := hLog i L hL N j ζ hζ hSide H κ hΓH hκ X hX
    (hCap.trans (ENNReal.ofReal_le_ofReal (ht₀.trans (min_le_right _ _))))
  have hv : scalarPart (integrate (stagedShellCov w j ζ) (packet9ShellOfCoordinates X)) ≠ 0 :=
    (scalarPart_integrate_eq_exp_of_scalarSummable w j ζ hX hVac).trans_ne (Complex.exp_ne_zero _)
  let R := stagedSignedScalarRoot w j ζ X
  have hAnalytic := stagedSignedScalarRoot_analyticAt w j ζ X hv
  refine ⟨hAnalytic, ?_⟩
  intro n hn y hy
  have hSmooth := hAnalytic.contDiffAt (n := ⊤)
  let S : Submodule ℂ (PreparedCoords w) :=
    { carrier := PreparedTame w
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {u v} hu hv U hU => by
        change u U + v U = 0
        rw [hu U hU, hv U hU, add_zero]
      smul_mem' := fun z u hu U hU => by
        change z * u U = 0
        rw [hu U hU, mul_zero] }
  let emb : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  let ν' : Seminorm ℂ (Unit → ℂ) :=
    (normSeminorm ℂ ℂ).comp (LinearMap.proj () : (Unit → ℂ) →ₗ[ℂ] ℂ)
  let D := emb.compContinuousMultilinearMap (iteratedFDeriv ℂ n R X)
  let K : ℝ := n.factorial * 2^(n+1)
  have hSym (v : Fin n → PreparedCoords w) (σ : Equiv.Perm (Fin n)) : D (v ∘ σ) = D v :=
    congrArg emb (hSmooth.iteratedFDeriv_comp_perm v σ)
  have hDiag : ∀ Y ∈ S, ν' (D (fun _ => Y)) ≤ K * (stagedSeminormOf w H j Y)^n := by
    intro Y hY
    change Y ∈ PreparedTame w at hY
    change ‖iteratedFDeriv ℂ n R X (fun _ => Y)‖ ≤ _
    let C := stagedShellCov w j ζ
    let p (r : ℕ) (z : ℂ) := stagedCumulantTestWithCovariance w C ∅ r (fun _ => X + z • Y)
    let b := stagedSeminormOf w H j Y
    have hb : 0 ≤ b := apply_nonneg _ _
    let ρ := 1 / (4*(1+b))
    have hρ : 0 < ρ := by unfold ρ; positivity
    have hp k l (hk : 0 < k) := hPrice i ζ j L hL N hζ hSide H κ t hH hH' hκ ht X Y hX hY hCap k l hk
    have hVac' : Summable (fun r => ‖p r 0‖) := by
      simpa only [p, C, scalarPart, zero_smul, add_zero, stagedCumulantTestWithCovariance_diag, stagedShellCov, w] using hVac
    have hEnv : ∃ M : ℕ → ℝ, Summable M ∧ ∀ r (z : ℂ), ‖z‖ < ρ → ‖p r z‖ ≤ M r := by
      have hGeom : Summable (fun r : ℕ => (1 / 2 : ℝ)^r) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine ⟨fun r => ‖p r 0‖ + (1 / 2 : ℝ)^r, hVac'.add hGeom, ?_⟩
      intro r z hz
      have hz' : ‖z‖ * b ≤ 1 / 4 := by
        have h := (le_div_iff₀ (by positivity : 0 < 4 * (1 + b))).mp hz.le
        nlinarith [norm_nonneg z]
      apply stagedRootOrder_scalar_normalEnvelope w C X Y (mul_nonneg hA₀.le ht) hAt hb _ r z hz'
      intro k l hk
      simpa only [show (k + l).choose k = (l + k).choose k by rw [Nat.add_comm k l]] using hp k l hk

    have hSeries := stagedSignedScalarRoot_path_hasSum w j ζ X Y hX hY n hn hρ hEnv
    have hPath : iteratedDeriv n (fun z : ℂ => R (X + z • Y)) 0 =
        iteratedFDeriv ℂ n R X (fun _ => Y) := by
      let f (v : PreparedCoords w) := R (X + v)
      let L : ℂ →L[ℂ] PreparedCoords w := (1 : ℂ →L[ℂ] ℂ).smulRight Y
      have hR : ContDiffAt ℂ n R (X + 0) := by
        simpa only [add_zero] using hSmooth.of_le (m := n) le_top
      have hf : ContDiffAt ℂ n f 0 := hR.comp 0 (by fun_prop)
      have hf' : iteratedFDeriv ℂ n f 0 = iteratedFDeriv ℂ n R X := by
        simpa only [add_zero] using iteratedFDeriv_comp_add_left (f := R) n X 0
      change iteratedDeriv n (f ∘ L) 0 = _
      unfold iteratedDeriv
      rw [iteratedFDeriv_at_zero_comp_linear L hf, hf']
      simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    let M (l : ℕ) := ((n.factorial : ℝ) * b^n) * ((l+n).choose n * (1/2 : ℝ)^l)
    have hHalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hM : Summable M := (summable_choose_mul_geometric_of_norm_lt_one n hHalf).mul_left _
    have hOrder (l : ℕ) : ‖iteratedDeriv n (p (l+n)) 0‖ ≤ M l := by
      rw [Nat.add_comm l n]
      refine (hp n l hn).trans ?_
      dsimp only [M]
      rw [Nat.add_comm l n]
      gcongr
      exact hAt.trans (by norm_num)
    have hZero (r : ℕ) (hr : r < n) : iteratedDeriv n (p r) 0 = 0 := by
      dsimp only [p]
      rw [stagedMultilinearTest_iteratedDeriv_path, Finset.sum_eq_zero, mul_zero]
      intro U hU
      have hCard := U.card_le_univ
      simp only [Fintype.card_fin, (Finset.mem_filter.mp hU).2] at hCard
      omega
    have hNorm := hM.of_nonneg_of_le (fun l => norm_nonneg (iteratedDeriv n (p (l+n)) 0)) hOrder
    have hShift := (hSeries.summable.sum_add_tsum_nat_add n)
    have hFront : (∑ r ∈ Finset.range n, iteratedDeriv n (p r) 0) = 0 :=
      Finset.sum_eq_zero fun r hr => hZero r (Finset.mem_range.mp hr)
    rw [hFront, zero_add, hSeries.tsum_eq, hPath] at hShift
    rw [← hShift]
    refine (norm_tsum_le_tsum_norm hNorm).trans ((hNorm.tsum_le_tsum hOrder hM).trans ?_)
    simp only [M, tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one n hHalf]
    have hTwo : (1 : ℝ) / (1-1/2)^(n+1) = 2^(n+1) := by
      rw [show (1 : ℝ) - 1/2 = (2 : ℝ)⁻¹ by norm_num, one_div, inv_pow, inv_inv]
    rw [hTwo]
    unfold K
    exact le_of_eq (by ring)
  have hBound := stagedSeminorm_multilinear_le_of_diagonal S (stagedSeminormOf w H j) ν' n D
    hSym (show 0 ≤ K by unfold K; positivity) hDiag y hy
  change ‖iteratedFDeriv ℂ n R X y‖ ≤ _ at hBound
  refine hBound.trans_eq ?_
  congr 1
  unfold K
  field_simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
