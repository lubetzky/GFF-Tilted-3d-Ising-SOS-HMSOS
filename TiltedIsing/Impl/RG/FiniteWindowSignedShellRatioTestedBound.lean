-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioRootBound
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioGuards
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioFieldMass
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixUVJets
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioVacuum
import TiltedIsing.Impl.RG.FiniteWindowTestedJetCalculus
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import all TiltedIsing.Impl.RG.SelectedFiniteWindowJointShellAnalytic
import all TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy
import Mathlib.Tactic

/-! # The tested scalar price from the marked jets at a varied prefix -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

attribute [local instance] finiteHolomorphyFinite finiteHolomorphyRing finiteHolomorphyAlgebra
  finiteHolomorphyAddGroup finiteHolomorphySMul

private theorem preparedSignedPrefix_analyticAt (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (z : ℕ → ℂ) (j : ℕ) :
    let D := w.D
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let A (k : ℕ) (t : Fin m → ℂ) :=
      gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F k w.L t
    let U (k : ℕ) (t : Fin m → ℂ) := gmt20NativeShellInput Q c w.L (z k) (A k t)
    AnalyticAt ℂ (fun (t : Fin m → ℂ) S => (basis _).coord S (A 0 t)) 0 →
    (∀ k ≤ j, ‖z k‖ ≤ 1 / 2) →
    (∀ k < j, scalarPart (integrate (Q.shellCovariance c w.L k (z k)) (U k 0)) ≠ 0) →
    AnalyticAt ℂ (fun (t : Fin m → ℂ) S => (basis _).coord S (U j t)) 0 := by
  intro D Q c A U hUV hz hVac
  have hDen (k : ℕ) (hk : k ≤ j) (b : ℝ) (hb : b ∈ Set.Icc 0 1) :
      1 + z k * (b : ℂ) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
    exact (mul_le_mul (hz k hk) hb.2 hb.1 (by norm_num)).trans_lt (by norm_num)
  have hField (k : ℕ) (hk : k ≤ j) : 1 + z k ≠ 0 := by
    simpa using hDen k hk 1 (by simp)
  have hRun (k : ℕ) (hk : k ≤ j) : AnalyticAt ℂ (A k) 0 := by
    induction k with
    | zero =>
      have hA (t : Fin m → ℂ) : A 0 t = ∑ S, (basis _).coord S (A 0 t) • basis _ S := by
        simpa only [Module.Basis.coord_apply] using ((basis _).sum_repr (A 0 t)).symm
      rw [show A 0 = _ from funext hA]
      exact Finset.univ.analyticAt_fun_sum fun S _ =>
        jointShell_smul (analyticAt_pi_iff.mp hUV S) analyticAt_const
    | succ k ih =>
      have h := jointShell_shellWeight Q c w.L k (ih (Nat.le_of_succ_le hk))
        (z := fun _ => z k) analyticAt_const (hField k (Nat.le_of_succ_le hk))
        (fun q => hDen k (Nat.le_of_succ_le hk) _ (Q.irCutoff_mem c k q))
      let G (t : Fin m → ℂ) := integrate (Q.shellCovariance c w.L k (z k)) (U k t)
      have hG : AnalyticAt ℂ G 0 := h
      have hn := (jointShell_smul ((jointShell_read hG scalarPart).inv
        (hVac k (Nat.lt_of_succ_le hk))) hG).sub
        (analyticAt_const (v := (1 : Alg (irDim c w.L))))
      change AnalyticAt ℂ (fun t => logNormalized (G t)) 0
      unfold logNormalized
      exact Finset.analyticAt_fun_sum _ fun n _ =>
        jointShell_smul analyticAt_const (hn.fun_pow (n+1))
  have hU : AnalyticAt ℂ (U j) 0 :=
    jointShell_prepare Q c w.L (hRun j le_rfl)
      (z := fun _ => z j) analyticAt_const (hField j le_rfl)
  exact analyticAt_pi_iff.mpr fun S => jointShell_read hU ((basis _).coord S)

/-- The ordinary cap and marked input jet prices bound the mixed derivative
of the actual signed scalar shell at a prescribed prefix. The bound is a
finite partition sum in the common marked prices, with no period factor. -/
theorem packet9SignedShell_mixedDerivative_le_of_ordinaryCap_and_markedJets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        {m : ℕ} (hm : 0 < m) (F : Fourier m) (z : ℕ → ℂ)
        (L : ℝ) (hL : 0 < L) (N : ℕ) (H κ t : ℝ) (M : ℕ → ℝ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let w : Window := ⟨D, L, hL, N⟩
      let input a := gmt20NativeShellInput Q c L (z j)
        (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F j L a)
      let U (a : Fin m → ℂ) : PreparedCoords w := fun S => (basis _).coord S (input a)
      let v (a : Fin m) := Pi.single a (1 : ℂ)
      (∀ k ≤ j, ‖z k‖ ≤ 1 / 2) → 1 ≤ stagedScale j * L →
      20 * Real.sqrt stagedWordConst ≤ H → 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H →
      0 ≤ κ → 0 ≤ t → t ≤ t₀ →
      stagedOrdinaryNuExt w H κ j (U 0) ≤ ENNReal.ofReal t →
      AnalyticAt ℂ (fun (a : Fin m → ℂ) S => (basis _).coord S
        (gmt20SignedUVPotential Q packet7C3UVProfile c packet7Gaussian g F L a)) 0 →
      (∀ k < j, scalarPart (integrate (Q.shellCovariance c L k (z k))
        (gmt20NativeShellInput Q c L (z k)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g z F k L 0))) ≠ 0) →
      (∀ (p : OrderedFinpartition m) (a : Fin p.length),
        let Y := iteratedFDeriv ℂ (p.partSize a) U 0 (v ∘ p.emb a)
        Y ∈ PreparedTame w ∧ stagedSeminormOf w H j Y ≤ M (p.partSize a)) →
      ‖gmt20MixedDerivative (gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian
        g z F j L)‖ ≤
        ∑ p : OrderedFinpartition m, (2^(p.length+1) * (p.length : ℝ)^p.length) *
          ∏ a, M (p.partSize a) := by
  classical
  obtain ⟨t₀, ht₀, hRoot⟩ := stagedSignedScalarRoot_bound_of_ordinaryCap P
  refine ⟨t₀, ht₀, ?_⟩
  intro i g j m hm F z L hL N H κ t M D Q c w input U v hz hSide hH hH' hκ ht htSmall hCap hUV hVac hMark
  have hU := preparedSignedPrefix_analyticAt w g F z j hUV hz hVac
  let R := stagedSignedScalarRoot w j (z j) (U 0)
  have hScalar : R ∘ U = gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g z F j L := by
    funext a
    have hRead (a' : Fin m → ℂ) : packet9ShellOfCoordinates (U a') = input a' :=
      ofCoordinates_coord (input a')
    change Complex.log (scalarPart (integrate (stagedShellCov w j (z j))
      (packet9ShellOfCoordinates (U a))) / scalarPart (integrate (stagedShellCov w j (z j))
        (packet9ShellOfCoordinates (U 0)))) - U a ∅ = _
    rw [hRead a, hRead 0]
    rfl
  have hX := preparedTame_of_stagedOrdinaryNuExt_lt_top w H κ j (U 0) (hCap.trans_lt ENNReal.ofReal_lt_top)
  have hRootB := hRoot i (z j) j L hL N (hz j le_rfl) hSide H κ t hH hH' hκ ht htSmall (U 0) hX hCap
  rw [← hScalar, gmt20MixedDerivative, iteratedFDeriv_comp_apply_sum
    (hRootB.1.contDiffAt.of_le le_top) (hU.contDiffAt.of_le le_top)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (hRootB.2 p.length (p.length_pos hm) _ (fun a => (hMark p a).1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.prod_le_prod₀ (fun a _ => apply_nonneg _ _) (fun a _ => (hMark p a).2)

/-- A uniform ordinary cap and localized marked-jet estimates on a common
complex ratio ball give its guarded tested scalar bound. The test bound is
chosen from the jet prices before the period is quantified. -/
theorem packet9SignedShellUniformRatioBall_of_physicalBall_prefixCap_and_markedJets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t : ℝ, 0 < t ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) {m : ℕ} (hm : 0 < m)
        (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
        (H κ δ : ℝ) {r : ℝ} {σ : ℝ≥0} (M : ℕ → ℝ),
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let c := packet7InitialRadius D
      let z₀ (k : Fin (j + 1)) := nativeStepRatio D (g : ℂ) k
      let extend (z : Fin (j + 1) → ℂ) (k : ℕ) := z ⟨min k j, by omega⟩
      let U (L : ℝ) (hL : 0 < L) (z : Fin (j + 1) → ℂ) (k : ℕ) (a : Fin m → ℂ) :
          PreparedCoords ⟨D, L, hL, 0⟩ := fun S => (basis _).coord S
        (gmt20NativeShellInput Q c L (extend z k)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (extend z) F k L a))
      0 < δ → (∀ k, ‖z₀ k‖ + δ ≤ 1 / 2) →
      20 * Real.sqrt stagedWordConst ≤ H → 16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H →
      0 ≤ κ →
      (∀ {L : ℝ}, 0 < L → 1 ≤ (c / 2) * L → ∀ {n : ℕ}
        (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ) →
      ‖(g : ℂ)‖₊ < σ → Packet9FourierSupportedIn r J →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ δ, ∀ k ≤ j,
        stagedOrdinaryNuExt ⟨D, L, hL, 0⟩ H κ k (U L hL z k 0) ≤ ENNReal.ofReal t) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ ball z₀ δ,
        ∀ (p : OrderedFinpartition m) (a : Fin p.length),
          let w : Window := ⟨D, L, hL, 0⟩
          let v (d : Fin m) := Pi.single d (1 : ℂ)
          let Y := iteratedFDeriv ℂ (p.partSize a) (U L hL z j) 0 (v ∘ p.emb a)
          Y ∈ PreparedTame w ∧ stagedSeminormOf w H j Y ≤ M (p.partSize a)) →
      Packet9SignedShellUniformRatioBall D g J j δ
        (∑ p : OrderedFinpartition m, (2^(p.length+1) * (p.length : ℝ)^p.length) *
          ∏ a, M (p.partSize a)) := by
  obtain ⟨Γ, t₁, _, hΓ, ht₁, hVacAt⟩ := packet9SignedShell_vacuum_ne_zero_atRatio_of_ordinaryCap P
  obtain ⟨Γ', t₂, _, hΓ', ht₂, hAssemble⟩ :=
    packet9SignedShellUniformRatioBall_of_physicalBall_prefixCap_and_testedBound P
  obtain ⟨t₃, ht₃, hTest⟩ := packet9SignedShell_mixedDerivative_le_of_ordinaryCap_and_markedJets P
  let t := min (min t₁ t₂) t₃
  refine ⟨t, lt_min (lt_min ht₁ ht₂) ht₃, ?_⟩
  intro i g m hm J j H κ δ r σ M D Q F c z₀ extend U hδ hCenter hH hH' hκ hUV hg hJ hCap hMarked
  have hHΓ := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ) (by norm_num : 0 ≤ (16 : ℝ))).trans hH'
  have hHΓ' := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ') (by norm_num : 0 ≤ (16 : ℝ))).trans hH'
  have ht₁' : t ≤ t₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ht₂' : t ≤ t₂ := (min_le_left _ _).trans (min_le_right _ _)
  have ht₃' : t ≤ t₃ := min_le_right _ _
  refine hAssemble i g J j H κ δ _ hδ hCenter hHΓ' hκ hUV hg hJ (hCap.mono ?_) ?_
  · intro L hL' hL z hz k hk
    exact (hL' hL z hz k hk).trans (ENNReal.ofReal_le_ofReal ht₂')
  have hSide := ((tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
    tendsto_id).eventually_ge_atTop 1
  have hStage := ((tendsto_const_mul_atTop_of_pos (stagedScale_pos j)).mpr
    tendsto_id).eventually_ge_atTop 1
  filter_upwards [hCap, hMarked, hSide, hStage, eventually_gt_atTop (0 : ℝ)]
    with L hCapL hMarkedL hSideL hStageL hL
  have hFacts := packet9UV_supportedBallFacts D hL hJ
    (fun {n} w p => hUV hL hSideL w p) (packet9InitialDensity D g) (g : ℂ) hg
  intro z hz
  have hRatios (k : Fin (j+1)) : ‖z k‖ ≤ 1/2 := by
    have hk := (norm_le_pi_norm (z - z₀) k).trans_lt (by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    change ‖z k - z₀ k‖ < δ at hk
    have hNorm := norm_add_le (z k - z₀ k) (z₀ k)
    rw [sub_add_cancel] at hNorm
    linarith [hCenter k]
  have hVac (k : ℕ) (hk : k < j) :
      scalarPart (integrate (Q.shellCovariance c L k (extend z k))
        (gmt20NativeShellInput Q c L (extend z k)
          (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g (extend z) F k L 0))) ≠ 0 := by
    let w : Window := ⟨D, L, hL, 0⟩
    have hBound := hCapL hL z hz k hk.le
    have hT := preparedTame_of_stagedOrdinaryNuExt_lt_top w H κ k _ (hBound.trans_lt ENNReal.ofReal_lt_top)
    have hScale : stagedScale j ≤ stagedScale k := by
      unfold stagedScale
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk.le)
    have h := hVacAt i L hL 0 k (extend z k) (hRatios _)
      (hStageL.trans (mul_le_mul_of_nonneg_right hScale hL.le)) H κ hHΓ hκ
      (U L hL z k 0) hT (hBound.trans (ENNReal.ofReal_le_ofReal ht₁'))
    rwa [show packet9ShellOfCoordinates (U L hL z k 0) = _ from ofCoordinates_coord _] at h
  exact hTest i g j hm F (extend z) L hL 0 H κ t M (fun k _ => hRatios _)
    hStageL hH hH' hκ (lt_min (lt_min ht₁ ht₂) ht₃).le ht₃' (hCapL hL z hz j le_rfl)
    (analyticAt_pi_iff.mpr hFacts.2.1) hVac (hMarkedL hL z hz)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
