-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalOrder
import all TiltedIsing.Impl.RG.FiniteWindowStagedHigherFactoring
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherPolarization
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Scalar root derivatives of the joint terminal integration -/

public section

open Filter Metric
open scoped Topology ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A small incoming action controls every positive derivative of the
joint terminal root in its own staged seminorm. -/
theorem stagedTerminalRoot_bound_of_smallSeminorm
    (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0) (g H : ℝ)
    (hH : 16 * Real.sqrt (max 1 (169 / (4 * Real.pi))) ≤ H)
    (X : PreparedCoords w) (hX : X ∈ PreparedTame w)
    (hSmall : stagedSeminormOf w H (jointStop w) X ≤ 1/8) :
    ∀ n : ℕ, 0 < n → ∀ y : Fin n → PreparedCoords w, (∀ i, y i ∈ PreparedTame w) →
      ‖iteratedFDeriv ℂ n (packet9PreparedShellRoot w g (jointStop w) X) X y‖ ≤
        (2 * 8^n * (n : ℝ)^n) * ∏ i, stagedSeminormOf w H (jointStop w) (y i) := by
  classical
  let j := jointStop w
  let C := low w j
  let ν := stagedSeminormOf w H j
  let R := packet9PreparedShellRoot w g j X
  let p (A : PreparedCoords w) (k : ℕ) :=
    scalarPart (stepLogCoefficient C (substitute (packet9ShellOfCoordinates A)) k)
  have hGeometric : Summable fun k : ℕ => (1/2 : ℝ)^(k+1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hScalarLog (A : PreparedCoords w) (hA : A ∈ PreparedTame w) (hν : ν A ≤ 1/2) :
      scalarPart (integrate C (packet9ShellOfCoordinates A)) = Complex.exp (∑' k, p A (k+1)) := by
    let U := substitute (packet9ShellOfCoordinates A)
    have hU : scalarPart U = 0 := by
      rw [scalarPart_substitute, show scalarPart (packet9ShellOfCoordinates A) =
        (basis _).coord ∅ (packet9ShellOfCoordinates A) from rfl, stagedShell_coord w]
      exact hA ∅ (Or.inl rfl)
    have hRead (k : ℕ) : firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) U) k = p A k := by
      change _ = scalarPart (stepLogCoefficient (low w (jointStop w)) U k)
      rw [vacuumLogCoefficient_eq_cumulant, ← stagedTerminalCumulantTest_diag,
        stagedTerminalCumulantTest_apply, scalarPart_phiEmbed]
    have hp : Summable fun k => ‖p A (k+1)‖ := hGeometric.of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => (stagedTerminalScalarOrder_le w hSize H hH A hA k).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) hν _)
    have hsum : Summable fun k => ‖p A k‖ := (summable_nat_add_iff 1).mp hp
    have hzero : p A 0 = 0 := by
      simp [p, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
    unfold integrate
    rw [scalarPart_partialWick_expTrunc_eq_exp_of_summable C hU (by simpa only [hRead] using hsum)]
    simp only [hRead]
    rw [← hsum.of_norm.sum_add_tsum_nat_add 1]
    simp [hzero]
  have hVac : scalarPart (integrate (packet9PreparedShellCovariance w g j)
      (packet9ShellOfCoordinates X)) ≠ 0 := by
    rw [packet9PreparedShellCovariance, if_neg (lt_irrefl (jointStop w))]
    rw [hScalarLog X hX (hSmall.trans (by norm_num))]
    exact Complex.exp_ne_zero _
  have hSmooth : ContDiffAt ℂ ⊤ R X := (preparedRoot_analytic w g j X hVac).contDiffAt
  intro n hn y hy
  let S : Submodule ℂ (PreparedCoords w) :=
    { carrier := PreparedTame w
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb U hU => by
        change a U + b U = 0
        rw [ha U hU, hb U hU, add_zero]
      smul_mem' := fun z a ha U hU => by
        change z * a U = 0
        rw [ha U hU, mul_zero] }
  let emb : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  let ν' : Seminorm ℂ (Unit → ℂ) :=
    (normSeminorm ℂ ℂ).comp (LinearMap.proj () : (Unit → ℂ) →ₗ[ℂ] ℂ)
  let D := emb.compContinuousMultilinearMap (iteratedFDeriv ℂ n R X)
  let K : ℝ := (n.factorial : ℝ) * 2 * 8^n
  have hK : 0 ≤ K := by unfold K; positivity
  have hNorm (v : Fin n → PreparedCoords w) : ν' (D v) = ‖iteratedFDeriv ℂ n R X v‖ := rfl
  have hSym (v : Fin n → PreparedCoords w) (σ : Equiv.Perm (Fin n)) : D (v ∘ σ) = D v :=
    congrArg emb (hSmooth.iteratedFDeriv_comp_perm v σ)
  refine (hNorm y).symm.le.trans ((stagedSeminorm_multilinear_le_of_diagonal S ν ν' n D hSym hK ?_
    y hy).trans_eq ?_)
  · intro Y hY
    rw [hNorm]
    let A (z : ℂ) := X + z • Y
    have hA (z : ℂ) : A z ∈ PreparedTame w := S.add_mem hX (S.smul_mem z hY)
    have hPath : iteratedDeriv n (fun z : ℂ => R (A z)) 0 =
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
    rw [← hPath]
    let Q (z : ℂ) := ∑' k, p (A z) (k+1)
    have hCauchy (a : ℝ) (ha : ν Y < a) :
        ‖iteratedDeriv n (fun z : ℂ => R (A z)) 0‖ ≤ K * a^n := by
      have ha₀ : 0 < a := (apply_nonneg ν Y).trans_lt ha
      let ρ := (8*a)⁻¹
      have hρ : 0 < ρ := by unfold ρ; positivity
      let U := ball (0 : ℂ) (2*ρ)
      have hν (z : ℂ) (hz : z ∈ U) : ν (A z) ≤ 1/2 := by
        have hz' : ‖z‖ < 2*ρ := by simpa only [U, mem_ball, dist_zero_right] using hz
        have hza : ‖z‖ * a ≤ 1/4 := by
          calc _ ≤ (2*ρ)*a := mul_le_mul_of_nonneg_right hz'.le ha₀.le
            _ = _ := by unfold ρ; field_simp; ring
        calc
          _ ≤ ν X + ‖z‖ * ν Y := by simpa only [A, map_smul_eq_mul] using map_add_le_add ν X (z • Y)
          _ ≤ 1/8 + 1/4 := add_le_add hSmall ((mul_le_mul_of_nonneg_left ha.le (norm_nonneg _)).trans hza)
          _ ≤ _ := by norm_num
      have hBound (k : ℕ) (z : ℂ) (hz : z ∈ U) : ‖p (A z) (k+1)‖ ≤ (1/2 : ℝ)^(k+1) :=
        (stagedTerminalScalarOrder_le w hSize H hH (A z) (hA z) k).trans
          (pow_le_pow_left₀ (apply_nonneg _ _) (hν z hz) _)
      have hDiff (k : ℕ) : Differentiable ℂ (fun z => p (A z) (k+1)) := by
        have hcoeff : (fun z => p (A z) (k+1)) =
            fun z => stagedTerminalCumulantTest w (k+1) (fun _ => A z) :=
          funext fun z => (stagedTerminalCumulantTest_diag w (k+1) (A z)).symm
        rw [hcoeff]
        let M : ContinuousMultilinearMap ℂ (fun _ : Fin (k+1) => PreparedCoords w) ℂ :=
          ⟨stagedTerminalCumulantTest w (k+1), multilinear_continuous_pi _⟩
        have hpath : Differentiable ℂ (fun z : ℂ => fun _ : Fin (k+1) => A z) := fun z =>
          differentiableAt_pi.mpr fun _ => (differentiableAt_id.smul_const Y).const_add X
        exact fun z => (M.hasFDerivAt _).differentiableAt.comp z (hpath z)
      have hQ : DifferentiableOn ℂ Q U :=
        Complex.differentiableOn_tsum_of_summable_norm hGeometric (fun k => (hDiff k).differentiableOn)
          isOpen_ball hBound
      have hQBound (z : ℂ) (hz : z ∈ U) : ‖Q z‖ ≤ 1 := by
        have hp := hGeometric.of_nonneg_of_le (fun k => norm_nonneg (p (A z) (k+1)))
          (fun k => hBound k z hz)
        refine (norm_tsum_le_tsum_norm hp).trans ((hp.tsum_le_tsum (fun k => hBound k z hz) hGeometric).trans_eq ?_)
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
        norm_num
      have h0 : (0 : ℂ) ∈ U := mem_ball_self (by positivity)
      have hEq : Set.EqOn (fun z => R (A z)) (fun z => Q z - Q 0) U := by
        intro z hz
        have hIm : |(Q z - Q 0).im| < Real.pi := by
          have h := (Complex.abs_im_le_norm (Q z - Q 0)).trans (norm_sub_le _ _)
          linarith [hQBound z hz, hQBound 0 h0, Real.pi_gt_three]
        have hIm' := abs_lt.mp hIm
        have hBase : scalarPart (integrate C (packet9ShellOfCoordinates X)) = Complex.exp (Q 0) := by
          have h := hScalarLog (A 0) (hA 0) (hν 0 h0)
          change scalarPart (integrate C (packet9ShellOfCoordinates (A 0))) =
            Complex.exp (Q 0) at h
          have hA0 : A 0 = X := by simp [A]
          rwa [hA0] at h
        change Complex.log (scalarPart (integrate (packet9PreparedShellCovariance w g j)
          (packet9ShellOfCoordinates (A z))) / scalarPart (integrate (packet9PreparedShellCovariance w g j)
          (packet9ShellOfCoordinates X))) - (if j < jointStop w then scalarPart
          (packet9ShellOfCoordinates (A z)) else 0) = _
        simp only [packet9PreparedShellCovariance, j, lt_irrefl, if_false, sub_zero]
        rw [hScalarLog (A z) (hA z) (hν z hz), hBase, ← Complex.exp_sub,
          Complex.log_exp hIm'.1 hIm'.2.le]
      have hDiffR : DifferentiableOn ℂ (fun z => R (A z)) U :=
        (hQ.sub (differentiableOn_const (Q 0))).congr hEq
      have hBall : closedBall (0 : ℂ) ρ ⊆ U := closedBall_subset_ball (by linarith)
      have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
        (hDiffR.diffContOnCl_ball hBall) (C := 2) (fun z hz => by
          have hz' := hBall (sphere_subset_closedBall hz)
          have he : R (A z) = Q z - Q 0 := hEq hz'
          rw [he]
          exact (norm_sub_le _ _).trans (by linarith [hQBound z hz', hQBound 0 h0]))
      refine hC.trans_eq ?_
      unfold K ρ
      rw [inv_pow, div_inv_eq_mul, mul_pow]
      ring
    have hlim : Tendsto (fun a : ℝ => K * a^n) (𝓝[Set.Ioi (ν Y)] (ν Y)) (𝓝 (K * (ν Y)^n)) :=
      (continuous_const.mul (continuous_id.pow n)).continuousAt.continuousWithinAt
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun a ha => hCauchy a ha)
  · congr 1
    unfold K
    field_simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
