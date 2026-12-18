-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioInputCost
import all TiltedIsing.Impl.RG.SelectedFiniteWindowJointShellAnalytic
import all TiltedIsing.Impl.Reference.C3QuarticFiniteHolomorphy
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Holomorphic control in the ordinary presentation cost -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem seminorm_sub_le_of_differentiableOn_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (p : Seminorm ℂ F) {f : E → F} {x y : E} {δ B : ℝ}
    (hf : DifferentiableOn ℂ f (ball x δ)) (hy : y ∈ ball x δ)
    (hB : ∀ z ∈ ball x δ, p (f z) ≤ B) :
    p (f y - f x) ≤ (2 * B / δ) * dist y x := by
  have hδ : 0 < δ := nonempty_ball.mp ⟨y, hy⟩
  have hx : x ∈ ball x δ := mem_ball_self hδ
  have hB₀ : 0 ≤ B := (apply_nonneg p (f x)).trans (hB x hx)
  let a := f y - f x
  by_cases ha : a = 0
  · change p a ≤ _
    rw [ha, map_zero]
    positivity
  let S := ℂ ∙ a
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ F a ha
  let ℓ : Module.Dual ℂ S := (p a : ℂ) • e.symm.toLinearMap
  have hℓ (u : S) : ‖ℓ u‖ ≤ p u := by
    have he : e.symm u • a = (u : F) := LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul ℂ F a ha u
    rw [← he, map_smul_eq_mul]
    simp only [ℓ, LinearMap.smul_apply, LinearEquiv.coe_coe, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (apply_nonneg p a)]
    rw [mul_comm]
  obtain ⟨g, hg, hdom⟩ := Module.Dual.exists_extension_of_le_seminorm S ℓ hℓ
  let G := g.toContinuousLinearMap
  have haG : G a = (p a : ℂ) := by
    have h := hg (e 1)
    change g ((e 1 : S) : F) = ℓ (e 1) at h
    have hh : ((e 1 : S) : F) = a := by simp [e]
    rw [hh] at h
    change g a = (p a : ℂ)
    simpa only [ℓ, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one] using h
  have hMaps : Set.MapsTo (G ∘ f) (ball x δ) (closedBall (G (f x)) (2 * B)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    change ‖G (f z) - G (f x)‖ ≤ 2 * B
    rw [← map_sub]
    exact (hdom _).trans ((map_sub_le_add p _ _).trans
      (by simpa only [two_mul] using add_le_add (hB z hz) (hB x hx)))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (G.differentiable.differentiableOn.comp hf (Set.mapsTo_univ _ _)) hMaps hy
  rw [dist_eq_norm] at h
  change ‖G (f y) - G (f x)‖ ≤ _ at h
  rw [← map_sub, haG, Complex.norm_real,
    Real.norm_of_nonneg (apply_nonneg p a)] at h
  exact h

/-- A holomorphic family bounded in the ordinary presentation cost is
Lipschitz from the center on the given ball, with a constant controlled by
its radius and the bound. The coordinate dimension does not enter the constant. -/
theorem stagedOrdinaryNuExt_sub_le_of_differentiableOn_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Window) (H κ : ℝ) (j : ℕ) {f : E → PreparedCoords w} {x y : E} {δ B : ℝ}
    (hf : DifferentiableOn ℂ f (ball x δ)) (hy : y ∈ ball x δ) (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ ball x δ, stagedOrdinaryNuExt w H κ j (f z) ≤ ENNReal.ofReal B) :
    stagedOrdinaryNuExt w H κ j (f y - f x) ≤
      ENNReal.ofReal ((2 * B / δ) * dist y x) := by
  let cost := stagedOrdinaryNuExt w H κ j
  have hZero : cost 0 = 0 := by
    refine le_antisymm ?_ bot_le
    exact (stagedOrdinaryNuExt_le w H κ j [] (by simp [stagedOrdinaryListValue])).trans (le_refl 0)
  have hSmul (z : ℂ) (u : PreparedCoords w) : cost (z • u) ≤ ‖z‖ₑ * cost u := by
    by_cases hz : z = 0
    · simp [hz, hZero]
    · exact stagedOrdinaryNuExt_smul_le w H κ j z hz u
  let S : Submodule ℂ (PreparedCoords w) :=
    { carrier := {u | cost u < ⊤}
      zero_mem' := hZero.trans_lt (by simp)
      add_mem' := fun {u v} hu hv =>
        (stagedOrdinaryNuExt_add_le w H κ j u v).trans_lt (ENNReal.add_lt_top.mpr ⟨hu, hv⟩)
      smul_mem' := fun z u hu => (hSmul z u).trans_lt (ENNReal.mul_lt_top enorm_lt_top hu) }
  let p : Seminorm ℂ S := Seminorm.ofSMulLE (fun u => (cost u.val).toReal)
    (by simp [hZero]) (fun u v => by
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.property.ne, v.property.ne⟩)
        (stagedOrdinaryNuExt_add_le w H κ j u v)).trans_eq
          (ENNReal.toReal_add u.property.ne v.property.ne))
    (fun z u => by
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_lt_top.ne u.property.ne) (hSmul z u)).trans_eq
        (by rw [ENNReal.toReal_mul, toReal_enorm]))
  have hfS (z : E) (hz : z ∈ ball x δ) : f z ∈ S :=
    (hB z hz).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨Q, hQ⟩ := S.exists_isCompl
  let P := (S.projectionOnto Q hQ).toContinuousLinearMap
  have hP (z : E) (hz : z ∈ ball x δ) : P (f z) = ⟨f z, hfS z hz⟩ := by
    exact Submodule.projectionOnto_apply_of_mem_left hQ (hfS z hz)
  have hpB (z : E) (hz : z ∈ ball x δ) : p (P (f z)) ≤ B := by
    rw [hP z hz]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB z hz)).trans_eq
      (ENNReal.toReal_ofReal hB₀)
  have h := seminorm_sub_le_of_differentiableOn_ball p
    (P.differentiable.differentiableOn.comp hf (Set.mapsTo_univ _ _)) hy hpB
  have hx : x ∈ ball x δ := mem_ball_self (nonempty_ball.mp ⟨y, hy⟩)
  rw [show (P ∘ f) y = P (f y) from rfl, show (P ∘ f) x = P (f x) from rfl,
    hP y hy, hP x hx] at h
  have hFin : cost (f y - f x) < ⊤ := S.sub_mem (hfS y hy) (hfS x hx)
  exact (ENNReal.ofReal_toReal hFin.ne).symm.trans_le (ENNReal.ofReal_le_ofReal h)

/-- A finite-period ordinary cap at the cutoff-limit ratios propagates to
a period-independent ball about the native ratios. The proof uses an
absolute ordinary bound on a larger ball and convergence of the cutoff-limit ratios. -/
theorem packet9OrdinaryCap_on_ratioBall_of_absoluteBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : AdaptedInfraredCutoffData) (H κ : ℝ) (j : ℕ)
    (f : ∀ (L : ℝ) (hL : 0 < L), E → PreparedCoords ⟨D,L,hL,0⟩)
    {x : E} {δ B t : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (ht : 0 < t)
    (q : ℝ → E) (hq : Tendsto q atTop (𝓝 x))
    (hAbsolute : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      DifferentiableOn ℂ (f L hL) (ball x δ) ∧
      ∀ z ∈ ball x δ, stagedOrdinaryNuExt ⟨D,L,hL,0⟩ H κ j (f L hL z) ≤ ENNReal.ofReal B)
    (hSmall : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      stagedOrdinaryNuExt ⟨D,L,hL,0⟩ H κ j (f L hL (q L)) ≤ ENNReal.ofReal (t/2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∀ z ∈ ball x ε, stagedOrdinaryNuExt ⟨D,L,hL,0⟩ H κ j (f L hL z) ≤ ENNReal.ofReal t := by
  let C := 2 * B / δ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let ε := min δ (t / (4 * (C + 1)))
  have hε : 0 < ε := lt_min hδ (div_pos ht (by positivity))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεC : C * ε ≤ t / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp
      (min_le_right δ (t / (4 * (C + 1))))
    change ε * (4 * (C + 1)) ≤ t at h
    nlinarith [hε.le]
  refine ⟨ε, hε, hεδ, ?_⟩
  filter_upwards [hAbsolute, hSmall, hq.eventually_mem (ball_mem_nhds _ hε)]
    with L hLAbs hLsmall hqL hL z hz
  let w : Window := ⟨D,L,hL,0⟩
  let U := f L hL
  let cost := stagedOrdinaryNuExt w H κ j
  obtain ⟨hDiff, hBound⟩ := hLAbs hL
  have hNear (y : E) (hy : y ∈ ball x ε) : cost (U y - U x) ≤ ENNReal.ofReal (t / 4) := by
    have h := stagedOrdinaryNuExt_sub_le_of_differentiableOn_ball w H κ j hDiff
      (ball_subset_ball hεδ hy) hB hBound
    exact h.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hC).trans hεC))
  have hRev : cost (U x - U (q L)) ≤ cost (U (q L) - U x) := by
    have h := stagedOrdinaryNuExt_smul_le w H κ j (-1)
      (by norm_num : (-1 : ℂ) ≠ 0) (U (q L) - U x)
    simpa only [neg_one_smul, neg_sub, enorm_neg, enorm_one, one_mul] using h
  have hSplit : U z = (U z - U x) + ((U x - U (q L)) + U (q L)) := by abel
  change cost (U z) ≤ _
  rw [hSplit]
  refine (stagedOrdinaryNuExt_add_le w H κ j _ _).trans ?_
  refine (add_le_add (hNear z hz) ((stagedOrdinaryNuExt_add_le w H κ j _ _).trans
    (add_le_add (hRev.trans (hNear _ hqL)) (hLsmall hL)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ t/4) (by positivity : 0 ≤ t/2),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ t/4) (by positivity : 0 ≤ t/4+t/2)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

attribute [local instance] finiteHolomorphyFinite finiteHolomorphyRing finiteHolomorphyAlgebra
  finiteHolomorphyAddGroup finiteHolomorphySMul

/-- At a fixed source amplitude the prepared coordinates are analytic
along a complex ratio path. The integrated vacua through the preceding
shells are the guards for the field logarithms. -/
theorem packet9SignedPrepared_analyticAt_of_ratioPath
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (a : Fin m → ℂ)
    (ζ : ℕ → E → ℂ) (x : E) (j : ℕ)
    (hζ : ∀ k ≤ j, AnalyticAt ℂ (ζ k) x) (hNorm : ∀ k ≤ j, ‖ζ k x‖ ≤ 1/2) :
    let Q := packet7C3Parameters w.D
    let c := packet7InitialRadius w.D
    let A (k : ℕ) (t : E) := gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian
      g (fun l => ζ l t) F k w.L a
    let U (k : ℕ) (t : E) := gmt20NativeShellInput Q c w.L (ζ k t) (A k t)
    (∀ k < j, scalarPart (integrate (Q.shellCovariance c w.L k (ζ k x)) (U k x)) ≠ 0) →
    AnalyticAt ℂ (fun t => (fun S => (basis _).coord S (U j t) : PreparedCoords w)) x := by
  intro Q c A U hVac
  have hDen (k : ℕ) (hk : k ≤ j) (b : ℝ) (hb : b ∈ Set.Icc 0 1) :
      1 + ζ k x * (b : ℂ) ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
    exact (mul_le_mul (hNorm k hk) hb.2 hb.1 (by norm_num)).trans_lt (by norm_num)
  have hField (k : ℕ) (hk : k ≤ j) : 1 + ζ k x ≠ 0 := by
    simpa using hDen k hk 1 (by simp)
  have hRun (k : ℕ) (hk : k ≤ j) : AnalyticAt ℂ (A k) x := by
    induction k with
    | zero =>
      change AnalyticAt ℂ (fun _ : E => gmt20SignedUVPotential Q packet7C3UVProfile c
        packet7Gaussian g F w.L a) x
      exact analyticAt_const
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have h := jointShell_shellWeight Q c w.L k (ih hk') (hζ k hk') (hField k hk')
        (fun q => hDen k hk' _ (Q.irCutoff_mem c k q))
      let G (t : E) := integrate (Q.shellCovariance c w.L k (ζ k t)) (U k t)
      have hG : AnalyticAt ℂ G x := h
      have hn := (jointShell_smul ((jointShell_read hG scalarPart).inv
        (hVac k (Nat.lt_of_succ_le hk))) hG).sub
        (analyticAt_const (v := (1 : Alg (irDim c w.L))))
      change AnalyticAt ℂ (fun t => logNormalized (G t)) x
      unfold logNormalized
      exact Finset.analyticAt_fun_sum _ fun n _ =>
        jointShell_smul analyticAt_const (hn.fun_pow (n+1))
  have hU := jointShell_prepare Q c w.L (hRun j le_rfl) (hζ j le_rfl) (hField j le_rfl)
  exact analyticAt_pi_iff.mpr fun S => jointShell_read hU ((basis _).coord S)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
