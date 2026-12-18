-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # Local convergence of the lifted torus reference densities to the planar ones

On the set of configurations in which all sites lie
within torus distance `L/8` of the fixed argument, which lifts isometrically to the
plane, the periodized factors differ from `F` by at most `C_N e^{-c√L}`. Here the
torus side runs through `L_k = k + 1` (`referencePlanar_side`), and the cutoff data
`(M, h, n)` and the coupling, field and source orders are fixed.

* `referencePlanar_theta_tendsto`, `referencePlanar_gaussianTorusPotential_tendsto`:
 the periodized Gaussian converges pointwise to the planar Gaussian.
* `referencePlanar_spatialBand_tendsto`: the torus band converges pointwise to the
 planar band (from `referenceTorus_finiteShell_sub_planar_bound`).
* `referenceUV_gaussianMarkedTreeCoefficient_continuous`,
 `ReferenceUVSelectedCoefficient.bandLogDensity_tendsto`: the finite Gaussian
 logarithm is a continuous function of the covariance matrix, so it converges when
 the band converges pointwise.
* `referencePlanar_liftedTorusDensity`: the torus selected density, potential times
 logarithm, on central-square configurations, extended by `0`.
 `referencePlanar_liftedTorusDensity_tendsto`: it converges at every configuration
 to the planar selected density `referencePlanar_bareSelectedDensity`.
-/

public section

open MeasureTheory Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- The torus sides `L_k = k + 1` along which the plane is reached. -/
@[expose] noncomputable def referencePlanar_side (k : ℕ) : ℝ := (k : ℝ) + 1

theorem referencePlanar_side_pos (k : ℕ) : 0 < referencePlanar_side k := by
  unfold referencePlanar_side; positivity

theorem referencePlanar_one_le_side (k : ℕ) : 1 ≤ referencePlanar_side k := by
  unfold referencePlanar_side; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem referencePlanar_side_tendsto : Tendsto referencePlanar_side atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- `e^{-(u+La)²} → 0` as `L → ∞` for every nonzero integer `a`. -/
private theorem gauss0_shift_tendsto_zero (u : ℝ) {a : ℤ} (ha : a ≠ 0) :
    Tendsto (fun L : ℝ => referenceUV_gauss0 (u + L * a)) atTop (𝓝 0) := by
  have habs : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith [sq_abs (a : ℝ)]
  have hbd (L : ℝ) :
      referenceUV_gauss0 (u + L * a) ≤ Real.exp (u ^ 2) * Real.exp (-(L ^ 2 / 2)) := by
    unfold referenceUV_gauss0
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : L ^ 2 ≤ (L * a) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg L]
    nlinarith [sq_nonneg (u + 2 * (L * a)), sq_nonneg (2 * u + L * a)]
  have hlim : Tendsto (fun L : ℝ => Real.exp (u ^ 2) * Real.exp (-(L ^ 2 / 2))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (two_ne_zero)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa using h.const_mul (Real.exp (u ^ 2))
  refine squeeze_zero (fun L => ?_) hbd hlim
  unfold referenceUV_gauss0; positivity

/-- **The theta function tends to the Gaussian**: `θ_L(u) → e^{-u²}` as `L → ∞`
(Tannery's theorem, with the domination `e^{-(u+La)²} ≤ e^{u²/2} e^{-a²/4}`). -/
theorem referencePlanar_theta_tendsto (u : ℝ) :
    Tendsto (fun L => referenceUV_theta L u) atTop (𝓝 (referenceUV_gauss0 u)) := by
  have hsum : Summable fun a : ℤ => Real.exp (u ^ 2 / 2) * Real.exp (-(1 / 4) * (a : ℝ) ^ 2) :=
    (referenceUV_summable_int_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mul_left _
  have hpt (a : ℤ) : Tendsto (fun L : ℝ => referenceUV_gauss0 (u + L * a)) atTop
      (𝓝 (if a = 0 then referenceUV_gauss0 u else 0)) := by
    split_ifs with ha
    · subst ha; simp
    · exact gauss0_shift_tendsto_zero u ha
  have hbd : ∀ᶠ L : ℝ in atTop, ∀ a : ℤ,
      ‖referenceUV_gauss0 (u + L * a)‖ ≤
        Real.exp (u ^ 2 / 2) * Real.exp (-(1 / 4) * (a : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL a
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold referenceUV_gauss0; positivity)]
    refine le_trans ?_ (referenceUV_exp_shift_le hL u a)
    unfold referenceUV_gauss0
    rw [Real.exp_le_exp]
    nlinarith [sq_nonneg (u + L * a)]
  have h := tendsto_tsum_of_dominated_convergence hsum hpt hbd
  rw [tsum_ite_eq] at h
  exact h

/-- **The periodized Gaussian potential tends to the planar Gaussian** at every point. -/
theorem referencePlanar_gaussianTorusPotential_tendsto (y : ℝ × ℝ) :
    Tendsto (fun L => referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L y))
      atTop (𝓝 (referencePlanar_gaussianPotential y)) := by
  simp_rw [referenceUV_gaussianTorusPotential_toSquareTorus]
  have h := ((referencePlanar_theta_tendsto y.1).const_mul Real.pi⁻¹).mul
    (referencePlanar_theta_tendsto y.2)
  have hc := (Complex.continuous_ofReal.tendsto _).comp h
  have hv : referencePlanar_gaussianPotential y =
      ((Real.pi⁻¹ * referenceUV_gauss0 y.1 * referenceUV_gauss0 y.2 : ℝ) : ℂ) := by
    unfold referencePlanar_gaussianPotential referenceUV_gauss0
    rw [mul_assoc, ← Real.exp_add, neg_add]
  rw [hv]
  exact hc

/-- **The torus band tends to the planar band** at every displacement, at fixed
cutoff data with `h + n ≤ M`. -/
theorem referencePlanar_spatialBand_tendsto (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (ω : Bool) (d : ℝ × ℝ) :
    Tendsto (fun k => referenceUV_spatialBand (referencePlanar_side k)
      (referencePlanar_side_pos k) M h n ω d) atTop (𝓝 (referencePlanar_spatialBand h n ω d)) := by
  let s : ℝ := (2 : ℝ) ^ (h + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C, c, hC, hc, hbound⟩ := referenceTorus_finiteShell_sub_planar_bound s hs
  unfold referenceUV_spatialBand referencePlanar_spatialBand
  refine tendsto_finsetSum _ fun j hj => ?_
  have hj' : (j : ℤ) < n := by exact_mod_cast Finset.mem_range.mp hj
  set e : ℤ := h + 1 + (j : ℤ) with he
  have he0 : s ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ one_le_two (by omega)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k => C * (2 : ℝ) ^ e *
      Real.exp (-c * Real.sqrt ((2 : ℝ) ^ e * referencePlanar_side k))) atTop (𝓝 0) := by
    have hs : Tendsto (fun k => Real.sqrt ((2 : ℝ) ^ e * referencePlanar_side k)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (referencePlanar_side_tendsto.const_mul_atTop (by positivity))
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop hc)
    have h2 := h1.const_mul (C * (2 : ℝ) ^ e)
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, neg_mul]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ k in atTop, 4 * ‖d‖ ≤ referencePlanar_side k :=
    referencePlanar_side_tendsto.eventually_ge_atTop _
  filter_upwards [hev] with k hk
  refine hbound _ _ M e ω d (by omega) ?_ (by linarith)
  exact he0.trans (le_mul_of_one_le_left (by positivity) (referencePlanar_one_le_side k))

/-- The Gaussian logarithm is the marked BBF tree coefficient, for every band. -/
theorem ReferenceUVSelectedCoefficient.bandLogDensity_eq_markedTree
    {X G I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] [Nonempty V]
    (a : ReferenceUVSelectedCoefficient X G I V) (K : Bool → ℝ × ℝ → ℂ) (x : X) :
    a.bandLogDensity K x =
      gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes x)
        (referenceUV_bandOccurrenceCovariance K a.blackChirality a.whiteChirality
          (a.blackPosition x) (a.whitePosition x)) a.monomial :=
  referenceUV_gaussianPartitionSeries_log_eq_markedTree a.occurrences id id (a.retainedProbes x)
    _ a.evenWords a.monomial

/-- The marked tree coefficient is a continuous function of the covariance matrix. -/
theorem referenceUV_gaussianMarkedTreeCoefficient_continuous
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m t d : ℕ}
    (a : GaussianOccurrenceFamily V (m + m + t)) (e : Fin t → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) :
    Continuous fun C : Fin m → Fin m → ℂ =>
      gaussianMarkedTreeCoefficient a id id e (Matrix.of C) u := by
  unfold gaussianMarkedTreeCoefficient
  refine continuous_finsetSum _ fun S hS => continuous_finsetSum _ fun H _ => ?_
  exact referenceUV_markedDensity_continuous a e u (fun C => Matrix.of C)
    (fun i j => (continuous_apply j).comp (continuous_apply i)) S hS H

/-- **Continuity of the logarithm in the band.** If the bands converge at every
displacement, the selected logarithmic integrands converge at every configuration. -/
theorem ReferenceUVSelectedCoefficient.bandLogDensity_tendsto
    {X G I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] [Nonempty V]
    (a : ReferenceUVSelectedCoefficient X G I V) {ι : Type*} {l : Filter ι}
    (K : ι → Bool → ℝ × ℝ → ℂ) (K₀ : Bool → ℝ × ℝ → ℂ) (x : X)
    (hK : ∀ ω d, Tendsto (fun i => K i ω d) l (𝓝 (K₀ ω d))) :
    Tendsto (fun i => a.bandLogDensity (K i) x) l (𝓝 (a.bandLogDensity K₀ x)) := by
  simp_rw [ReferenceUVSelectedCoefficient.bandLogDensity_eq_markedTree]
  have hc := (referenceUV_gaussianMarkedTreeCoefficient_continuous a.occurrences
    (a.retainedProbes x) a.monomial).tendsto
    (fun i j => referenceUV_bandOccurrenceCovariance K₀ a.blackChirality a.whiteChirality
      (a.blackPosition x) (a.whitePosition x) i j)
  refine hc.comp (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
  simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · exact (hK _ _).neg
  · exact tendsto_const_nhds

/-- The configurations whose non-anchor sites lie in the central square of side `L`. -/
@[expose] def referencePlanar_centralConfigs {r q : ℕ} (L : ℝ) (anchor : Fin (2*r+q)) :
    Set (ReferenceUVBarePositions r q) :=
  Set.univ.pi fun i => if i = anchor then Set.univ else Metric.closedBall (0 : ℝ × ℝ) (L / 2)

/-- **The lifted torus selected density**: the periodized Gaussian potential times the
Gaussian logarithm of the torus band, on central-square configurations, and `0`
elsewhere. Its pushforward is the torus selected coefficient
(`referencePlanar_anchoredLog_eq_lifted`). -/
@[expose] noncomputable def referencePlanar_liftedTorusDensity {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) : ReferenceUVBarePositions r q → ℂ :=
  (referencePlanar_centralConfigs L (referenceUV_bareOutputSite s j)).indicator fun x =>
    referencePlanar_barePotential
        (fun y => referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L y)) x *
      (referencePlanar_bareSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n) x

/-- **Pointwise convergence of the lifted torus densities** to the planar selected
density, at every configuration, along `L_k = k + 1`. -/
theorem referencePlanar_liftedTorusDensity_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    Tendsto (fun k => referencePlanar_liftedTorusDensity (referencePlanar_side k)
      (referencePlanar_side_pos k) M h n χ s j x) atTop
      (𝓝 (referencePlanar_bareSelectedDensity χ s j h n x)) := by
  have hin : ∀ᶠ k in atTop,
      x ∈ referencePlanar_centralConfigs (referencePlanar_side k)
        (referenceUV_bareOutputSite s j) := by
    have hfin : ∀ i, ∀ᶠ k in atTop, ‖x i‖ ≤ referencePlanar_side k / 2 := fun i =>
      (referencePlanar_side_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop
        _
    filter_upwards [eventually_all.mpr hfin] with k hk
    intro i _
    dsimp only
    split_ifs
    · exact Set.mem_univ _
    · exact mem_closedBall_zero_iff.mpr (hk i)
  have hpot : Tendsto (fun k => referencePlanar_barePotential
      (fun y => referenceUV_gaussianTorusPotential (referencePlanar_side k)
        (referenceUV_toSquareTorus (referencePlanar_side k) y)) x) atTop
      (𝓝 (referencePlanar_barePotential referencePlanar_gaussianPotential x)) := by
    unfold referencePlanar_barePotential
    exact tendsto_finsetProd _ fun i _ =>
      (referencePlanar_gaussianTorusPotential_tendsto _).comp referencePlanar_side_tendsto
  have hlog := (referencePlanar_bareSelection χ s j).bandLogDensity_tendsto
    (fun k => referenceUV_spatialBand (referencePlanar_side k) (referencePlanar_side_pos k) M h n)
    (referencePlanar_spatialBand h n) x
    (fun ω d => referencePlanar_spatialBand_tendsto M h n hM ω d)
  refine (hpot.mul hlog).congr' ?_
  filter_upwards [hin] with k hk
  unfold referencePlanar_liftedTorusDensity
  rw [Set.indicator_of_mem hk]

end TiltedIsing.Impl.RG
