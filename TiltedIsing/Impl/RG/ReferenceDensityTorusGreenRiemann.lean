-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenSymmetry
public import TiltedIsing.Impl.RG.ReferenceDensityBubbleUV
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
# Fixed-shell half-shifted Riemann limit

For a fixed source scale, the antiperiodic torus mesh at side length `2π(n+1)` is exactly the
half-cell-shifted mesh of `ReferenceDensityShiftedRiemann`. This records the fixed-spatial-point
limit of an individual torus shell without Poisson summation.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open Bornology
open scoped BigOperators Topology Pointwise ContDiff

/-- The torus side length whose antiperiodic mesh is `1/(n+1)`. -/
noncomputable def referenceDensityShellRiemannTorusSize (n : ℕ) : ℝ :=
  2 * Real.pi * ((n + 1 : ℕ) : ℝ)

/-- The torus-size sequence is positive. -/
theorem referenceDensityShellRiemannTorusSize_pos (n : ℕ) :
    0 < referenceDensityShellRiemannTorusSize n := by
  unfold referenceDensityShellRiemannTorusSize
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hn

/-- The continuum Fourier integrand for a fixed source-scale shell at spatial lift `x`. -/
noncomputable def referenceDensityShellRiemannIntegrand
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) (z : Fin 2 → ℝ) : ℂ :=
  referenceDensityShellProfilePropagator h chirality (z 0, z 1) *
    Complex.exp (-Complex.I *
      (((z 0 * x.1 + z 1 * x.2 : ℝ) : ℂ)))

/-- A bounded Riemann region containing the support of every fixed-scale shell integrand. -/
noncomputable def referenceDensityShellRiemannBox (h : ℤ) : Set (Fin 2 → ℝ) :=
  referenceDensityBubbleUVBox ((2 : ℝ) ^ (h + 2))

/-- The source-scale continuum shell propagator is smooth. -/
theorem referenceDensityShellProfilePropagator_contDiff
    (h : ℤ) (chirality : Bool) :
    ContDiff ℝ ∞ (referenceDensityShellProfilePropagator h chirality) := by
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hcont : ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
      (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • q)) := by
    exact contDiff_const.mul
      ((referenceDensityShellProfilePropagator_zero_contDiff chirality).comp
        (by fun_prop))
  have heq : (referenceDensityShellProfilePropagator h chirality) =
      fun q => (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • q) := by
    funext q
    simpa [s] using referenceDensityShellProfilePropagator_rescale h chirality q
  rw [heq]
  exact hcont

/-- Every continuum shell propagator has compact support inside the ball of radius `2^(h+2)`. -/
theorem referenceDensityShellProfilePropagator_hasCompactSupport
    (h : ℤ) (chirality : Bool) :
    HasCompactSupport (referenceDensityShellProfilePropagator h chirality) := by
  let R : ℝ := (2 : ℝ) ^ (h + 2)
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : s * R = 4 := by
    dsimp [s, R]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hqR : R < ‖q‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hq
  have hqMom : R < momentumNorm q := hqR.trans_le (momentumProductNorm_le q)
  have hscaled : 2 ≤ momentumNorm (s • q) := by
    change 2 ≤ momentumNorm (s * q.1, s * q.2)
    rw [momentumNorm_scale q s hs]
    have hmul := mul_lt_mul_of_pos_left hqMom hs
    rw [hsR] at hmul
    nlinarith
  have hcut := referenceDensityShellProfileCutoff_zero_above (s • q) hscaled
  have hzero : referenceDensityShellProfilePropagator 0 chirality (s • q) = 0 := by
    simp [referenceDensityShellProfilePropagator, hcut]
  rw [referenceDensityShellProfilePropagator_rescale h chirality q, hzero]
  simp

private theorem referenceDensityShellProfilePropagator_zero_of_radius_lt
    (h : ℤ) (chirality : Bool) (q : ℝ × ℝ)
    (hq : (2 : ℝ) ^ (h + 2) < ‖q‖) :
    referenceDensityShellProfilePropagator h chirality q = 0 := by
  let R : ℝ := (2 : ℝ) ^ (h + 2)
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : s * R = 4 := by
    dsimp [s, R]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hqMom : R < momentumNorm q := hq.trans_le (momentumProductNorm_le q)
  have hscaled : 2 ≤ momentumNorm (s • q) := by
    change 2 ≤ momentumNorm (s * q.1, s * q.2)
    rw [momentumNorm_scale q s hs]
    have hmul := mul_lt_mul_of_pos_left hqMom hs
    rw [hsR] at hmul
    nlinarith
  have hcut := referenceDensityShellProfileCutoff_zero_above (s • q) hscaled
  have hzero : referenceDensityShellProfilePropagator 0 chirality (s • q) = 0 := by
    simp [referenceDensityShellProfilePropagator, hcut]
  rw [referenceDensityShellProfilePropagator_rescale h chirality q, hzero]
  simp

/-- The fixed-shell Fourier integrand vanishes outside its declared Riemann box. This lets the
restricted Riemann integral be identified with the full inverse Fourier integral. -/
theorem referenceDensityShellRiemannIntegrand_support_subset_box
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    Function.support (referenceDensityShellRiemannIntegrand h chirality x) ⊆
      referenceDensityShellRiemannBox h := by
  let R : ℝ := (2 : ℝ) ^ (h + 2)
  let F := referenceDensityShellRiemannIntegrand h chirality x
  intro z hz
  have hprop : referenceDensityShellProfilePropagator h chirality (z 0, z 1) ≠ 0 := by
    intro hzero
    apply hz
    simp [F, referenceDensityShellRiemannIntegrand, hzero]
  have hnorm : ‖(z 0, z 1)‖ ≤ R := by
    by_contra hn
    exact hprop (referenceDensityShellProfilePropagator_zero_of_radius_lt h chirality
      (z 0, z 1) (lt_of_not_ge hn))
  have hcoords : |z 0| ≤ R ∧ |z 1| ≤ R := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hzbox : z ∈ referenceDensityBubbleUVBox R := by
    have hcoord (i : Fin 2) : -(R + 1) ≤ z i ∧ z i ≤ R + 1 := by
      fin_cases i
      · change -(R + 1) ≤ z 0 ∧ z 0 ≤ R + 1
        have hi := abs_le.mp hcoords.1
        exact ⟨(by linarith : -(R + 1) ≤ -R).trans hi.1,
          hi.2.trans (by linarith)⟩
      · change -(R + 1) ≤ z 1 ∧ z 1 ≤ R + 1
        have hi := abs_le.mp hcoords.2
        exact ⟨(by linarith : -(R + 1) ≤ -R).trans hi.1,
          hi.2.trans (by linarith)⟩
    change (∀ i, -(R + 1) ≤ z i) ∧ (∀ i, z i ≤ R + 1)
    exact ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩
  simpa [referenceDensityShellRiemannBox, R] using hzbox

/-- The half-shifted Riemann integrand is continuous, compactly supported, uniformly continuous,
and integrable on its containing box. -/
theorem referenceDensityShellRiemannIntegrand_regular
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    Continuous (referenceDensityShellRiemannIntegrand h chirality x) ∧
    UniformContinuous (referenceDensityShellRiemannIntegrand h chirality x) ∧
    HasCompactSupport (referenceDensityShellRiemannIntegrand h chirality x) ∧
    IntegrableOn (referenceDensityShellRiemannIntegrand h chirality x)
      (referenceDensityShellRiemannBox h) := by
  let R : ℝ := (2 : ℝ) ^ (h + 2)
  let s := referenceDensityShellRiemannBox h
  let F := referenceDensityShellRiemannIntegrand h chirality x
  have hpropCont := referenceDensityShellProfilePropagator_contDiff h chirality
  have hprofile : Continuous fun z : Fin 2 → ℝ =>
      referenceDensityShellProfilePropagator h chirality (z 0, z 1) := by
    exact (hpropCont.continuous.comp (by fun_prop))
  have hphase : Continuous fun z : Fin 2 → ℝ =>
      Complex.exp (-Complex.I * (((z 0 * x.1 + z 1 * x.2 : ℝ) : ℂ))) := by
    fun_prop
  have hcont : Continuous F := by
    change Continuous (fun z : Fin 2 → ℝ =>
      referenceDensityShellProfilePropagator h chirality (z 0, z 1) *
        Complex.exp (-Complex.I * (((z 0 * x.1 + z 1 * x.2 : ℝ) : ℂ))))
    exact hprofile.mul hphase
  have hsupport : Function.support F ⊆ s := by
    intro z hz
    have hprop : referenceDensityShellProfilePropagator h chirality (z 0, z 1) ≠ 0 := by
      intro hz0
      apply hz
      simp [F, referenceDensityShellRiemannIntegrand, hz0]
    have hnorm : ‖(z 0, z 1)‖ ≤ R := by
      by_contra hn
      exact hprop (referenceDensityShellProfilePropagator_zero_of_radius_lt h chirality
        (z 0, z 1) (lt_of_not_ge hn))
    have hcoords : |z 0| ≤ R ∧ |z 1| ≤ R := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
      exact hnorm
    have hzbox : z ∈ referenceDensityBubbleUVBox R := by
      have hcoord (i : Fin 2) : -(R + 1) ≤ z i ∧ z i ≤ R + 1 := by
        fin_cases i
        · change -(R + 1) ≤ z 0 ∧ z 0 ≤ R + 1
          have hi := abs_le.mp hcoords.1
          exact ⟨(by linarith : -(R + 1) ≤ -R).trans hi.1,
            hi.2.trans (by linarith)⟩
        · change -(R + 1) ≤ z 1 ∧ z 1 ≤ R + 1
          have hi := abs_le.mp hcoords.2
          exact ⟨(by linarith : -(R + 1) ≤ -R).trans hi.1,
            hi.2.trans (by linarith)⟩
      change (∀ i, -(R + 1) ≤ z i) ∧ (∀ i, z i ≤ R + 1)
      exact ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩
    simpa [s, referenceDensityShellRiemannBox, R] using hzbox
  have hsCompact : IsCompact s := by
    change IsCompact (referenceDensityBubbleUVBox R)
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_Icc
    · exact Metric.isBounded_Icc _ _
  have hcompact : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hsCompact hsupport
  have hFU : UniformContinuous F :=
    hcont.uniformContinuous_of_tendsto_cocompact hcompact.is_zero_at_infty
  have hInt : IntegrableOn F s := hcont.continuousOn.integrableOn_compact hsCompact
  exact ⟨hcont, hFU, hcompact, hInt⟩

/-- The physical momentum of a mode on `L=2π(n+1)` is the corresponding half-shifted Riemann
sample. -/
theorem referenceDensityShellMomentum_eq_halfShiftedRiemannPoint
    (n : ℕ) (k : ℤ × ℤ) :
    referenceDensityShellMomentum (referenceDensityShellRiemannTorusSize n) k =
      ((referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 0 +
          referenceDensityHalfCellShift n 0),
        (referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 1 +
          referenceDensityHalfCellShift n 1)) := by
  unfold referenceDensityShellRiemannTorusSize referenceDensityShellMomentum
    referenceDensityPhysicalModeMomentum
  ext <;>
    simp [referenceDensityModeCoordinate, referenceDensityScaledRiemannPoint,
      referenceDensityHalfCellShift, referenceDensityRiemannIntPairToLattice_apply,
      referenceDensityRiemannIntPairToLattice, referenceDensityRiemannIntPairEquiv,
      referenceDensityRiemannLatticeIntEquiv]
    <;> field_simp <;> ring

private theorem referenceDensityShellRiemannRegion_finite (h : ℤ) (n : ℕ) :
    (referenceDensityShellRiemannBox h ∩
      (((n + 1 : ℕ) : ℝ)⁻¹ •
        (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))).Finite := by
  classical
  let c : ℝ := ((n + 1 : ℕ) : ℝ)
  let s := referenceDensityShellRiemannBox h
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hright : (c • s ∩ (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))).Finite :=
    ZSpan.setFinite_inter _
      (IsBounded.smul₀ (referenceDensityBubbleUVBox_basic _ (by positivity)).1 c)
  let e : ↑(s ∩ (c⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))) ≃
      ↑(c • s ∩ (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))) :=
    Equiv.subtypeEquiv (Equiv.smulRight hc) (fun x => by
      dsimp [s, Equiv.smulRight_apply]
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hxS, hxL⟩
        exact ⟨(Set.smul_mem_smul_set_iff₀ hc _ _).mpr hxS,
          (Set.mem_inv_smul_set_iff₀ hc _ _).mp hxL⟩
      · rintro ⟨hxS, hxL⟩
        exact ⟨(Set.smul_mem_smul_set_iff₀ hc _ _).mp hxS,
          (Set.mem_inv_smul_set_iff₀ hc _ _).mpr hxL⟩)
  letI : Finite ↑(c • s ∩ (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))) :=
    hright.to_subtype
  exact Finite.of_equiv _ e.symm

private theorem referenceDensityShellRiemannSample_nonzero_mem_box
    (h : ℤ) (n : ℕ) (chirality : Bool) (x : ℝ × ℝ) (k : ℤ × ℤ)
    (hne : referenceDensityShellRiemannIntegrand h chirality x
      (referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k +
        referenceDensityHalfCellShift n) ≠ 0) :
    referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k ∈
      referenceDensityShellRiemannBox h := by
  let R : ℝ := (2 : ℝ) ^ (h + 2)
  let z := referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k +
    referenceDensityHalfCellShift n
  have hne' :
      referenceDensityShellProfilePropagator h chirality
          (referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 0 +
            referenceDensityHalfCellShift n 0,
            referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 1 +
            referenceDensityHalfCellShift n 1) *
        Complex.exp (-Complex.I *
          (((referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 0 +
            referenceDensityHalfCellShift n 0) * x.1 +
            (referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 1 +
            referenceDensityHalfCellShift n 1) * x.2 : ℝ) : ℂ)) ≠ 0 := by
    simpa [referenceDensityShellRiemannIntegrand] using hne
  have hprop : referenceDensityShellProfilePropagator h chirality (z 0, z 1) ≠ 0 := by
    intro hz
    have hz' : referenceDensityShellProfilePropagator h chirality
        (referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 0 +
          referenceDensityHalfCellShift n 0,
          referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k 1 +
          referenceDensityHalfCellShift n 1) = 0 := by
      simpa [z, Nat.cast_add] using hz
    have hz'' : referenceDensityShellProfilePropagator h chirality
        (referenceDensityScaledRiemannPoint ((n : ℝ) + 1) k 0 +
          referenceDensityHalfCellShift n 0,
          referenceDensityScaledRiemannPoint ((n : ℝ) + 1) k 1 +
          referenceDensityHalfCellShift n 1) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hz'
    apply hne'
    simp [hz'']
  have hnorm : ‖(z 0, z 1)‖ ≤ R := by
    by_contra hn
    exact hprop (referenceDensityShellProfilePropagator_zero_of_radius_lt h chirality
      (z 0, z 1) (lt_of_not_ge hn))
  have hcoords : |z 0| ≤ R ∧ |z 1| ≤ R := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hshift (i : Fin 2) :
      |referenceDensityHalfCellShift n i| ≤ (1 / 2 : ℝ) := by
    have hm : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    fin_cases i
    · simp [referenceDensityHalfCellShift, Pi.smul_apply, abs_of_nonneg]
      rw [inv_le_one₀ (by positivity)]
      rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    · simp [referenceDensityHalfCellShift, Pi.smul_apply, abs_of_nonneg]
      rw [inv_le_one₀ (by positivity)]
      rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hbase (i : Fin 2) :
      |referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k i| ≤ R + 1 := by
    have hz : z i = referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k i +
        referenceDensityHalfCellShift n i := by rfl
    have hc : |z i| ≤ R := by
      fin_cases i
      · simpa [z] using hcoords.1
      · simpa [z] using hcoords.2
    calc
      |referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k i|
        = |(referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k i +
            referenceDensityHalfCellShift n i) - referenceDensityHalfCellShift n i| := by ring_nf
      _ ≤ |referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k i +
            referenceDensityHalfCellShift n i| +
          |referenceDensityHalfCellShift n i| := abs_sub _ _
      _ ≤ R + 1 := by rw [← hz]; linarith [hc, hshift i]
  change referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k ∈
    Set.Icc (fun _ : Fin 2 => -(R + 1)) (fun _ : Fin 2 => R + 1)
  rw [Set.mem_Icc]
  constructor
  · intro i
    exact (abs_le.mp (hbase i)).1
  · intro i
    exact (abs_le.mp (hbase i)).2

private theorem referenceDensityShellRiemannComplexSum_finite
    (s : Set (Fin 2 → ℝ)) (F : ℕ → (Fin 2 → ℝ) → ℂ) (n : ℕ)
    [Fintype ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))))] :
    referenceDensityHalfShiftedComplexRiemannSumSeq s F n =
      ((∑ x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
          (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))),
          F n (x.1 + referenceDensityHalfCellShift n)) /
        (((n + 1) ^ 2 : ℕ) : ℂ)) := by
  classical
  let S := s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
    (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  let g : ↑S → ℂ := fun y => F n (y.1 + referenceDensityHalfCellShift n)
  let d : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hsplit :
      ((∑ y : ↑S, (g y).re : ℝ) : ℂ) +
        Complex.I * ((∑ y : ↑S, (g y).im : ℝ) : ℂ) = ∑ y : ↑S, g y := by
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, g]
  have hratio :
      (((∑ y : ↑S, (g y).re) / d : ℝ) : ℂ) +
        Complex.I * (((∑ y : ↑S, (g y).im) / d : ℝ) : ℂ) =
          (∑ y : ↑S, g y) / (d : ℂ) := by
    rw [Complex.ofReal_div, ← hsplit, Complex.ofReal_div]
    ring
  simp only [referenceDensityHalfShiftedComplexRiemannSumSeq,
    referenceDensityHalfShiftedRiemannSumSeq, tsum_fintype]
  simpa [S, g, d, Nat.cast_pow, Finset.sum_div] using hratio

private theorem referenceDensityShellRiemannHalfShiftedSum_eq_full_mode_tsum
    (h : ℤ) (n : ℕ) (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityHalfShiftedComplexRiemannSumSeq
        (referenceDensityShellRiemannBox h)
        (fun _ z => referenceDensityShellRiemannIntegrand h chirality x z) n =
      (∑' k : ℤ × ℤ,
        referenceDensityShellRiemannIntegrand h chirality x
          (referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k +
            referenceDensityHalfCellShift n)) /
        (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) := by
  classical
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let s := referenceDensityShellRiemannBox h
  let T : Set (ℤ × ℤ) := {k | referenceDensityScaledRiemannPoint m k ∈ s}
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hRfin : (s ∩ (m⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))).Finite := by
    simpa [s, m] using referenceDensityShellRiemannRegion_finite h n
  let E : {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))} ≃
      {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} :=
    referenceDensityScaledRiemannRegionEquiv m hm s
  letI : Finite {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))} := hRfin
  letI : Fintype {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))} := Fintype.ofFinite _
  have hTfin : Finite {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} := by
    letI : Finite {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
        (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))} := hRfin
    exact Finite.of_equiv _ E
  letI : Finite {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} := hTfin
  letI : Fintype {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} :=
    Fintype.ofFinite _
  have hpoint (y : {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))}) :
      referenceDensityScaledRiemannPoint m (E y).1 = y.1 := by
    let e := referenceDensityScaledRiemannIntPairEquiv m hm
    let yL : {z : Fin 2 → ℝ // z ∈ m⁻¹ •
        (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))} := ⟨y.1, y.2.2⟩
    have hE : (E y).1 = e yL := by rfl
    have hsymm : (e.symm ((E y).1)).1 = y.1 := by
      rw [hE]
      exact congrArg Subtype.val (e.symm_apply_apply yL)
    calc
      referenceDensityScaledRiemannPoint m (E y).1 = (e.symm ((E y).1)).1 :=
        (referenceDensityScaledRiemannIntPairEquiv_symm_apply m hm (E y).1).symm
      _ = y.1 := hsymm
  let g : ℤ × ℤ → ℂ := fun k =>
    referenceDensityShellRiemannIntegrand h chirality x
      (referenceDensityScaledRiemannPoint m k + referenceDensityHalfCellShift n)
  let f : {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} → ℂ :=
    fun k => g k.1
  have hsum :
      (∑ y : {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
        (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))} ,
        referenceDensityShellRiemannIntegrand h chirality x
          (y.1 + referenceDensityHalfCellShift n)) =
        ∑ k : {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s}, f k := by
    calc
      _ = ∑ y : {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
          (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))}, f (E y) := by
        apply Fintype.sum_congr
        intro y
        simp only [f]
        change referenceDensityShellRiemannIntegrand h chirality x
            (y.1 + referenceDensityHalfCellShift n) =
          referenceDensityShellRiemannIntegrand h chirality x
            (referenceDensityScaledRiemannPoint m (E y).1 +
              referenceDensityHalfCellShift n)
        exact congrArg (fun q : Fin 2 → ℝ =>
          referenceDensityShellRiemannIntegrand h chirality x
            (q + referenceDensityHalfCellShift n)) (hpoint y).symm
      _ = _ := Equiv.sum_comp E f
  have hsupport : Function.support g ⊆ T := by
    intro k hk
    exact referenceDensityShellRiemannSample_nonzero_mem_box h n chirality x k hk
  have hsubtype :
      (∑' k : {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s}, g k.1) =
        ∑' k : ℤ × ℤ, g k :=
    tsum_subtype_eq_of_support_subset hsupport
  have hfinite := referenceDensityShellRiemannComplexSum_finite
    s (fun _ z => referenceDensityShellRiemannIntegrand h chirality x z) n
  calc
    _ = (∑ y : {y : Fin 2 → ℝ // y ∈ s ∩ (m⁻¹ •
          (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))},
          referenceDensityShellRiemannIntegrand h chirality x
            (y.1 + referenceDensityHalfCellShift n)) /
          (((n + 1) ^ 2 : ℕ) : ℂ) := by simpa [s, m] using hfinite
    _ = (∑ k : {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s}, f k) /
          (((n + 1) ^ 2 : ℕ) : ℂ) := by rw [hsum]
    _ = (∑' k : {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s}, g k.1) /
          (((n + 1) ^ 2 : ℕ) : ℂ) := by rw [tsum_fintype]
    _ = _ := by rw [hsubtype]

/-- At a fixed source scale, the finite torus shell converges at every fixed spatial lift to the
half-shifted continuum Riemann integral. The statement is independent of which retained UV cutoff
`N` above `h` is used. -/
theorem referenceDensityFiniteTorusShellKernel_tendsto_halfShiftedIntegral
    (N : ℕ) (h : ℤ) (hN : h ≤ (N : ℤ)) (chirality : Bool) (x : ℝ × ℝ) :
    Tendsto
      (fun n : ℕ => referenceDensityFiniteTorusShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) N h chirality x)
      atTop
      (𝓝 (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ z in referenceDensityShellRiemannBox h,
          referenceDensityShellRiemannIntegrand h chirality x z)) := by
  let F : (Fin 2 → ℝ) → ℂ := referenceDensityShellRiemannIntegrand h chirality x
  rcases referenceDensityShellRiemannIntegrand_regular h chirality x with
    ⟨hcont, hFU, hcompact, hInt⟩
  rcases referenceDensityBubbleUVBox_basic ((2 : ℝ) ^ (h + 2)) (by positivity) with
    ⟨hsB, hsM, hs0⟩
  have hRiemann := referenceDensityHalfShiftedComplexRiemannSumSeq_tendsto_integral
    (referenceDensityShellRiemannBox h)
    (fun _ z => F z) F hcont hFU hInt hsB hsM hs0 (by
      intro ε hε
      exact Filter.Eventually.of_forall (fun n z => by simpa [F] using hε))
  have hkernel_sum (n : ℕ) :
      referenceDensityFiniteTorusShellKernel
          (referenceDensityShellRiemannTorusSize n)
          (referenceDensityShellRiemannTorusSize_pos n) N h chirality x =
        (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹) *
          referenceDensityHalfShiftedComplexRiemannSumSeq
            (referenceDensityShellRiemannBox h) (fun _ z => F z) n := by
    let L := referenceDensityShellRiemannTorusSize n
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hLpos : 0 < L := by
      simpa [L] using referenceDensityShellRiemannTorusSize_pos n
    have hLcomplex : (L : ℂ) = (2 * Real.pi : ℂ) * (m : ℂ) := by
      simp [L, m, referenceDensityShellRiemannTorusSize]
    have hkernel := referenceDensityFiniteTorusShellKernel_eq_full_tsum
      L hLpos N h hN chirality x
    have hsum := referenceDensityShellRiemannHalfShiftedSum_eq_full_mode_tsum
      h n chirality x
    have hterms (k : ℤ × ℤ) :
        referenceDensityShellRiemannIntegrand h chirality x
            (referenceDensityScaledRiemannPoint m k + referenceDensityHalfCellShift n) =
          referenceDensityShellPropagator L h chirality k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k x) := by
      have hmomentum := referenceDensityShellMomentum_eq_halfShiftedRiemannPoint n k
      have hcoordinates :
          (referenceDensityScaledRiemannPoint m k 0 + referenceDensityHalfCellShift n 0,
            referenceDensityScaledRiemannPoint m k 1 + referenceDensityHalfCellShift n 1) =
            referenceDensityShellMomentum L k := by
        simpa [m, L, referenceDensityShellRiemannTorusSize] using hmomentum.symm
      have hprop : referenceDensityShellPropagator L h chirality k =
          referenceDensityShellProfilePropagator h chirality
            (referenceDensityShellMomentum L k) := by
        simp [referenceDensityShellPropagator, referenceDensityShellProfilePropagator,
          referenceDensityShellCutoff, referenceDensityScaleCutoff,
          referenceDensityShellProfileCutoff]
      simp only [referenceDensityShellRiemannIntegrand]
      simp only [Pi.add_apply]
      rw [hcoordinates, ← hprop]
      have hphase :
          (referenceDensityScaledRiemannPoint m k 0 + referenceDensityHalfCellShift n 0) * x.1 +
            (referenceDensityScaledRiemannPoint m k 1 + referenceDensityHalfCellShift n 1) * x.2 =
          (referenceDensityShellMomentum L k).1 * x.1 +
            (referenceDensityShellMomentum L k).2 * x.2 := by
        rw [← hcoordinates]
      rw [hphase]
      unfold referenceDensityTorusRawFourierPhase
      rfl
    have hsum' :
        referenceDensityHalfShiftedComplexRiemannSumSeq
            (referenceDensityShellRiemannBox h) (fun _ z => F z) n =
          (∑' k : ℤ × ℤ,
            referenceDensityShellPropagator L h chirality k *
              Complex.exp (referenceDensityTorusRawFourierPhase L k x)) /
            (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) := by
      rw [hsum]
      congr 1
      apply tsum_congr
      intro k
      simpa [F, m] using hterms k
    have hden : (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) = (m : ℂ) ^ 2 := by
      simp [m, Nat.cast_pow]
    have hscale : ((L : ℂ) ^ 2) =
        ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) := by
      rw [hLcomplex, hden]
      push_cast
      ring
    have hmeshNe : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hdenNe : (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) ≠ 0 := by
      simpa [Nat.cast_pow] using pow_ne_zero 2 hmeshNe
    have hscaleConst : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)).ne'
    have hsumFactor :
        (∑' k : ℤ × ℤ,
          referenceDensityShellPropagator L h chirality k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k x)) =
          (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) *
            referenceDensityHalfShiftedComplexRiemannSumSeq
              (referenceDensityShellRiemannBox h) (fun _ z => F z) n := by
      let S := ∑' k : ℤ × ℤ,
        referenceDensityShellPropagator L h chirality k *
          Complex.exp (referenceDensityTorusRawFourierPhase L k x)
      let d : ℂ := (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ)
      let Rsum := referenceDensityHalfShiftedComplexRiemannSumSeq
        (referenceDensityShellRiemannBox h) (fun _ z => F z) n
      change S = d * Rsum
      calc
        S = d * (S / d) := by field_simp [S, d, hdenNe, hmeshNe]
        _ = d * Rsum := by
          congr 1
          exact hsum'.symm
    have hcoef : ((L : ℂ) ^ 2)⁻¹ *
        (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) =
          ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ := by
      rw [hscale]
      field_simp [hdenNe, hmeshNe, hscaleConst]
    rw [hkernel, hsumFactor]
    calc
      ((L : ℂ) ^ 2)⁻¹ *
          ((((n + 1 : ℕ) ^ 2 : ℕ) : ℂ) *
            referenceDensityHalfShiftedComplexRiemannSumSeq
              (referenceDensityShellRiemannBox h) (fun _ z => F z) n) =
        (((L : ℂ) ^ 2)⁻¹ * (((n + 1 : ℕ) ^ 2 : ℕ) : ℂ)) *
          referenceDensityHalfShiftedComplexRiemannSumSeq
            (referenceDensityShellRiemannBox h) (fun _ z => F z) n := by ring
      _ = (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹) *
          referenceDensityHalfShiftedComplexRiemannSumSeq
            (referenceDensityShellRiemannBox h) (fun _ z => F z) n := by rw [hcoef]
  have hEq :
      (fun n : ℕ => referenceDensityFiniteTorusShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) N h chirality x) =
      (fun n : ℕ => (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹) *
        referenceDensityHalfShiftedComplexRiemannSumSeq
          (referenceDensityShellRiemannBox h) (fun _ z => F z) n) := by
    funext n
    exact hkernel_sum n
  rw [hEq]
  simpa [F] using (tendsto_const_nhds.mul hRiemann)

/-! ### Fixed-shell shifted Riemann limit

```lean
theorem referenceDensityFiniteTorusShellKernel_tendsto_halfShiftedIntegral
    (N : ℕ) (h : ℤ) (hN : h ≤ (N : ℤ)) (chirality : Bool) (x : ℝ × ℝ) :
    Tendsto
      (fun n : ℕ => referenceDensityFiniteTorusShellKernel
        (referenceDensityShellRiemannTorusSize n)
        (referenceDensityShellRiemannTorusSize_pos n) N h chirality x)
      atTop
      (𝓝 (((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ z in referenceDensityShellRiemannBox h,
          referenceDensityShellRiemannIntegrand h chirality x z))
```

- Shell and chirality: `h` and `chirality` select the fixed continuum shell.
- UV cutoff: `N` is fixed and `h ≤ N` ensures the shell is retained at every torus size.
- Spatial lift: `x` is fixed throughout the torus-size sequence.
- Conclusion: the shell Fourier sum converges to its half-shifted continuum integral with the
  Fourier normalization `(2π)⁻²`.
 -/

end TiltedIsing.Impl.RG
