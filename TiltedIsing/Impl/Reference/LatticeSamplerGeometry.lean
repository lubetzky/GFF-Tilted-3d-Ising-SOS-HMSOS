-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingBound
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkBounds
import Mathlib.Tactic

/-! # Displacement control of the native square-chart sampler -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- At the incoming spatial scale the actual square position map costs at
most twice the outgoing physical plateau radius. Flavor orientation is
an isometry in momentum space. -/
theorem nativeJetC3Position_scaled_le_outgoingPlateau
    (G : AdaptedInfraredCutoffData) (j : ℕ) (x : ℝ × ℝ) :
    let e := nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)
    let R := ((2 : ℝ)^j)⁻¹
    ‖R • e x‖ ≤ 2 * ‖jetEnlargedSamplingRadius G (j+1) • x‖ := by
  intro e R
  let O := referenceLatticeOriented G
  let P := packet7C3Parameters G
  let σ := G.shell.dStar.val
  let u := e x
  have hA (y : ℝ × ℝ) : O.A y =
      (P.alpha1*y.1 + P.beta1*y.2, P.alpha2*y.1 + P.beta2*y.2) := by
    have h := (referenceLatticeAdaptedMatrix_apply O y).symm
    change O.A y = referenceLatticeMatrixApply (referenceLatticeOrientedMatrix G) y at h
    simpa only [P, packet7C3Parameters, packet7Parameters, gmt20ProjectParameters,
      referenceLatticeMatrixApply] using h
  have hScale : packet7C3ScaledPhysicalPosition G u = σ • x := by
    change infraredScale G.shell 0 • e.symm (e x) = σ • x
    simp [σ, infraredScale]
  have hdual (y : ℝ × ℝ) :
      u.2 * (O.A y).1 - u.1 * (O.A y).2 = σ * (x.1 * y.1 + x.2 * y.2) := by
    have h := packet7C3ScaledPhysicalPosition_apply G u
    rw [hScale] at h
    change (σ*x.1, σ*x.2) =
      (-P.alpha2 * u.1 + P.alpha1 * u.2, -P.beta2 * u.1 + P.beta1 * u.2) at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only at h₁ h₂
    rw [hA]
    linear_combination -y.1 * h₁ - y.2 * h₂
  have hOriented (y : ℝ × ℝ) : momentumNorm (O.A y) = momentumNorm (G.A y) := by
    unfold O referenceLatticeOriented
    split_ifs
    · rfl
    · exact momentumNorm_referenceLatticeFlavorExchange_A G y
  have hInv (v : ℝ × ℝ) : ‖O.A.symm v‖ ≤ ‖jetAdaptedMomentumInverse G‖ * momentumNorm v := by
    let y := O.A.symm v
    let q := Complex.equivRealProdCLM.symm y
    have hq : Complex.equivRealProdCLM q = y := Complex.equivRealProdCLM.apply_symm_apply y
    have h := jetShell_norm_le_adaptedMomentumInverse G q
    change ‖q‖ ≤ ‖jetAdaptedMomentumInverse G‖ * momentumNorm (G.A (Complex.equivRealProdCLM q)) at h
    rw [hq, ← hOriented y, show O.A y = v from O.A.apply_symm_apply v] at h
    calc
      ‖O.A.symm v‖ = ‖y‖ := rfl
      _ ≤ momentumNorm y := momentumProductNorm_le y
      _ = ‖q‖ := by rw [← jetKernelOneStep_momentumNorm]; rfl
      _ ≤ _ := h
  have hEntry (v : ℝ × ℝ) (hv : momentumNorm v = 1) (y : ℝ × ℝ) (hy : y = O.A.symm v) :
      |x.1*y.1 + x.2*y.2| ≤ 2 * ‖jetAdaptedMomentumInverse G‖ * ‖x‖ := by
    have hy₁ : |y.1| ≤ ‖jetAdaptedMomentumInverse G‖ := by
      rw [hy]
      exact (norm_fst_le _).trans (by simpa only [hv, mul_one] using hInv v)
    have hy₂ : |y.2| ≤ ‖jetAdaptedMomentumInverse G‖ := by
      rw [hy]
      exact (norm_snd_le _).trans (by simpa only [hv, mul_one] using hInv v)
    calc
      _ ≤ |x.1*y.1| + |x.2*y.2| := abs_add_le ..
      _ ≤ ‖x‖ * ‖jetAdaptedMomentumInverse G‖ + ‖x‖ * ‖jetAdaptedMomentumInverse G‖ := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (norm_fst_le x) hy₁ (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (norm_snd_le x) hy₂ (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have huv : ‖u‖ ≤ σ * (2 * ‖jetAdaptedMomentumInverse G‖ * ‖x‖) := by
    rw [Prod.norm_def]
    apply max_le
    · let v : ℝ × ℝ := (0, 1)
      let y := O.A.symm v
      have he : -u.1 = σ * (x.1*y.1 + x.2*y.2) := by simpa [y, v] using hdual y
      change |u.1| ≤ _
      rw [← abs_neg u.1, he, abs_mul, abs_of_nonneg G.shell.dStar.property.le]
      exact mul_le_mul_of_nonneg_left (hEntry v (by norm_num [v, momentumNorm]) y rfl)
        G.shell.dStar.property.le
    · let v : ℝ × ℝ := (1, 0)
      let y := O.A.symm v
      have he : u.2 = σ * (x.1*y.1 + x.2*y.2) := by simpa [y, v] using hdual y
      change |u.2| ≤ _
      rw [he, abs_mul, abs_of_nonneg G.shell.dStar.property.le]
      exact mul_le_mul_of_nonneg_left (hEntry v (by norm_num [v, momentumNorm]) y rfl)
        G.shell.dStar.property.le
  have hstep : 2 * infraredScale G.shell (j+1) = σ * R := by
    unfold infraredScale σ R
    rw [pow_succ, div_mul_eq_div_div]
    ring
  have hR : 0 ≤ R := by dsimp [R]; positivity
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hR,
    Real.norm_of_nonneg (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G (j+1)).1.le]
  change R * ‖u‖ ≤ _
  unfold jetEnlargedSamplingRadius
  rw [hstep]
  calc
    _ ≤ R * (σ * (2 * ‖jetAdaptedMomentumInverse G‖ * ‖x‖)) := mul_le_mul_of_nonneg_left huv hR
    _ = 2 * ((σ*R) * ‖x‖) * ‖jetAdaptedMomentumInverse G‖ := by ring
    _ ≤ 2 * ((σ*R) * ‖x‖) * max 1 ‖jetAdaptedMomentumInverse G‖ := by
      exact mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ‖jetAdaptedMomentumInverse G‖)
        (by positivity [G.shell.dStar.property])
    _ = _ := by ring

/-- The ordinary row in the square chart has a fixed spatial cost at
every outgoing plateau. Both the polynomial moments and the exponential
reserve are measured at the incoming radius. -/
theorem exists_nativeJetC3F54Row_outgoingWeight_le :
    ∃ (B : ℝ≥0∞) (κ₀ : ℝ), B ≠ ⊤ ∧ 0 < κ₀ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        let R := ((2 : ℝ)^j)⁻¹
        let c := packet7InitialRadius G
        let e := nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2) (packet7C3PositionScale_pos G)
        let k := (jetF54SamplingKernel G).kernel G.shell (j+1)
        ∀ (r : ℝ), 0 ≤ r → r ≤ R → ∀ x : ℝ × ℝ,
          (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
            (r • x) (r • e (rgIntegerDisplacement z))) *
            ‖k (e.symm x - rgIntegerDisplacement z)‖ₑ) ≤ B := by
  obtain ⟨C,c,hC,hc,H⟩ := jetCircularSampling_row_bound
  let β := c/4
  let A := 2 + 48 / β^4
  have hβ : 0 < β := by dsimp [β]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨ENNReal.ofReal A * ENNReal.ofReal C, c/8,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, by positivity, ?_⟩
  intro G j κ hκ hκcap R c₀ e k r hr hrR x
  let d := jetEnlargedSamplingRadius G (j+1)
  let y := e.symm x
  have hd := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G (j+1)
  have hEdge (z : ℤ × ℤ) :
      referenceUV_steinerEdgeWeight κ (r • x) (r • e (rgIntegerDisplacement z)) ≤
        A * Real.exp (c * √(d * ‖y - rgIntegerDisplacement z‖)) := by
    let D := dist (r • x) (r • e (rgIntegerDisplacement z))
    have hD : D ≤ 2 * (d * ‖y - rgIntegerDisplacement z‖) := by
      dsimp only [D]
      rw [← e.apply_symm_apply x, dist_eq_norm, ← smul_sub, ← map_sub]
      have h : ‖R • e (y - rgIntegerDisplacement z)‖ ≤ 2 * ‖d • (y - rgIntegerDisplacement z)‖ :=
        nativeJetC3Position_scaled_le_outgoingPlateau G j _
      simp only [norm_smul] at h
      rw [Real.norm_of_nonneg (show 0 ≤ d from hd.1.le)] at h
      refine le_trans ?_ h
      rw [norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg (hr.trans hrR)]
      exact mul_le_mul_of_nonneg_right hrR (norm_nonneg _)
    have hu : 0 ≤ √D := Real.sqrt_nonneg _
    have hD₀ : 0 ≤ D := dist_nonneg
    have hS : √D ≤ 2 * √(d * ‖y - rgIntegerDisplacement z‖) := by
      refine (Real.sqrt_le_sqrt hD).trans ?_
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
        (Real.sqrt_nonneg _)
    unfold referenceUV_steinerEdgeWeight
    change (1 + D)^2 * Real.exp (2*κ*√D) ≤ _
    rw [← Real.sq_sqrt hD₀]
    simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
    calc
      _ ≤ (A * Real.exp (β * √D)) * Real.exp (2*κ*√D) :=
        mul_le_mul_of_nonneg_right (referenceTorus_sq_one_add_sq_le_exp β hβ _ hu)
          (Real.exp_nonneg _)
      _ = A * Real.exp ((β+2*κ)*√D) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hA
        calc
          _ ≤ (c/2) * √D := mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) hu
          _ ≤ (c/2) * (2*√(d * ‖y-rgIntegerDisplacement z‖)) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
          _ = _ := by ring
  calc
    _ ≤ ∑' z, ENNReal.ofReal A *
        (‖k (y - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (c * √(d * ‖y - rgIntegerDisplacement z‖)))) := by
      apply ENNReal.tsum_le_tsum
      intro z
      have he := ENNReal.ofReal_le_ofReal (hEdge z)
      rw [ENNReal.ofReal_mul hA] at he
      exact (mul_le_mul' he le_rfl).trans_eq (by ac_rfl)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      exact H d d hd.1.le le_rfl hd.1 (by linarith [hd.2]) c hc.le le_rfl y

end TiltedIsing.Impl.Reference.Packet7R1
