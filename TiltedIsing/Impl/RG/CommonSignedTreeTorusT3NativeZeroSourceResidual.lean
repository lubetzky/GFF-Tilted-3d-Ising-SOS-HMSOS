-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
import all TiltedIsing.Impl.Transfer.LastModeMovingResidualJets
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Complex curvature residual of the native kinetic logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Filter Weak51
open scoped Topology

/-- The part of the native kinetic log left after subtracting its
smooth cutoff log. At zero relative momentum the curvature quotient
is zero and the residual vanishes. -/
@[expose] noncomputable def physicalT3NativeKineticResidual
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ)
    (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let L := linearDispersion D.shell w q
  let R := localDispersion D.shell w q - L
  let u := z * (nativeAdaptedInfraredCutoff D j q : ℂ)
  Complex.log (1 + u / (1 + R / (Z * L))) - Complex.log (1 + u)

private theorem nativeResidualLine_mul
    (a : ℂ) (f : ℝ → ℂ) (f₂ : ℂ)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hf₂ : HasDerivAt (deriv f) f₂ 0) :
    let g := fun t => a * f t
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ g t) ∧
      deriv g 0 = a * deriv f 0 ∧
      HasDerivAt (deriv g) (a * f₂) 0 := by
  intro g
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (a * deriv f t) t :=
    hf.mono fun t ht => ht.hasDerivAt.const_mul a
  exact ⟨hd.mono fun _ ht => ht.differentiableAt, hd.self_of_nhds.deriv,
    (hf₂.const_mul a).congr_of_eventuallyEq (hd.mono fun _ ht => ht.deriv)⟩

/-- The complex native residual retains one ratio and one inverse
normalization factor in its pointwise and second directional derivative
bounds. The cutoff radius and curvature margin are specified before
evaluating the residual (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_nativeKineticResidual_jets_of_chartBounds
    (M c L U Imax S : ℝ) (hM : 0 < M) (hc : 0 < c) (hL : 0 < L)
    (hU : 0 ≤ U) (hI : 0 ≤ Imax) (hS : 0 ≤ S) :
    let A := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
    ∃ C > 0, ∀ (D : AdaptedInfraredCutoffData),
      ‖D.A.toContinuousLinearMap‖ ≤ U →
      (∀ x, ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ M) →
      (∀ w q, c * ‖q‖ ≤ ‖linearDispersion D.shell w q‖) →
      (∀ w, ‖D.shell.differential w‖ ≤ L) →
      ∀ (j : ℕ) (z Z : ℂ), ‖z‖ ≤ 1 / 4 → Z ≠ 0 →
      let s := infraredScale D.shell j
      s ≤ S * ‖Z‖ → A * Imax * s ≤ ‖Z‖ / 2 →
      ∀ (w : Fin 2) (q v : ℝ × ℝ), q ≠ 0 → ‖q‖ < shellLocalRadius D.shell.toShellDispersionData w → ‖q‖ ≤ Imax * s →
        ‖physicalT3NativeKineticResidual D j z Z w q‖ ≤
          C * ‖z‖ * ‖Z‖⁻¹ * ‖q‖ ∧
        ‖iteratedDeriv 2 (fun t : ℝ => physicalT3NativeKineticResidual D j z Z w (q + t • v)) 0‖ ≤
          C * ‖z‖ * ‖Z‖⁻¹ * ‖v‖^2 / ‖q‖ := by
  intro A
  obtain ⟨_, C₀, R₀, hC₀, hR₀, hcutoff⟩ := isGevreyTwo_ofReal
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
  let B := 1 + C₀ * (R₀ * U) + 4 * C₀ * (R₀ * U)^2
  let E := 1 + B * Imax + B * Imax^2
  let K := (4 : ℝ)
  let P := K^2 * (4 * E * A) + 2 * K^3 * (2 * E * A) * (E + A * Imax * S)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨4 * A + P, by dsimp [P, E, K]; positivity, ?_⟩
  intro D hDA hjet hlin hupper j z Z hz hZ s hScale hSmall w q v hq hChart hqBound
  let D₀ := physicalNativeShellChart D
  let g := fun t : ℝ => (adaptedInfraredCutoff D₀ j (q + t • v) : ℂ)
  let f := fun t : ℝ => (localDispersion D.shell w (q + t • v) -
      linearDispersion D.shell w (q + t • v)) / linearDispersion D.shell w (q + t • v)
  let u := fun t => z * g t
  let r := fun t => Z⁻¹ * f t
  obtain ⟨hg, hg₀, hg₁, g₂, hg₂, hg₂b⟩ := lastMode_cutoff_line_jets_of_bounds D₀
    hC₀ hR₀ hU (show ‖D₀.A.toContinuousLinearMap‖ ≤ U from hDA)
    (show ∀ i x, ‖iteratedFDeriv ℝ i (fun x => (D₀.shell.chi x : ℂ)) x‖ ≤
      C₀ * R₀ ^ i * (Nat.factorial i : ℝ)^2 from hcutoff) j 1 q v
  simp only [Complex.ofReal_one, one_mul, abs_one, mul_one] at hg hg₀ hg₁ hg₂ hg₂b
  change ‖deriv g 0‖ ≤ B * ‖v‖ / s at hg₁
  change ‖g₂‖ ≤ B * ‖v‖^2 / s^2 at hg₂b
  have hScalePos : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hSmall' : A * ‖Z‖⁻¹ * ‖q‖ ≤ 1 / 2 := by
    rw [show A * ‖Z‖⁻¹ * ‖q‖ = A * ‖q‖ / ‖Z‖ by ring, div_le_iff₀ hZpos]
    exact ((mul_le_mul_of_nonneg_left hqBound hA.le).trans_eq (by ring)).trans
      (hSmall.trans_eq (by ring))
  have hfjets := lastMode_curvature_line_jets_of_bounds D.shell
    hM hc hL hjet (fun ν q _ => hlin ν q) hupper 1 one_pos w q v hq
  obtain ⟨hf, hf₀, hf₁, f₂, hf₂, hf₂b⟩ := hfjets hChart
  simp only [Complex.ofReal_one, one_mul, inv_one, mul_one] at hf hf₀ hf₁ hf₂ hf₂b
  obtain ⟨hu, huDeriv, hu₂⟩ := nativeResidualLine_mul z g g₂ hg hg₂
  obtain ⟨hr, hrDeriv, hr₂⟩ := nativeResidualLine_mul Z⁻¹ f f₂ hf hf₂
  have hu₀ : ‖u 0‖ ≤ ‖z‖ := by
    rw [show u 0 = z * g 0 from rfl, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hg₀
  have hu₁ : ‖deriv u 0‖ ≤ B * ‖z‖ * ‖v‖ / s := by
    rw [huDeriv, norm_mul]
    exact (mul_le_mul_of_nonneg_left hg₁ (norm_nonneg z)).trans_eq (by ring)
  have hu₂b : ‖z * g₂‖ ≤ B * ‖z‖ * ‖v‖^2 / s^2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hg₂b (norm_nonneg z)).trans_eq (by ring)
  have hr₀ : ‖r 0‖ ≤ A * ‖Z‖⁻¹ * ‖q‖ := by
    rw [show r 0 = Z⁻¹ * f 0 from rfl, norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left hf₀ (by positivity)).trans_eq (by ring)
  have hr₁ : ‖deriv r 0‖ ≤ A * ‖Z‖⁻¹ * ‖v‖ := by
    rw [hrDeriv, norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left hf₁ (by positivity)).trans_eq (by ring)
  have hr₂b : ‖Z⁻¹ * f₂‖ ≤ A * ‖Z‖⁻¹ * ‖v‖^2 / ‖q‖ := by
    rw [norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left hf₂b (by positivity)).trans_eq (by ring)
  have hru := hr₀.trans hSmall'
  have huu := hu₀.trans hz
  have hUden : K⁻¹ ≤ ‖1 + u 0‖ := by dsimp [K]; linarith [norm_one_add_ge (x := u 0)]
  have hRden : (1 / 2 : ℝ) ≤ ‖1 + r 0‖ := by linarith [norm_one_add_ge (x := r 0)]
  have hBden : K⁻¹ ≤ ‖1 + r 0 + u 0‖ := by
    have he : (1 + r 0 + u 0) - u 0 = 1 + r 0 := add_sub_cancel_right _ _
    have hh' := norm_sub_le (1 + r 0 + u 0) (u 0)
    rw [he] at hh'
    dsimp [K]
    linarith
  have hquot : ‖u 0 / (1 + r 0)‖ < 1 := by
    rw [norm_div, div_lt_iff₀ (by linarith : 0 < ‖1 + r 0‖), one_mul]
    linarith
  let F := fun t : ℝ => Complex.log (1 + u t / (1 + r t)) - Complex.log (1 + u t)
  have hEq : (fun t : ℝ => physicalT3NativeKineticResidual D j z Z w (q + t • v)) = F := by
    funext t
    change Complex.log (1 + u t / (1 + _ / (Z * _))) - Complex.log (1 + u t) = _
    have he : r t = (localDispersion D.shell w (q + t • v) -
        linearDispersion D.shell w (q + t • v)) /
          (Z * linearDispersion D.shell w (q + t • v)) := by
      simp only [r, f, div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    rw [← he]
  obtain ⟨v₂, hv₂, hv₂b⟩ := lastMode_logResidual_hasDerivAt_deriv_of_denominators u r 0
    (z * g₂) (Z⁻¹ * f₂) hu hr hu₂ hr₂ (by norm_num [K]) hUden
    (by dsimp [K]; linarith) hBden (by linarith) hquot
  have hbudget := lastMode_residual_hessian_budget hA.le hB.le hI hS
    (show 0 ≤ K by norm_num [K]) hZpos (norm_nonneg z) (hz.trans (by norm_num))
    hqpos hScalePos (norm_nonneg v) hqBound hScale
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hu₀ hu₁ hu₂b hr₀ hr₁ hr₂b
  change _ ≤ P * ‖z‖ * ‖Z‖⁻¹ * ‖v‖^2 / ‖q‖ at hbudget
  have hP : 0 ≤ P := by dsimp [P, E, K]; positivity
  constructor
  · have hPoint := witnessLastMode_quadraticLogResidual_le _ _ huu hru
    have h0 := congrFun hEq 0
    rw [zero_smul, add_zero] at h0
    rw [h0]
    calc
      _ ≤ 4 * ‖u 0‖ * ‖r 0‖ := hPoint
      _ ≤ (4 * A) * ‖z‖ * ‖Z‖⁻¹ * ‖q‖ :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hu₀ (by norm_num)) hr₀ (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      _ ≤ _ := by gcongr; linarith
  · rw [hEq, iteratedDeriv_succ, iteratedDeriv_one, hv₂.deriv]
    refine (hv₂b.trans hbudget).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 4 * A))
          (norm_nonneg z)) (by positivity)) (sq_nonneg _)) hqpos.le

end TiltedIsing.Impl.RG.Packet3
