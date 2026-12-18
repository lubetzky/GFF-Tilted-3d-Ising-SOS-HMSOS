-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVShellMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellResidualGram
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # IR1: single-scale torus propagator bounds at every scale, uniform in the torus side

On the
antiperiodic torus of side `L ≥ 1` the single-scale propagator of the reference model
(GMT20 (4.3), split into dyadic shells) satisfies, at EVERY scale
`h ∈ ℤ` and with constants independent of `L`, `h` and the UV cutoff:

* a Gram representation with squared vector norms at most `1000·2^h`
 (`referenceIR_finiteShell_gram`);
* the stretched-exponential pointwise bound `C 2^h e^{-a√(2^h‖x‖)}` on the central cell
 (`referenceIR_finiteShell_decay`);
* the scale-adapted weighted `L¹` bound `C 2^{-h}` (`referenceIR_finiteShell_scaled_mass`);
* the BBF residual-determinant and marked-coefficient bounds
 (`referenceIR_torusShellResidualIntegral_le`, `referenceIR_torusShellMarkedCoefficient_le`).

The key observation is that the shell at scale `h` is EMPTY on the torus unless `1 < L 2^h`
(`referenceIR_one_lt_scale_of_shellCutoff_ne_zero`): every antiperiodic momentum has sup-norm at
least `π/L`, while a nonzero shell is supported in `|p| < 2^{h+1}`. Hence the infrared bottom
scale `j_L` needs no separate hypothesis, and the UV counting and decay estimates
(`referenceUV_finiteShell_gram`, `referenceUV_finiteShell_decay`), which only used `1 ≤ L 2^h`,
extend to all scales. These are the standard single-scale bounds of the fermionic multiscale
analysis (Gawędzki–Kupiainen, Commun. Math. Phys. 102 (1985); Benfatto–Gallavotti–Procacci–Scoppola,
Commun. Math. Phys. 160 (1994), arXiv:cond-mat/9310023; GMT17, arXiv:1406.7710, §6.1,
(6.30)–(6.32)), here on the GMT20 finite torus (arXiv:1904.07526, §4).
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open Grassmann

/-! ### Empty shells below the torus scale -/

/-- Every antiperiodic torus momentum has sup-norm at least `π/L`. -/
theorem referenceIR_pi_div_le_shellMomentum_norm (L : ℝ) (hL : 0 < L) (k : ℤ × ℤ) :
    Real.pi / L ≤ momentumNorm (referenceDensityShellMomentum L k) := by
  refine le_trans ?_ (momentumProductNorm_le _)
  refine le_trans ?_ (norm_fst_le _)
  have hhalf : (1 / 2 : ℝ) ≤ |(k.1 : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 k.1 with h0 | h0
    · have : (0 : ℝ) ≤ k.1 := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (k.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr h0
      rw [abs_of_neg (by linarith)]
      linarith
  have hfst : (referenceDensityShellMomentum L k).1 = 2 * Real.pi / L * ((k.1 : ℝ) + 1 / 2) := by
    simp [referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate]
  rw [hfst, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / L)]
  calc
    Real.pi / L = 2 * Real.pi / L * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- **Empty shells.** A shell weight that is nonzero at some torus mode forces `1 < L 2^h`. -/
theorem referenceIR_one_lt_scale_of_shellCutoff_ne_zero (L : ℝ) (hL : 0 < L) (h : ℤ)
    (k : ℤ × ℤ) (hk : referenceDensityShellCutoff L h k ≠ 0) :
    1 < L * (2 : ℝ) ^ h := by
  obtain ⟨-, hup⟩ := referenceDensityShellCutoff_ne_zero_support L h k hk
  have hlt := lt_of_le_of_lt (referenceIR_pi_div_le_shellMomentum_norm L hL k) hup
  rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), div_lt_iff₀ hL] at hlt
  nlinarith [Real.pi_gt_three]

/-- A shell with `L 2^h ≤ 1` vanishes identically on the torus. -/
theorem referenceIR_finiteShellKernel_eq_zero (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ)
    (ω : Bool) (hs : L * (2 : ℝ) ^ h ≤ 1) (x : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel L hL N h ω x = 0 := by
  unfold referenceDensityFiniteTorusShellKernel
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  have hz : referenceDensityShellCutoff L h k.1 = 0 := by
    by_contra hne
    exact absurd (referenceIR_one_lt_scale_of_shellCutoff_ne_zero L hL h k.1 hne) (not_lt.mpr hs)
  simp [referenceDensityShellPropagator, hz]

/-! ### Gram representation at every scale -/

/-- The Gram representation of the UV shell (`referenceUV_finiteShell_gram`) under the weaker
scale hypothesis `1 ≤ L 2^j` in place of `0 ≤ j`. -/
theorem referenceIR_finiteShell_gram_of_one_le (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (j : ℤ) (hLs : 1 ≤ L * (2 : ℝ) ^ j) (ω : Bool) :
    let μ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, referenceDensityFiniteTorusShellKernel L hL M j ω (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ 1000 * (2 : ℝ)^j) ∧
      (∀ y, ‖B y‖^2 ≤ 1000 * (2 : ℝ)^j) := by
  dsimp only
  let S := referenceUV_shellActive L hL M j
  let p := fun k : ReferenceDensityRetainedMode L hL M => referenceDensityShellMomentum L k.1
  let m := referenceDensityShellProfilePropagator j ω
  let s : ℝ := (2 : ℝ)^j
  have hs : 0 < s := by dsimp [s]; positivity
  have hm (k : ReferenceDensityRetainedMode L hL M) :
      m (p k) = referenceDensityShellPropagator L j ω k.1 := rfl
  have hcap : ∀ k ∈ S, ‖m (p k)‖ ≤ (2 : ℝ) ^ (-(j - 1)) := by
    intro k hk
    rw [hm]
    have hk' := (Finset.mem_filter.mp hk).2
    simpa [hk'] using referenceDensityShellPropagator_norm_le_of_cutoff L hL j ω k.1
  obtain ⟨A, B, hi, hA, hB⟩ := infraredDiscreteGram_bound S p ((L^2)⁻¹)
    ((2 : ℝ)^(-(j-1))) (by positivity) m hcap
  have hcard : (S.card : ℝ) ≤ 100 * ((L * (2*s))^2 + 1) := by
    have hn : S.card ≤ (referenceDensityShiftedLatticeBall L ((2 : ℝ)^(j+1))).ncard := by
      have hz (k : ℤ × ℤ) : k + (0, 0) = k := by ext <;> simp
      simpa [S, referenceUV_shellActive, hz] using
        referenceDensityShellActiveModes_card_le L hL₁ hL M j (0, 0)
    have hn' := referenceDensityShiftedLatticeBall_ncard_le L ((2 : ℝ)^(j+1)) hL₁ (by positivity)
    have he : (2 : ℝ)^(j+1) = 2*s := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    have hcast : (S.card : ℝ) ≤
        ((referenceDensityShiftedLatticeBall L ((2 : ℝ)^(j+1))).ncard : ℝ) := by
      exact_mod_cast hn
    exact hcast.trans (by simpa only [he] using hn'.2)
  have hscale : (2 : ℝ)^(-(j-1)) = 2/s := by
    rw [show -(j-1) = 1-j by omega, zpow_sub₀ (by norm_num), zpow_one]
  have hconst : (L^2)⁻¹ * (S.card : ℝ) * (2 : ℝ)^(-(j-1)) ≤ 1000*s := by
    have hsq : 1 ≤ (L*s)^2 := one_le_pow₀ hLs
    calc
      _ ≤ (L^2)⁻¹ * (500*(L*s)^2) * (2/s) := by
        rw [hscale]
        gcongr
        nlinarith only [hcard, hsq]
      _ = _ := by field_simp; ring
  refine ⟨fun x => A (-x), fun y => B (-y), ?_,
    fun x => (hA (-x)).trans hconst, fun y => (hB (-y)).trans hconst⟩
  intro x y
  rw [← hi]
  have hphase (k : ReferenceDensityRetainedMode L hL M) :
      Complex.I * (momentumPairing (p k) (-x - -y) : ℂ) =
        referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase momentumPairing p
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  simp_rw [hphase, hm]
  unfold referenceDensityFiniteTorusShellKernel
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1
  simp only [S, referenceUV_shellActive, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : referenceDensityShellCutoff L j k.1 ≠ 0
  · simp [hk, mul_comm]
  · have hz : referenceDensityShellCutoff L j k.1 = 0 := not_ne_iff.mp hk
    simp [referenceDensityShellPropagator, hz]

/-- **IR1, Gram.** At EVERY scale `j ∈ ℤ` (infrared scales included) and every torus side
`L ≥ 1`, the single-scale shell kernel has a Gram representation with squared vector norms at
most `1000·2^j`; the constant is independent of `L`, `j` and the cutoff `M`. -/
theorem referenceIR_finiteShell_gram (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (j : ℤ) (ω : Bool) :
    let μ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, referenceDensityFiniteTorusShellKernel L hL M j ω (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ 1000 * (2 : ℝ)^j) ∧
      (∀ y, ‖B y‖^2 ≤ 1000 * (2 : ℝ)^j) := by
  rcases le_or_gt (L * (2 : ℝ) ^ j) 1 with hs | hs
  · dsimp only
    refine ⟨fun _ => 0, fun _ => 0, fun x y => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [referenceIR_finiteShellKernel_eq_zero L hL M j ω hs, inner_zero_left]
    · have h0 : (0 : ℝ) ≤ 1000 * (2 : ℝ) ^ j := by positivity
      simpa using h0
    · have h0 : (0 : ℝ) ≤ 1000 * (2 : ℝ) ^ j := by positivity
      simpa using h0
  · exact referenceIR_finiteShell_gram_of_one_le L hL hL₁ M j hs.le ω

/-! ### Pointwise decay and the scale-adapted weighted mass at every scale -/

/-- **IR1, decay.** At every scale `h ≤ N` (infrared scales included), uniformly in the torus
side, the shell kernel on the central cell obeys `‖g^{(h)}(x)‖ ≤ C 2^h e^{-a√(2^h‖x‖)}`. -/
theorem referenceIR_finiteShell_decay :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (ω : Bool) (x : ℝ × ℝ),
        h ≤ N → ‖x‖ ≤ L / 2 →
        ‖referenceDensityFiniteTorusShellKernel L hL N h ω x‖ ≤
          C * (2 : ℝ) ^ h * Real.exp (-a * Real.sqrt ((2 : ℝ) ^ h * ‖x‖)) := by
  obtain ⟨C, a, hC, ha, hdec⟩ := referenceUV_finiteShell_decay 1 one_pos
  refine ⟨C, a, hC, ha, fun L hL N h ω x hh hx => ?_⟩
  rcases le_or_gt (L * (2 : ℝ) ^ h) 1 with hs | hs
  · rw [referenceIR_finiteShellKernel_eq_zero L hL N h ω hs, norm_zero]
    positivity
  · exact hdec L hL N h ω x hh hs.le hx

private theorem referenceIR_planar_weight_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := fun t : ℝ => (1 + t)^2 * Real.exp (-a * Real.sqrt t))]
  have hint (n : ℕ) : IntegrableOn
      (fun t : ℝ => t ^ n * Real.exp (-a * Real.sqrt t)) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (n : ℝ))
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) ha)
  have hsum := (hint 1).add (((hint 2).const_mul 2).add (hint 3))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, hdim, Nat.reduceSub, pow_one, smul_eq_mul]
  ring

/-- **IR1, weighted mass.** At every scale `h ≤ N`, uniformly in the torus side, the shell
kernel has scale-adapted weighted mass `∫_{cell} ‖g^{(h)}‖ (1+2^h‖x‖)² e^{2κ√(2^h‖x‖)} ≤ C 2^{-h}`
for every `κ ≤ κ₀`. -/
theorem referenceIR_finiteShell_scaled_mass :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (ω : Bool) (κ : ℝ),
        h ≤ N → κ ≤ κ₀ →
        (∫ x : ℝ × ℝ in Metric.closedBall 0 (L / 2),
          ‖referenceDensityFiniteTorusShellKernel L hL N h ω x‖ *
            ((1 + (2 : ℝ) ^ h * ‖x‖)^2 *
              Real.exp (2 * κ * Real.sqrt ((2 : ℝ) ^ h * ‖x‖)))) ≤ C * (2 : ℝ) ^ (-h) := by
  obtain ⟨C₀, a, hC₀, ha, hdec⟩ := referenceIR_finiteShell_decay
  let G := fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-(a / 2) * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := referenceIR_planar_weight_integrable (a / 2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨a / 4, C₀ * (I + 1), by positivity, by positivity, ?_⟩
  intro L hL N h ω κ hh hκ
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  let P := fun x : ℝ × ℝ => ‖referenceDensityFiniteTorusShellKernel L hL N h ω x‖ *
    ((1 + s * ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt (s * ‖x‖)))
  let B := Metric.closedBall (0 : ℝ × ℝ) (L / 2)
  have hcont : Continuous P := by
    unfold P referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hP : IntegrableOn P B := hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hM : Integrable (fun x : ℝ × ℝ => C₀ * s * G (s • x)) :=
    ((hG.comp_smul hs.ne').const_mul _)
  have hdom (x : ℝ × ℝ) (hx : x ∈ B) : P x ≤ C₀ * s * G (s • x) := by
    have hx' : ‖x‖ ≤ L / 2 := by simpa [B, dist_zero_right] using hx
    have hexp : 2 * κ * Real.sqrt (s * ‖x‖) ≤ (a / 2) * Real.sqrt (s * ‖x‖) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc
      P x ≤ (C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖))) *
          ((1 + s * ‖x‖)^2 * Real.exp ((a / 2) * Real.sqrt (s * ‖x‖))) := by
        unfold P
        gcongr
        · exact hdec L hL N h ω x hh hx'
      _ = C₀ * s * G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [show -((a / 2)) * Real.sqrt (s * ‖x‖) =
          -a * Real.sqrt (s * ‖x‖) + (a / 2) * Real.sqrt (s * ‖x‖) by ring, Real.exp_add]
        ring
  change (∫ x in B, P x) ≤ _
  calc
    _ ≤ ∫ x in B, C₀ * s * G (s • x) :=
      setIntegral_mono_on hP hM.integrableOn measurableSet_closedBall hdom
    _ ≤ ∫ x, C₀ * s * G (s • x) :=
      setIntegral_le_integral hM (Filter.Eventually.of_forall fun _ => by dsimp [G]; positivity)
    _ = C₀ * I * s⁻¹ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C₀ * s * ((s ^ 2)⁻¹ * I) = _
      field_simp
    _ ≤ _ := by
      rw [zpow_neg]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-! ### The BBF residual determinant and marked coefficient at every scale -/

/-- The occurrence Gram representation (`referenceUV_torusShellOccurrence_gram`) at every
scale `j ∈ ℤ`: opposite chiralities occupy orthogonal copies of the same Gram space. -/
theorem referenceIR_torusShellOccurrence_gram
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    let ρ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 ρ)
    let R := Real.sqrt (1000 * (2 : ℝ)^j)
    ∃ U V : Fin m → H,
      referenceUV_torusOccurrenceCovariance L hL M (j-1) 1 χ ψ x y =
        Matrix.of (fun i k => ⟪U i, V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ R) ∧ (∀ i, ‖V i‖ ≤ R) := by
  classical
  intro ρ H R
  choose A B hpair hA hB using referenceIR_finiteShell_gram L hL hL₁ M j
  let U : Fin m → H := fun i => PiLp.single 2 (χ i) (A (χ i) (x i))
  let V : Fin m → H := fun i => PiLp.single 2 (ψ i) (-B (ψ i) (y i))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R^2 = 1000 * (2 : ℝ)^j := Real.sq_sqrt (by positivity)
  refine ⟨U, V, ?_, ?_, ?_⟩
  · ext i k
    have hij : referenceUV_spatialBand L hL M (j-1) 1 (χ i) (x i-y k) =
        referenceDensityFiniteTorusShellKernel L hL M j (χ i) (x i-y k) := by
      simp [referenceUV_spatialBand]
    have hp (ω) : referenceDensityFiniteTorusShellKernel L hL M j ω (x i-y k) =
        ⟪A ω (x i), B ω (y k)⟫_ℂ := hpair ω _ _
    simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hij, hp]
    rw [PiLp.inner_apply (f := fun _ : Bool => Lp ℂ 2 ρ) (U i) (V k)]
    cases hc : χ i <;> cases hd : ψ k <;>
      simp [U, V, hc, hd, PiLp.single_apply]
  · intro i
    have hu : ‖U i‖ = ‖A (χ i) (x i)‖ :=
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 ρ) (χ i) _
    rw [hu]
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hsq]
    exact hA (χ i) (x i)
  · intro i
    have hv : ‖V i‖ = ‖-B (ψ i) (y i)‖ :=
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 ρ) (ψ i) _
    rw [hv, norm_neg]
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hsq]
    exact hB (ψ i) (y i)

/-- **IR1, residual determinant.** The integrated residual BBF determinant of a single-scale
shell history pays one Gram factor `1000·2^j` per uncontracted pair, at every scale `j ∈ ℤ`,
uniformly in `L ≥ 1`, the cutoff and the positions (collisions included). -/
theorem referenceIR_torusShellResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let C := referenceUV_torusOccurrenceCovariance L hL M (j-1) 1 χ ψ x y
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤
      (1000 * (2 : ℝ)^j)^(m-S.toList.length) := by
  intro C
  obtain ⟨u, v, hC, hu, hv⟩ := referenceIR_torusShellOccurrence_gram L hL hL₁ M j χ ψ x y
  change C = _ at hC
  rw [hC]
  let R := Real.sqrt (1000 * (2 : ℝ)^j)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R*R = 1000 * (2 : ℝ)^j := Real.mul_self_sqrt (by positivity)
  have h1 := firstTreeResidualIntegral_le S b w u v H
  refine h1.trans ?_
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ (∏ _ : Fin (m - S.toList.length), R) *
        (∏ _ : Fin (m - S.toList.length), R) :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu _))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv _))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by simp [← mul_pow, hsq]

/-- **IR1, marked BBF coefficient.** The signed BBF coefficient of a single-scale shell is
bounded by its tree-line covariances times one Gram factor `1000·2^j` per residual pair, at
every scale `j ∈ ℤ`, uniformly in `L ≥ 1` and the cutoff. -/
theorem referenceIR_torusShellMarkedCoefficient_le
    {V : Type*} [Fintype V] [LinearOrder V] {m d t : ℕ}
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (a : GaussianOccurrenceFamily V (m+m+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let C := referenceUV_torusOccurrenceCovariance L hL M (j-1) 1 χ ψ x y
    ‖gaussianMarkedTreeCoefficient a id id e C u‖ ≤
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.blackVertex a.whiteVertex,
        (‖contractionCovarianceProduct C H‖ * (1000 * (2 : ℝ)^j)^(m-S.toList.length)) *
          ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ := by
  classical
  intro C
  have hwick : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold gaussianMarkedTreeCoefficient
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  have hH : ‖(contractionHistorySign H : ℂ)‖ = 1 :=
    firstTree_unitSign_norm (contractionHistorySign H)
  simp only [Matrix.submatrix_id_id, map_smul, norm_smul, norm_mul, hwick, hH, mul_one, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (referenceIR_torusShellResidualIntegral_le L hL hL₁ M j χ ψ x y S a.blackVertex
      a.whiteVertex H)
    (norm_nonneg _)

end TiltedIsing.Impl.RG
