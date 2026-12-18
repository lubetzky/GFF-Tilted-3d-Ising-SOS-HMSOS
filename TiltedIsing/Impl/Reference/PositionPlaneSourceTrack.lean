-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
public import TiltedIsing.Impl.Reference.NativeComplexDisc
import Mathlib.Tactic

/-! # The uniform size of the normalized one-source plane remainder

The one-source sector of the plane track carries the prescribed marked
contact, whose amplitude `σ_k = ‖nativePositionMarkedContactAmplitude‖`
at physical depth `j₀ + k` is of order one and follows the density
history; it is not small in `‖g‖`. As in the source (`thm:sharp-source-flow`, where the density is normalized by `ρ_ω^j`),
the remainder is bounded relative to that amplitude: under the
consecutive amplitude ratio guard `σ_k ≤ 11/10·σ_{k+1}`, the irrelevant
and relevant one-source masses of the plane track stay below `B·σ_j`
at every depth, on one disc chosen before the chart, the coupling, the
chirality, the initial depth and the seed. The contraction of the
remainder is `11/10·(3/5 + 11/40 + 1/40) = 99/100`. The ratio guard follows
from the multiplier normalization of R1 (`ComplexHalfRateOn`) on a small
disc together with a ratio guard on the native divisor. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem ennreal_ofReal_sourceStep_eq (c₁ c₂ c₃ c₄ x y e : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) :
    ENNReal.ofReal c₁ * ENNReal.ofReal x + ENNReal.ofReal c₂ * ENNReal.ofReal y +
        ENNReal.ofReal c₃ * (ENNReal.ofReal x + ENNReal.ofReal y) +
        ENNReal.ofReal c₄ * (ENNReal.ofReal x + ENNReal.ofReal y) * ENNReal.ofReal e =
      ENNReal.ofReal (c₁*x + c₂*y + c₃*(x+y) + c₄*(x+y)*e) := by
  rw [← ENNReal.ofReal_add hx hy, ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂,
    ← ENNReal.ofReal_mul h₃, ← ENNReal.ofReal_mul h₄, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> positivity

/-- **The density ratio from the R1 normalization.** If the density
history is multiplier-normalized on a disc (`q_k = b·ρ^k·(1+e_k)` with
`‖ρ-1‖, ‖e_k‖ ≤ C‖g‖`), then on the smaller disc `C‖g‖ ≤ 1/200`
consecutive densities satisfy `‖q_k‖ ≤ 41/40·‖q_{k+1}‖`. -/
theorem ComplexHalfRateOn.norm_le_succ {ι : Type*} {q : ι → ℂ → ℕ → ℂ} {r C : ℝ}
    {rho : ι → ℂ → ℂ} (h : ComplexHalfRateOn q r C rho) (i : ι) {g : ℂ}
    (hg : g ∈ Metric.ball (0 : ℂ) r) (hsmall : C * ‖g‖ ≤ 1/200) (k : ℕ) :
    ‖q i g k‖ ≤ 41/40 * ‖q i g (k+1)‖ := by
  obtain ⟨-, -, -, hD⟩ := h i
  obtain ⟨-, -, hρ1, b, -, -, e, he⟩ := hD g hg
  have hdec (n : ℕ) : decay (1/2) ^ n ≤ 1 :=
    pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le
  have hCg : 0 ≤ C * ‖g‖ := by
    have := (norm_nonneg _).trans (he 0).2
    have h1 : decay (1/2) ^ 0 = 1 := pow_zero _
    rw [h1, mul_one] at this
    exact this
  have hesmall (n : ℕ) : ‖e n‖ ≤ 1/200 :=
    ((he n).2.trans (mul_le_of_le_one_right hCg (hdec n))).trans hsmall
  have hρ : 199/200 ≤ ‖rho i g‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖rho i g‖ + ‖rho i g - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖rho i g - (rho i g - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_one] at h1
    linarith
  have hup : ‖1 + e k‖ ≤ 201/200 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hesmall k])
  have hlow : 199/200 ≤ ‖1 + e (k+1)‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + e (k+1)‖ + ‖e (k+1)‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 + e (k+1)) - e (k+1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_one] at h1
    linarith [hesmall (k+1)]
  rw [(he k).1, (he (k+1)).1, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, pow_succ]
  have hP : 0 ≤ ‖b‖ * ‖rho i g‖ ^ k := by positivity
  have hρ0 : 0 ≤ ‖rho i g‖ := norm_nonneg _
  calc ‖b‖ * ‖rho i g‖ ^ k * ‖1 + e k‖ ≤ ‖b‖ * ‖rho i g‖ ^ k * (201/200) :=
        mul_le_mul_of_nonneg_left hup hP
    _ ≤ ‖b‖ * ‖rho i g‖ ^ k * (41/40 * ((199/200) * (199/200))) :=
        mul_le_mul_of_nonneg_left (by norm_num) hP
    _ ≤ ‖b‖ * ‖rho i g‖ ^ k * (41/40 * (‖rho i g‖ * ‖1 + e (k+1)‖)) := by
        gcongr
    _ = _ := by ring

/-- The marked contact amplitude ratio from the density ratio and the
native divisor ratio, when the initial outgoing density does not vanish. -/
theorem nativePositionMarkedContactAmplitude_norm_le_succ (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (k : ℕ) (h0 : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (hq : ‖packet7C3ComplexDensity D g k w‖ ≤ 41/40 * ‖packet7C3ComplexDensity D g (k+1) w‖)
    (hdiv : ‖nativeDivisor D g k‖ ≤ 41/40 * ‖nativeDivisor D g (k+1)‖) :
    ‖nativePositionMarkedContactAmplitude D g w k‖ ≤
      11/10 * ‖nativePositionMarkedContactAmplitude D g w (k+1)‖ := by
  have hOut (n : ℕ) : packet7C3ComplexOutgoingDensity D g n w =
      packet7C3ComplexDensity D g n w * packet7C3ComplexOutgoingDensity D g 0 w := by
    unfold packet7C3ComplexDensity
    field_simp
  unfold nativePositionMarkedContactAmplitude
  rw [hOut k, hOut (k+1)]
  simp only [norm_div, norm_mul]
  set c := ‖(((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)‖
  set o := ‖packet7C3ComplexOutgoingDensity D g 0 w‖
  have hc : 0 ≤ c := norm_nonneg _
  have ho : 0 ≤ o := norm_nonneg _
  have h1 : ‖nativeDivisor D g k‖ * (‖packet7C3ComplexDensity D g k w‖ * o) ≤
      11/10 * (‖nativeDivisor D g (k+1)‖ * (‖packet7C3ComplexDensity D g (k+1) w‖ * o)) := by
    have hm := mul_le_mul hdiv hq (norm_nonneg _) (by positivity)
    have h2 : 41/40 * ‖nativeDivisor D g (k+1)‖ * (41/40 * ‖packet7C3ComplexDensity D g (k+1) w‖) ≤
        11/10 * (‖nativeDivisor D g (k+1)‖ * ‖packet7C3ComplexDensity D g (k+1) w‖) := by
      have : 0 ≤ ‖nativeDivisor D g (k+1)‖ * ‖packet7C3ComplexDensity D g (k+1) w‖ := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right (hm.trans h2) ho
    calc _ = ‖nativeDivisor D g k‖ * ‖packet7C3ComplexDensity D g k w‖ * o := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h1 hc

/-- **X4, one-source sector: the uniform size of the normalized plane
remainder.** Constants `θ Γ κ₀` come from the member; then `κ`, the
degree weight `ρ` (with `16√Γ ≤ ρ` and unary factor at most `1/4`), the
quartic guard constant `Q` and the seed constant `B₀` are fixed; then one
constant `B` and one disc radius `δ` are chosen, before the chart, the
coupling, the chirality, the initial depth, the seed labels and the seed.
Along the run guards (step ratio at most `1/2`, inverse ordinary output
normalization and inverse divisor at most `17/16`), the prefix guard on
the prescribed running quartic, and the ratio guard
`σ_k ≤ 11/10·σ_{k+1}` on the marked contact amplitude
`σ_k = ‖nativePositionMarkedContactAmplitude D g w (j₀+k)‖`, the
irrelevant and the relevant one-source masses of the plane track at
depth `j ≤ J` are at most `B·σ_j`; the bound at depth `j` consumes only
the guards of the steps `k < j` (prefix form). -/
theorem selectedPositionPlaneTrack_sourceRemainder_le_upTo
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B₀ : ℝ, 0 ≤ Q → 0 ≤ B₀ →
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2)
      (J : ℕ),
      let D := packet7C3SelectedChart P i
      let σ (k : ℕ) := ‖nativePositionMarkedContactAmplitude D g w (j₀+k)‖
      ‖g‖ < δ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ k < J, ‖nativeStepRatio D g (j₀+k)‖ ≤ 1/2) →
      (∀ k < J, ‖((packet7C3NativeOrdinaryHistory D g).normalization (j₀+k))⁻¹‖ ≤ 17/16) →
      (∀ k < J, ‖(nativeDivisor D g (j₀+k))⁻¹‖ ≤ 17/16) →
      (∀ k < J, ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (j₀+k+1)).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) →
      (∀ k < J, σ k ≤ 11/10 * σ (k+1)) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 1 seed ≤ ENNReal.ofReal (B₀ * σ 0) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 1 seed ≤ ENNReal.ofReal (B₀ * σ 0) →
      ∀ j ≤ J, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (B * σ j) ∧
        nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (B * σ j) := by
  obtain ⟨θo, Γo, κo, hθo, hΓo, hκo, hOrd⟩ := selectedPositionPlaneTrack_ordinaryRemainder_le_upTo P
  obtain ⟨θ, Γs, κs, hθ, hΓs, hκs, hStep⟩ := selectedPositionPlaneShell_sourceRemainder_step P
  refine ⟨max Γo Γs, min κo κs, hΓo.trans (le_max_left _ _), lt_min hκo hκs, ?_⟩
  intro κ hκ hcap ρ hρ hρΓ hUnaryFactor Q B₀ hQ hB₀
  have hCr : 0 ≤ nativePositionPlaneTrimConstant κ := nativePositionPlaneTrimConstant_nonneg κ
  have hρΓo : 16 * Real.sqrt Γo ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) (by norm_num)).trans hρΓ
  have hρΓs : 16 * Real.sqrt Γs ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) (by norm_num)).trans hρΓ
  have hUFo : 512*Γo/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 := by
    refine le_trans ?_ hUnaryFactor
    gcongr
    exact le_max_left _ _
  obtain ⟨Ao, δo, hAo, hδo, hOrdB⟩ := hOrd κ hκ (hcap.trans (min_le_left _ _)) ρ hρ hρΓo hUFo
    Q B₀ hQ hB₀
  let Cr := nativePositionPlaneTrimConstant κ
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = max B₀ (ρ^2) := ⟨_, rfl⟩
  have hK : 0 ≤ K := hK_def ▸ le_max_of_le_left hB₀
  have hB₀K : B₀ ≤ K := hK_def ▸ le_max_left _ _
  have hρK : ρ^2 ≤ K := hK_def ▸ le_max_right _ _
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = 110 * (32*Cr + 1) * K + B₀ + 1 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hB_def]; positivity
  have hKB : K ≤ B := by
    have : K ≤ 110 * (32*Cr + 1) * K := le_mul_of_one_le_left hK (by nlinarith)
    rw [hB_def]
    linarith
  let δ := min δo (1 / (5120 * (Cr + 1) * (θ + 1) * (Ao + 1)))
  have hδ : 0 < δ := lt_min hδo (by positivity)
  refine ⟨B, δ, hB, hδ, ?_⟩
  intro i g w j₀ base seed J D σ hg hDirs hz hN hd hq hσ hIrr0 hRel0 hIrrS0 hRelS0
  set t := ‖g‖ with ht_def
  have ht : 0 ≤ t := norm_nonneg g
  have hσnn (k : ℕ) : 0 ≤ σ k := norm_nonneg _
  have hOrdJ := hOrdB i g w j₀ base seed J (hg.trans_le (min_le_left _ _)) hDirs hz hN hq hIrr0 hRel0
  -- smallness of the ordinary activity
  have ht' : t * (5120 * (Cr + 1) * (θ + 1) * (Ao + 1)) ≤ 1 := by
    have h1 : t ≤ 1 / (5120 * (Cr + 1) * (θ + 1) * (Ao + 1)) := hg.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    exact h1
  have hε : 64 * Cr * θ * (2 * Ao * t) ≤ 1/40 := by
    have h2 : 64 * Cr * θ * (2 * Ao * t) ≤ t * (5120 * (Cr + 1) * (θ + 1) * (Ao + 1)) / 40 := by
      have : 0 ≤ Cr * θ * Ao * t := by positivity
      nlinarith [mul_nonneg (mul_nonneg hCr hθ.le) ht, mul_nonneg (mul_nonneg hCr hAo.le) ht,
        mul_nonneg (mul_nonneg hθ.le hAo.le) ht, mul_nonneg hCr ht, mul_nonneg hθ.le ht,
        mul_nonneg hAo.le ht]
    linarith
  have hθsmall : θ * (2 * Ao * t) ≤ 1/2 := by
    have h2 : θ * (2 * Ao * t) ≤ t * (5120 * (Cr + 1) * (θ + 1) * (Ao + 1)) / 2 := by
      nlinarith [mul_nonneg (mul_nonneg hCr hθ.le) ht, mul_nonneg (mul_nonneg hCr hAo.le) ht,
        mul_nonneg (mul_nonneg hθ.le hAo.le) ht, mul_nonneg hCr ht, mul_nonneg hθ.le ht,
        mul_nonneg hAo.le ht, mul_nonneg (mul_nonneg (mul_nonneg hCr hθ.le) hAo.le) ht]
    linarith
  have hu : 512 * Γs / (24/25*ρ)^2 * Cr ≤ 11/40 := by
    have h1 : 512 * Γs / (24/25*ρ)^2 * Cr = 625/576 * (512 * Γs / ρ^2 * Cr) := by
      field_simp
      ring
    have h2 : 512 * Γs / ρ^2 * Cr ≤ 1/4 := by
      refine le_trans ?_ hUnaryFactor
      gcongr
      exact le_max_right _ _
    rw [h1]
    linarith
  have hReal (x y e : ℝ) (σ₀ σ₁ : ℝ) (hσ₀ : 0 ≤ σ₀) (hσ₁ : σ₀ ≤ 11/10 * σ₁)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (hxB : x ≤ B * σ₀) (hyK : y ≤ K * σ₀)
      (he' : 64 * Cr * θ * e ≤ 1/40) :
      3/5 * x + 32 * Cr * y + 11/40 * (x + y) + 64 * Cr * θ * (x + y) * e ≤ B * σ₁ := by
    have h1 : 3/5 * x + 32 * Cr * y + 11/40 * (x + y) + 64 * Cr * θ * (x + y) * e ≤
        9/10 * x + (32 * Cr + 1) * y := by
      have : 64 * Cr * θ * (x + y) * e ≤ 1/40 * (x + y) := by
        have := mul_le_mul_of_nonneg_left he' (add_nonneg hx hy)
        linarith
      linarith
    have h2 : 9/10 * x + (32 * Cr + 1) * y ≤ (9/10 * B + (32 * Cr + 1) * K) * σ₀ := by
      have := mul_le_mul_of_nonneg_left hyK (by positivity : (0 : ℝ) ≤ 32 * Cr + 1)
      calc 9/10 * x + (32 * Cr + 1) * y ≤ 9/10 * (B * σ₀) + (32 * Cr + 1) * (K * σ₀) :=
            add_le_add (by linarith) this
        _ = _ := by ring
    have h3 : (9/10 * B + (32 * Cr + 1) * K) * σ₀ ≤
        (9/10 * B + (32 * Cr + 1) * K) * (11/10 * σ₁) :=
      mul_le_mul_of_nonneg_left hσ₁ (by positivity)
    have h4 : (9/10 * B + (32 * Cr + 1) * K) * (11/10) ≤ B := by
      have hb : 110 * ((32 * Cr + 1) * K) ≤ B := by rw [hB_def]; linarith
      have hz : 0 ≤ (32 * Cr + 1) * K := by positivity
      linarith
    have hσ₁' : 0 ≤ σ₁ := by linarith
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ = (9/10 * B + (32 * Cr + 1) * K) * (11/10) * σ₁ := by ring
      _ ≤ B * σ₁ := mul_le_mul_of_nonneg_right h4 hσ₁'
  have e₁ : (3/5 : ℝ≥0∞) = ENNReal.ofReal (3/5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e₂ : (32 : ℝ≥0∞) * ENNReal.ofReal Cr = ENNReal.ofReal (32*Cr) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have e₄ : (64 : ℝ≥0∞) * ENNReal.ofReal Cr * ENNReal.ofReal θ = ENNReal.ofReal (64*Cr*θ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]; simp
  have key : ∀ j ≤ J, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
        ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
          ENNReal.ofReal (B * σ j) ∧
      nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
        ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
          ENNReal.ofReal (K * σ j) := by
    intro j hjJ
    induction j with
    | zero =>
      refine ⟨hIrrS0.trans (ENNReal.ofReal_le_ofReal ?_),
        hRelS0.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · exact mul_le_mul_of_nonneg_right (hB₀K.trans hKB) (hσnn 0)
      · exact mul_le_mul_of_nonneg_right hB₀K (hσnn 0)
    | succ j ih =>
      have hjk : j < J := hjJ
      obtain ⟨hX, hY⟩ := ih hjk.le
      obtain ⟨hO1, hO2⟩ := hOrdJ j hjk.le
      have hR : (0 : ℝ) < ((2 : ℝ)^(j₀+j))⁻¹ := by positivity
      have hRad : ((2 : ℝ)^(j₀+(j+1)))⁻¹ = ((2 : ℝ)^(j₀+j))⁻¹/2 := by
        rw [← add_assoc, pow_succ, mul_inv, div_eq_mul_inv]
      let T := nativePositionPlaneTrack base D g w j₀ seed j
      let L := (nativePositionTrackLabels base j).2
      have hFinS : nativePositionPlaneIrrelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 1 T +
          nativePositionPlaneRelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 1 T < ⊤ :=
        (add_le_add hX hY).trans_lt
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
      have hFinO : nativePositionPlaneIrrelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 0 T +
          nativePositionPlaneRelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 0 T < ⊤ :=
        (add_le_add hO1 hO2).trans_lt
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
      have hWin : ∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^(j₀+j))⁻¹ • x)
          ∂(T n l).variation) < ⊤ := by
        intro n
        induction n using Fin.cases with
        | zero => exact nativePositionPlane_integral_lt_top_of_mass L κ ρ _ hρ hR 0 T hFinO
        | succ k =>
          have hk : k = 0 := Subsingleton.elim _ _
          subst hk
          exact nativePositionPlane_integral_lt_top_of_mass L κ ρ _ hρ hR 1 T hFinS
      have hEle : nativePositionPlaneIrrelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 0 T +
          nativePositionPlaneRelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 0 T ≤
            ENNReal.ofReal (2 * Ao * t) := by
        calc _ ≤ ENNReal.ofReal (Ao * t) + ENNReal.ofReal (Ao * t) := add_le_add hO1 hO2
          _ = ENNReal.ofReal (2 * Ao * t) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      have hSmall : ENNReal.ofReal θ *
          (nativePositionPlaneIrrelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 0 T +
            nativePositionPlaneRelevantMass L κ ρ ((2 : ℝ)^(j₀+j))⁻¹ 0 T) ≤ 1/2 := by
        calc _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (2 * Ao * t) := mul_le_mul' le_rfl hEle
          _ = ENNReal.ofReal (θ * (2 * Ao * t)) := by rw [← ENNReal.ofReal_mul hθ.le]
          _ ≤ ENNReal.ofReal (1/2) := ENNReal.ofReal_le_ofReal hθsmall
          _ = 1/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      obtain ⟨hI, -, hRl⟩ := hStep i g (j₀+j) (hz j hjk) (hd j hjk) κ hκ (hcap.trans (min_le_right _ _))
        ρ hρ hρΓs L T (nativePositionPrescribedContacts D g w (j₀+j+1))
        (nativePositionTrackLabels_directions_length_le_two base hDirs j) hWin hSmall
      rw [e₁, e₂, e₄] at hI
      rw [hRad]
      constructor
      · refine hI.trans ?_
        calc
          _ ≤ ENNReal.ofReal (3/5) * ENNReal.ofReal (B * σ j) +
              ENNReal.ofReal (32*Cr) * ENNReal.ofReal (K * σ j) +
              ENNReal.ofReal (11/40) * (ENNReal.ofReal (B * σ j) + ENNReal.ofReal (K * σ j)) +
              ENNReal.ofReal (64*Cr*θ) * (ENNReal.ofReal (B * σ j) + ENNReal.ofReal (K * σ j)) *
                ENNReal.ofReal (2 * Ao * t) := by
            gcongr
          _ = ENNReal.ofReal (3/5 * (B * σ j) + 32*Cr * (K * σ j) + 11/40 * (B * σ j + K * σ j) +
                64*Cr*θ * (B * σ j + K * σ j) * (2 * Ao * t)) :=
            ennreal_ofReal_sourceStep_eq _ _ _ _ _ _ _ (by norm_num) (by positivity) (by norm_num)
              (by positivity) (by positivity) (by positivity) (by positivity)
          _ ≤ ENNReal.ofReal (B * σ (j+1)) := ENNReal.ofReal_le_ofReal
            (hReal _ _ _ _ _ (hσnn j) (hσ j hjk) (by positivity) (by positivity) (by positivity)
              le_rfl le_rfl hε)
      · refine hRl.trans ?_
        rw [nativePositionPrescribedMarkedContacts_planeMass D g w (j₀+j+1) κ ρ _ (half_pos hR)]
        calc
          _ = ENNReal.ofReal (ρ^2 * σ (j+1)) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            rfl
          _ ≤ ENNReal.ofReal (K * σ (j+1)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρK (hσnn _))
  intro j hjJ
  obtain ⟨hX, hY⟩ := key j hjJ
  exact ⟨hX, hY.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKB (hσnn j)))⟩

/-- **X4, one-source sector, all depths** (`…_le_upTo` with `J = j`). -/
theorem selectedPositionPlaneTrack_sourceRemainder_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B₀ : ℝ, 0 ≤ Q → 0 ≤ B₀ →
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let σ (k : ℕ) := ‖nativePositionMarkedContactAmplitude D g w (j₀+k)‖
      ‖g‖ < δ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ k, ‖nativeStepRatio D g (j₀+k)‖ ≤ 1/2) →
      (∀ k, ‖((packet7C3NativeOrdinaryHistory D g).normalization (j₀+k))⁻¹‖ ≤ 17/16) →
      (∀ k, ‖(nativeDivisor D g (j₀+k))⁻¹‖ ≤ 17/16) →
      (∀ k, ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (j₀+k+1)).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) →
      (∀ k, σ k ≤ 11/10 * σ (k+1)) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 1 seed ≤ ENNReal.ofReal (B₀ * σ 0) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 1 seed ≤ ENNReal.ofReal (B₀ * σ 0) →
      ∀ j, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (B * σ j) ∧
        nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 1 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (B * σ j) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, h⟩ := selectedPositionPlaneTrack_sourceRemainder_le_upTo P
  refine ⟨Γ, κ₀, hΓ, hκ₀, fun κ hκ hcap ρ hρ hρΓ hU Q B₀ hQ hB₀ => ?_⟩
  obtain ⟨B, δ, hB, hδ, hT⟩ := h κ hκ hcap ρ hρ hρΓ hU Q B₀ hQ hB₀
  refine ⟨B, δ, hB, hδ, ?_⟩
  intro i g w j₀ base seed D σ hg hDirs hz hN hd hq hσ h1 h2 h3 h4 j
  exact hT i g w j₀ base seed j hg hDirs (fun k _ => hz k) (fun k _ => hN k) (fun k _ => hd k)
    (fun k _ => hq k) (fun k _ => hσ k) h1 h2 h3 h4 j le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
