-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityBubbleFormula
public import TiltedIsing.Impl.RG.ReferenceDensityShiftedRiemann
import Mathlib.Tactic

/-!
# Ultraviolet limit of the torus bubble

This file develops the finite-cutoff Ward identity used to pass from the bubble to a Riemann sum
on the cutoff transition annulus. The Riemann-sum limit is stated below as the
remaining analytic target; no convergence assumption is built into a definition.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators
open scoped Pointwise
open Filter

private theorem referenceDensityHoneycombCutoff_hasCompactSupport :
    HasCompactSupport honeycombShellCutoff := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 2)
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hdist : 2 < dist q (0 : ℝ × ℝ) := by
    exact lt_of_not_ge (by simpa only [Metric.mem_closedBall] using hq)
  have hnorm : 2 < ‖q‖ := by simpa only [dist_zero_right] using hdist
  have hrad : 2 < momentumNorm q := lt_of_lt_of_le hnorm (momentumProductNorm_le q)
  exact honeycombShellCutoff_zero q hrad.le

private theorem referenceDensityHoneycombCutoff_fderiv_uniformContinuous :
    UniformContinuous (fderiv ℝ honeycombShellCutoff) := by
  have hcont : Continuous (fderiv ℝ honeycombShellCutoff) :=
    honeycombShellCutoff_contDiff.continuous_fderiv (by norm_num)
  have hcompact : HasCompactSupport (fderiv ℝ honeycombShellCutoff) :=
    referenceDensityHoneycombCutoff_hasCompactSupport.fderiv (𝕜 := ℝ)
  exact hcont.uniformContinuous_of_tendsto_cocompact hcompact.is_zero_at_infty

private theorem referenceDensityHoneycombCutoff_centeredDifference_uniform
    (v : ℝ × ℝ) :
    ∀ ε > 0, ∃ η > 0, ∀ δ, 0 < δ → δ < η → ∀ x : ℝ × ℝ,
      |(honeycombShellCutoff (x + δ • v) - honeycombShellCutoff (x - δ • v)) / δ -
        2 * (fderiv ℝ honeycombShellCutoff x) v| < ε := by
  intro ε hε
  let ε' : ℝ := ε / (2 * (‖v‖ + 1))
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨δ₀, hδ₀, hclose⟩ :=
    Metric.uniformContinuous_iff.mp referenceDensityHoneycombCutoff_fderiv_uniformContinuous
      ε' hε'
  refine ⟨δ₀ / (‖v‖ + 1), div_pos hδ₀ (by positivity), ?_⟩
  intro δ hδ hδη x
  let line : ℝ → ℝ := fun t => honeycombShellCutoff (x + t • v)
  let lineDeriv : ℝ → ℝ := fun t => (fderiv ℝ honeycombShellCutoff (x + t • v)) v
  have hlineCont : ContinuousOn line (Set.Icc (-δ) δ) := by
    apply (honeycombShellCutoff_contDiff.continuous.comp ?_).continuousOn
    fun_prop
  have hlineDeriv (t : ℝ) : HasDerivAt line (lineDeriv t) t := by
    have hvec : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v) using 1 <;>
        ext s <;> simp
    have hcut : HasFDerivAt honeycombShellCutoff
        (fderiv ℝ honeycombShellCutoff (x + t • v)) (x + t • v) := by
      exact (honeycombShellCutoff_contDiff.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    simpa only [line, lineDeriv, Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt t hcut hvec
  have hMVT := exists_hasDerivAt_eq_slope line lineDeriv (by linarith) hlineCont
    (fun t ht => hlineDeriv t)
  obtain ⟨c, hc, hslope⟩ := hMVT
  have hcabs : |c| < δ := abs_lt.mpr ⟨by linarith [hc.1], hc.2⟩
  have hdistance : dist (x + c • v) x < δ₀ := by
    rw [dist_eq_norm]
    calc
      ‖(x + c • v) - x‖ = |c| * ‖v‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ < (δ₀ / (‖v‖ + 1)) * (‖v‖ + 1) := by
        have hv : 0 ≤ ‖v‖ := norm_nonneg _
        nlinarith [hcabs, hδη, hδ₀]
      _ = δ₀ := by field_simp
  have hderivClose := hclose hdistance
  have hoperator :
      ‖(fderiv ℝ honeycombShellCutoff (x + c • v) -
          fderiv ℝ honeycombShellCutoff x) v‖ ≤ ε' * ‖v‖ := by
    calc
      _ ≤ ‖fderiv ℝ honeycombShellCutoff (x + c • v) -
          fderiv ℝ honeycombShellCutoff x‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε' * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          (le_of_lt (by simpa [dist_eq_norm] using hderivClose))
          (norm_nonneg _)
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hslope' :
      (honeycombShellCutoff (x + δ • v) - honeycombShellCutoff (x - δ • v)) / δ =
        2 * lineDeriv c := by
    calc
      _ = 2 * ((line δ - line (-δ)) / (δ - (-δ))) := by
        change (honeycombShellCutoff (x + δ • v) -
            honeycombShellCutoff (x - δ • v)) / δ =
          2 * ((honeycombShellCutoff (x + δ • v) -
            honeycombShellCutoff (x + (-δ) • v)) / (δ - (-δ)))
        have hneg : x + (-δ) • v = x - δ • v := by
          rw [neg_smul, sub_eq_add_neg]
        rw [hneg]
        field_simp
        ring
      _ = 2 * lineDeriv c := by rw [← hslope]
  rw [hslope']
  have hrealnorm : |lineDeriv c - (fderiv ℝ honeycombShellCutoff x) v| ≤ ε' * ‖v‖ := by
    have hnorm := hoperator
    simpa [lineDeriv, Real.norm_eq_abs] using hnorm
  rw [show 2 * lineDeriv c - 2 * (fderiv ℝ honeycombShellCutoff x) v =
      2 * (lineDeriv c - (fderiv ℝ honeycombShellCutoff x) v) by ring,
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    2 * |lineDeriv c - (fderiv ℝ honeycombShellCutoff x) v|
      ≤ 2 * (ε' * ‖v‖) := mul_le_mul_of_nonneg_left hrealnorm (by norm_num)
    _ < ε := by
      have hv : 0 ≤ ‖v‖ := norm_nonneg _
      have hratio : ‖v‖ / (‖v‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      calc
        2 * (ε' * ‖v‖) = ε * (‖v‖ / (‖v‖ + 1)) := by
          dsimp [ε']
          field_simp
        _ < ε := by simpa using mul_lt_mul_of_pos_left hratio hε

/-- The centered finite difference of the radial cutoff at mesh 1/(n+1). -/
noncomputable def referenceDensityHoneycombCutoffDifferenceQuotient
    (v : ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  (honeycombShellCutoff (x + (((n + 1 : ℕ) : ℝ)⁻¹) • v) -
    honeycombShellCutoff (x - (((n + 1 : ℕ) : ℝ)⁻¹) • v)) /
      (((n + 1 : ℕ) : ℝ)⁻¹)

/-- The actual profile's centered difference quotients converge uniformly in momentum to its
directional derivative. This is the Taylor input for the ultraviolet transition-annulus Riemann
sum. -/
theorem referenceDensityHoneycombCutoffDifferenceQuotient_eventually_uniform
    (v : ℝ × ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ × ℝ,
      |referenceDensityHoneycombCutoffDifferenceQuotient v n x -
        2 * (fderiv ℝ honeycombShellCutoff x) v| < ε := by
  intro ε hε
  obtain ⟨η, hη, hdiff⟩ :=
    referenceDensityHoneycombCutoff_centeredDifference_uniform v ε hε
  have hevent : ∀ᶠ n : ℕ in atTop, (((n + 1 : ℕ) : ℝ)⁻¹) < η := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hη)
  filter_upwards [hevent] with n hn x
  have hpos : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := by positivity
  simpa [referenceDensityHoneycombCutoffDifferenceQuotient] using
    hdiff (((n + 1 : ℕ) : ℝ)⁻¹) hpos hn x

/-! ### Centered cutoff difference quotient

The Lean statement is

    theorem referenceDensityHoneycombCutoffDifferenceQuotient_eventually_uniform
        (v : ℝ × ℝ) :
        ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ × ℝ,
          |referenceDensityHoneycombCutoffDifferenceQuotient v n x -
            2 * (fderiv ℝ honeycombShellCutoff x) v| < ε

- Profile: honeycombShellCutoff is the smooth radial cutoff fixed by the torus setup.
- Direction: v is the fixed momentum direction; the mesh is 1/(n+1).
- Conclusion: the centered cutoff difference quotient converges uniformly on the full momentum
  plane to its directional derivative.
 -/

private theorem referenceDensityTorusMomentum_add_periodic (L : ℝ) (k p : ℤ × ℤ) :
    referenceDensityTorusMomentum L (k + p) =
      referenceDensityTorusMomentum L k + referenceDensityPeriodicComplexMomentum L p := by
  apply Complex.ext <;>
    simp [referenceDensityTorusMomentum, referenceDensityPeriodicComplexMomentum,
      referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate,
      referenceDensityPeriodicMomentum, Prod.smul_mk] <;> ring

private theorem referenceDensityDiracDispersion_add (L : ℝ) (ω : Bool) (k p : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L (k + p)) =
      referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k) +
        referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) := by
  rw [referenceDensityTorusMomentum_add_periodic]
  cases ω <;> simp [referenceDensityDiracDispersion] <;> ring

/-- Pointwise finite-cutoff Ward identity for two propagator factors. The algebraic cancellation
turns the product of two Dirac denominators into a difference of cutoff terms divided by the
external dispersion. -/
theorem referenceDensityTorusBubble_term_ward (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0))
    (k : ReferenceDensityRetainedMode L hL N) :
    referenceDensityRawPropagatorMultiplier L hL N ω (k.1 + p) *
        referenceDensityRawPropagatorMultiplier L hL N ω k.1 =
      (referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p))⁻¹ *
        ((referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
              referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) -
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
              referenceDensityDiracDispersion ω
                (referenceDensityTorusMomentum L (k.1 + p))) := by
  have hDk := referenceDensityDiracDispersion_ne_zero L hL ω k.1
  have hDkp := referenceDensityDiracDispersion_ne_zero L hL ω (k.1 + p)
  have hDp : referenceDensityDiracDispersion ω
      (referenceDensityPeriodicComplexMomentum L p) ≠ 0 := by
    apply referenceDensityPeriodicDiracDispersion_ne_zero L hL ω hp
  unfold referenceDensityRawPropagatorMultiplier
  rw [referenceDensityCutoffMultiplier_eq_physical]
  simp only [referenceDensityCutoffMultiplier]
  have hsum := referenceDensityDiracDispersion_add L ω k.1 p
  field_simp [hDk, hDkp, hDp]
  rw [hsum]
  ring

/-- The pointwise Ward identity summed over the actual retained carrier. This is the exact finite
cutoff expression from which the translated-support reindexing and transition-annulus limit are
derived. -/
theorem referenceDensityTorusBubble_wardSum (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          ((referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
                referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) -
            (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
                referenceDensityDiracDispersion ω
                  (referenceDensityTorusMomentum L (k.1 + p))) := by
  classical
  let Dp := referenceDensityDiracDispersion ω
    (referenceDensityPeriodicComplexMomentum L p)
  have hDp : Dp ≠ 0 := by
    dsimp [Dp]
    exact referenceDensityPeriodicDiracDispersion_ne_zero L hL ω hp
  unfold referenceDensityTorusBubble
  calc
    Dp * (((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityRawPropagatorMultiplier L hL N ω (k.1 + p) *
            referenceDensityRawPropagatorMultiplier L hL N ω k.1) =
      ((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          Dp * (referenceDensityRawPropagatorMultiplier L hL N ω (k.1 + p) *
            referenceDensityRawPropagatorMultiplier L hL N ω k.1) := by
      rw [← Finset.mul_sum]
      ring
    _ = ((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          ((referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
                referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) -
            (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
                referenceDensityDiracDispersion ω
                  (referenceDensityTorusMomentum L (k.1 + p))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hDk := referenceDensityDiracDispersion_ne_zero L hL ω k.1
      have hDkp := referenceDensityDiracDispersion_ne_zero L hL ω (k.1 + p)
      rw [referenceDensityTorusBubble_term_ward L hL N ω p hp k]
      dsimp [Dp]
      have hDp' : referenceDensityDiracDispersion ω
          (referenceDensityPeriodicComplexMomentum L p) ≠ 0 := by
        simpa [Dp] using hDp
      field_simp [hDp', hDk, hDkp]

/-- Retained antiperiodic modes whose translate by the external periodic momentum also lies in the
cutoff support. This is the precise finite carrier needed for the bubble reindexing. -/
def ReferenceDensityTorusBubbleShiftedSupport (L : ℝ) (hL : 0 < L) (N : ℕ)
    (p : ℤ × ℤ) :=
  {k : ReferenceDensityRetainedMode L hL N //
    referenceDensityCutoffMultiplier L N (k.1 + p) ≠ 0}

/-- Retained modes whose translate in the opposite direction remains in the cutoff support. -/
def ReferenceDensityTorusBubbleReverseShiftedSupport (L : ℝ) (hL : 0 < L) (N : ℕ)
    (p : ℤ × ℤ) :=
  {k : ReferenceDensityRetainedMode L hL N //
    referenceDensityCutoffMultiplier L N (k.1 - p) ≠ 0}

noncomputable instance referenceDensityTorusBubbleShiftedSupportFintype
    (L : ℝ) (hL : 0 < L) (N : ℕ) (p : ℤ × ℤ) :
    Fintype (ReferenceDensityTorusBubbleShiftedSupport L hL N p) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

noncomputable instance referenceDensityTorusBubbleReverseShiftedSupportFintype
    (L : ℝ) (hL : 0 < L) (N : ℕ) (p : ℤ × ℤ) :
    Fintype (ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

/-- Translation by the external periodic mode bijects the two translated retained supports. -/
noncomputable def referenceDensityTorusBubbleSupportShiftEquiv
    (L : ℝ) (hL : 0 < L) (N : ℕ) (p : ℤ × ℤ) :
    ReferenceDensityTorusBubbleShiftedSupport L hL N p ≃
      ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p where
  toFun k :=
    ⟨⟨k.1.1 + p, k.2⟩, by
      change referenceDensityCutoffMultiplier L N ((k.1.1 + p) - p) ≠ 0
      have hk : referenceDensityCutoffMultiplier L N k.1.1 ≠ 0 := by
        exact k.1.2
      simpa using hk⟩
  invFun k :=
    ⟨⟨k.1.1 - p, k.2⟩, by
      change referenceDensityCutoffMultiplier L N ((k.1.1 - p) + p) ≠ 0
      have hk : referenceDensityCutoffMultiplier L N k.1.1 ≠ 0 := by
        exact k.1.2
      simpa using hk⟩
  left_inv := by
    intro k
    apply Subtype.ext
    apply Subtype.ext
    ext <;> simp
  right_inv := by
    intro k
    apply Subtype.ext
    apply Subtype.ext
    ext <;> simp

/-- Reindexing the second Ward term translates exactly between the two finite retained supports.
No infinite or convergence-assuming sum appears in this identity. -/
theorem referenceDensityTorusBubble_reindex_translated_support
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    (∑ k : ReferenceDensityTorusBubbleShiftedSupport L hL N p,
        (referenceDensityCutoffMultiplier L N k.1.1 : ℂ) *
          (referenceDensityCutoffMultiplier L N (k.1.1 + p) : ℂ) /
            referenceDensityDiracDispersion ω
              (referenceDensityTorusMomentum L (k.1.1 + p))) =
      ∑ k : ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p,
        (referenceDensityCutoffMultiplier L N k.1.1 : ℂ) *
          (referenceDensityCutoffMultiplier L N (k.1.1 - p) : ℂ) /
            referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1.1) := by
  let e : ReferenceDensityTorusBubbleShiftedSupport L hL N p ≃
      ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p :=
    referenceDensityTorusBubbleSupportShiftEquiv L hL N p
  let f : ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p → ℂ := fun k =>
    (referenceDensityCutoffMultiplier L N k.1.1 : ℂ) *
      (referenceDensityCutoffMultiplier L N (k.1.1 - p) : ℂ) /
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1.1)
  calc
    _ = ∑ k : ReferenceDensityTorusBubbleShiftedSupport L hL N p, f (e k) := by
      apply Finset.sum_congr rfl
      intro k hk
      change
        (referenceDensityCutoffMultiplier L N k.1.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N (k.1.1 + p) : ℂ) /
              referenceDensityDiracDispersion ω
                (referenceDensityTorusMomentum L (k.1.1 + p)) =
          (referenceDensityCutoffMultiplier L N (e k).1.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N ((e k).1.1 - p) : ℂ) /
              referenceDensityDiracDispersion ω
                (referenceDensityTorusMomentum L (e k).1.1)
      have he : (e k).1.1 = k.1.1 + p := rfl
      rw [he]
      have hsub : (k.1.1 + p) - p = k.1.1 := by
        ext <;> simp
      rw [hsub]
      ring
    _ = ∑ k : ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p, f k :=
      Equiv.sum_comp e f

/-- Summing the finite Ward identity after translating the second cutoff factor gives the usual
cutoff difference on the original retained carrier. The difference vanishes off the UV transition
annulus once the cutoff scale is large compared with the fixed external mode. -/
theorem referenceDensityTorusBubble_wardDifference (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
              (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
              referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) := by
  classical
  let active : ReferenceDensityRetainedMode L hL N → Prop := fun k =>
    referenceDensityCutoffMultiplier L N (k.1 + p) ≠ 0
  let f : ReferenceDensityRetainedMode L hL N → ℂ := fun k =>
    (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
      (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1)
  let g : ReferenceDensityRetainedMode L hL N → ℂ := fun k =>
    (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
      (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L (k.1 + p))
  let u : ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p → ℂ := fun k =>
    (referenceDensityCutoffMultiplier L N k.1.1 : ℂ) *
      (referenceDensityCutoffMultiplier L N (k.1.1 - p) : ℂ) /
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1.1)
  have hsecondTerms (k : ReferenceDensityRetainedMode L hL N) :
      g k = if active k then g k else 0 := by
    by_cases ha : active k
    · simp [ha]
    · have hzero : referenceDensityCutoffMultiplier L N (k.1 + p) = 0 := by
        exact not_ne_iff.mp ha
      simp [active, g, ha, hzero]
  have hsecond :
      (∑ k : ReferenceDensityRetainedMode L hL N, g k) =
        ∑ k : ReferenceDensityTorusBubbleShiftedSupport L hL N p, g k.1 := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          if active k then g k else 0 := by
        apply Fintype.sum_congr
        exact hsecondTerms
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp [active]) _
  have hreverseTerms (k : ReferenceDensityRetainedMode L hL N) :
      (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
          (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ) /
            referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) =
        if referenceDensityCutoffMultiplier L N (k.1 - p) ≠ 0 then
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ) /
              referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1)
        else 0 := by
    by_cases ha : referenceDensityCutoffMultiplier L N (k.1 - p) ≠ 0
    · simp [ha]
    · have hzero : referenceDensityCutoffMultiplier L N (k.1 - p) = 0 :=
        not_ne_iff.mp ha
      simp [ha, hzero]
  have hrev :
      (∑ k : ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p, u k) =
        ∑ k : ReferenceDensityRetainedMode L hL N,
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ) /
              referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) := by
    symm
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          if referenceDensityCutoffMultiplier L N (k.1 - p) ≠ 0 then
            (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ) /
                referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1)
          else 0 := by
        apply Fintype.sum_congr
        exact hreverseTerms
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp [ReferenceDensityTorusBubbleReverseShiftedSupport]) _
  have hreindex :
      (∑ k : ReferenceDensityTorusBubbleShiftedSupport L hL N p, g k.1) =
        ∑ k : ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p, u k := by
    simpa [g, u] using
      referenceDensityTorusBubble_reindex_translated_support L hL N ω p
  rw [referenceDensityTorusBubble_wardSum L hL N ω p hp]
  congr 1
  rw [Finset.sum_sub_distrib]
  rw [hsecond, hreindex, hrev]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The momentum after dividing by the ultraviolet scale; its mesh is `2π/(L 2^N)`. -/
noncomputable def referenceDensityScaledModeMomentum (L : ℝ) (N : ℕ)
    (k : ℤ × ℤ) : ℝ × ℝ :=
  (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k

/-- Complex coordinate of the ultraviolet-rescaled antiperiodic momentum. -/
noncomputable def referenceDensityScaledTorusMomentum (L : ℝ) (N : ℕ)
    (k : ℤ × ℤ) : ℂ :=
  ((referenceDensityScaledModeMomentum L N k).1 : ℂ) +
    Complex.I * ((referenceDensityScaledModeMomentum L N k).2 : ℂ)

/-- Riemann-sum index corresponding to the UV mesh 2⁻ᴺ. -/
def referenceDensityTorusBubbleRiemannIndex (N : ℕ) : ℕ := 2 ^ N - 1

/-- The unshifted grid point attached to an integer antiperiodic mode. -/
noncomputable def referenceDensityTorusModeRiemannBase (N : ℕ) (k : ℤ × ℤ) :
    Fin 2 → ℝ :=
  (((2 ^ N : ℕ) : ℝ)⁻¹) •
    (referenceDensityRiemannIntPairToLattice k).1

/-- The unshifted point lies on the scaled integer lattice used by the Riemann sums. -/
theorem referenceDensityTorusModeRiemannBase_mem (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityTorusModeRiemannBase N k ∈
      (((2 ^ N : ℕ) : ℝ)⁻¹ •
        (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))) := by
  exact Set.smul_mem_smul_set (referenceDensityRiemannIntPairToLattice k).2

/-- The half-shifted Riemann cell center associated with an antiperiodic torus mode. -/
noncomputable def referenceDensityTorusModeRiemannCenter (N : ℕ) (k : ℤ × ℤ) :
    Fin 2 → ℝ :=
  referenceDensityTorusModeRiemannBase N k +
    referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N)

/-- At each cutoff, the shell momentum is the physical scale times the corresponding
half-shifted Riemann cell center. -/
theorem referenceDensityScaledModeMomentum_eq_riemannCenter (L : ℝ) (N : ℕ)
    (k : ℤ × ℤ) :
    referenceDensityScaledModeMomentum L N k =
      ((2 * Real.pi / L) •
        (referenceDensityTorusModeRiemannCenter N k 0,
          referenceDensityTorusModeRiemannCenter N k 1)) := by
  apply Prod.ext <;>
    simp [referenceDensityScaledModeMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, referenceDensityTorusModeRiemannCenter,
      referenceDensityTorusBubbleRiemannIndex, referenceDensityRiemannIntPairToLattice_apply,
      referenceDensityTorusModeRiemannBase,
      referenceDensityHalfCellShift, referenceDensityPhysicalCutoffScale,
      referenceDensityUVScale, Prod.smul_mk]
  <;> field_simp
  <;> ring

private theorem referenceDensityScaledModeMomentum_add (L : ℝ) (N : ℕ)
    (k p : ℤ × ℤ) :
    referenceDensityScaledModeMomentum L N (k + p) =
      referenceDensityScaledModeMomentum L N k +
        (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPeriodicMomentum L p := by
  apply Prod.ext <;>
    simp [referenceDensityScaledModeMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, referenceDensityPeriodicMomentum, Prod.smul_mk] <;> ring

private theorem referenceDensityScaledModeMomentum_sub (L : ℝ) (N : ℕ)
    (k p : ℤ × ℤ) :
    referenceDensityScaledModeMomentum L N (k - p) =
      referenceDensityScaledModeMomentum L N k -
        (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPeriodicMomentum L p := by
  have hadd := referenceDensityScaledModeMomentum_add L N (k - p) p
  have hcancel : (k - p) + p = k := by ext <;> simp
  rw [hcancel] at hadd
  calc
    referenceDensityScaledModeMomentum L N (k - p) =
        (referenceDensityScaledModeMomentum L N (k - p) +
          (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPeriodicMomentum L p) -
          (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPeriodicMomentum L p := by
            abel
    _ = _ := by rw [← hadd]

theorem referenceDensityCutoffMultiplier_add_shift (L : ℝ) (N : ℕ)
    (k p : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N (k + p) =
      honeycombShellCutoff
        (referenceDensityScaledModeMomentum L N k +
          (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPeriodicMomentum L p) := by
  change honeycombShellCutoff (referenceDensityScaledModeMomentum L N (k + p)) = _
  rw [referenceDensityScaledModeMomentum_add]

theorem referenceDensityCutoffMultiplier_sub_shift (L : ℝ) (N : ℕ)
    (k p : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N (k - p) =
      honeycombShellCutoff
        (referenceDensityScaledModeMomentum L N k -
          (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPeriodicMomentum L p) := by
  change honeycombShellCutoff (referenceDensityScaledModeMomentum L N (k - p)) = _
  rw [referenceDensityScaledModeMomentum_sub]

/-- The torus momentum is its rescaled value multiplied by the ultraviolet scale. -/
theorem referenceDensityTorusMomentum_eq_scale_mul_scaled (L : ℝ) (N : ℕ)
    (k : ℤ × ℤ) :
    referenceDensityTorusMomentum L k =
      (referenceDensityPhysicalCutoffScale N : ℂ) * referenceDensityScaledTorusMomentum L N k := by
  apply Complex.ext <;>
    simp [referenceDensityTorusMomentum, referenceDensityScaledTorusMomentum,
      referenceDensityScaledModeMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, Prod.smul_mk] <;>
    field_simp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale]

private theorem referenceDensityDiracDispersion_scale (ω : Bool) (a : ℝ) (z : ℂ) :
    referenceDensityDiracDispersion ω ((a : ℂ) * z) =
      (a : ℂ) * referenceDensityDiracDispersion ω z := by
  cases ω <;> simp [referenceDensityDiracDispersion] <;> ring

/-- The cutoff multiplier is precisely the radial profile at the scaled momentum. -/
theorem referenceDensityCutoffMultiplier_eq_scaled (L : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N k =
      honeycombShellCutoff (referenceDensityScaledModeMomentum L N k) := rfl

/-- Exact rescaling of the finite Ward difference to the ultraviolet mesh. -/
theorem referenceDensityTorusBubble_rescaledDifference (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ * (referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
              (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
              referenceDensityDiracDispersion ω
                (referenceDensityScaledTorusMomentum L N k.1) := by
  rw [referenceDensityTorusBubble_wardDifference L hL N ω p hp]
  have hsum :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
          ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
            (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
            referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1)) =
        (referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ *
          ∑ k : ReferenceDensityRetainedMode L hL N,
            (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
                (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
                referenceDensityDiracDispersion ω
                  (referenceDensityScaledTorusMomentum L N k.1) := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          (referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ *
            ((referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
                (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
                referenceDensityDiracDispersion ω
                  (referenceDensityScaledTorusMomentum L N k.1)) := by
        apply Fintype.sum_congr
        intro k
        have ht : (referenceDensityPhysicalCutoffScale N : ℂ) ≠ 0 := by
          apply Complex.ofReal_ne_zero.mpr
          dsimp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
          positivity
        have hden : referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) =
            (referenceDensityPhysicalCutoffScale N : ℂ) *
              referenceDensityDiracDispersion ω
                (referenceDensityScaledTorusMomentum L N k.1) := by
          rw [referenceDensityTorusMomentum_eq_scale_mul_scaled]
          exact referenceDensityDiracDispersion_scale ω
            (referenceDensityPhysicalCutoffScale N) _
        have hDtorus := referenceDensityDiracDispersion_ne_zero L hL ω k.1
        have hDscaled : referenceDensityDiracDispersion ω
            (referenceDensityScaledTorusMomentum L N k.1) ≠ 0 := by
          intro hz
          apply hDtorus
          rw [hden, hz]
          simp
        rw [hden]
        field_simp [ht, hDscaled]
      _ = _ := by rw [Finset.mul_sum]
  calc
    _ = ((L : ℂ) ^ 2)⁻¹ *
          ((referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ *
            ∑ k : ReferenceDensityRetainedMode L hL N,
              (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
                ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
                  (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
                  referenceDensityDiracDispersion ω
                    (referenceDensityScaledTorusMomentum L N k.1)) := by rw [hsum]
    _ = _ := by ring

/-- The rescaled Ward sum written directly as the radial cutoff profile sampled at the shifted
half-lattice points. -/
theorem referenceDensityTorusBubble_rescaledProfileDifference (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ * (referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
            ((honeycombShellCutoff
                  (referenceDensityScaledModeMomentum L N k.1 +
                    (referenceDensityPhysicalCutoffScale N)⁻¹ •
                      referenceDensityPeriodicMomentum L p) : ℂ) -
              (honeycombShellCutoff
                  (referenceDensityScaledModeMomentum L N k.1 -
                    (referenceDensityPhysicalCutoffScale N)⁻¹ •
                      referenceDensityPeriodicMomentum L p) : ℂ)) /
              referenceDensityDiracDispersion ω
                (referenceDensityScaledTorusMomentum L N k.1) := by
  rw [referenceDensityTorusBubble_rescaledDifference L hL N ω p hp]
  apply congrArg (fun z : ℂ => ((L : ℂ) ^ 2)⁻¹ *
    (referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ * z)
  apply Fintype.sum_congr
  intro k
  rw [referenceDensityCutoffMultiplier_add_shift,
    referenceDensityCutoffMultiplier_sub_shift, referenceDensityCutoffMultiplier_eq_scaled]

/-! ### Supporting statement — exact ultraviolet rescaling

```lean
theorem referenceDensityTorusBubble_rescaledDifference (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ * (referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
              (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
              referenceDensityDiracDispersion ω
                (referenceDensityScaledTorusMomentum L N k.1)
```

- Torus, cutoff, and carrier: `L`, `hL`, and `N` determine the physical antiperiodic modes and
  their UV-rescaled momenta.
- Chirality and external momentum: `ω`, `p`, and `hp` select the nonzero periodic mode.
- Conclusion: dividing the Ward difference by the UV scale gives the exact rescaled finite sum
  with mesh `2π/(L 2^N)`.
 -/

/-! ### Translated Ward difference

```lean
theorem referenceDensityTorusBubble_wardDifference (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            ((referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) -
              (referenceDensityCutoffMultiplier L N (k.1 - p) : ℂ)) /
              referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1)
```

- Torus and cutoff: `L`, `hL`, and `N` specify the finite antiperiodic carrier and profile.
- Chirality and external momentum: `ω`, `p`, and `hp` select a nonzero periodic mode.
- Conclusion: the exact finite bubble is the Ward cutoff difference summed on the original
  retained carrier.
 -/

/-! ### Translated-support reindexing

```lean
theorem referenceDensityTorusBubble_reindex_translated_support
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    (∑ k : ReferenceDensityTorusBubbleShiftedSupport L hL N p,
        (referenceDensityCutoffMultiplier L N k.1.1 : ℂ) *
          (referenceDensityCutoffMultiplier L N (k.1.1 + p) : ℂ) /
            referenceDensityDiracDispersion ω
              (referenceDensityTorusMomentum L (k.1.1 + p))) =
      ∑ k : ReferenceDensityTorusBubbleReverseShiftedSupport L hL N p,
        (referenceDensityCutoffMultiplier L N k.1.1 : ℂ) *
          (referenceDensityCutoffMultiplier L N (k.1.1 - p) : ℂ) /
            referenceDensityDiracDispersion ω
              (referenceDensityTorusMomentum L k.1.1)
```

- Torus, cutoff, and external momentum: `L`, `hL`, `N`, and `p` determine the two finite
  translated retained supports.
- Chirality: `ω` selects the inverse Dirac dispersion in both summands.
- Conclusion: translation by `p` bijects the finite supports and preserves the summed cutoff
  product over the translated propagator denominator.
 -/

/-! ### Summed finite-cutoff Ward identity

```lean
theorem referenceDensityTorusBubble_wardSum (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          ((referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
                referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) -
            (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
              (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
                referenceDensityDiracDispersion ω
                  (referenceDensityTorusMomentum L (k.1 + p)))
```

- Torus and cutoff: `L`, `hL`, and `N` specify the finite antiperiodic retained-mode carrier.
- Chirality and external mode: `ω`, `p`, and `hp` select a nonzero periodic momentum.
- Summation domain: `k : ReferenceDensityRetainedMode ...` is precisely the finite support in the
  original bubble.
- Conclusion: the pointwise Ward identity is summed exactly over that finite carrier. The separate
  translation of the second term to the shifted retained support is not asserted here.
 -/

/-! ### Pointwise finite-cutoff Ward identity

```lean
theorem referenceDensityTorusBubble_term_ward (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0))
    (k : ReferenceDensityRetainedMode L hL N) :
    referenceDensityRawPropagatorMultiplier L hL N ω (k.1 + p) *
        referenceDensityRawPropagatorMultiplier L hL N ω k.1 =
      (referenceDensityDiracDispersion ω
          (referenceDensityPeriodicComplexMomentum L p))⁻¹ *
        ((referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
              referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k.1) -
          (referenceDensityCutoffMultiplier L N k.1 : ℂ) *
            (referenceDensityCutoffMultiplier L N (k.1 + p) : ℂ) /
              referenceDensityDiracDispersion ω
                (referenceDensityTorusMomentum L (k.1 + p)))
```

- Torus and cutoff: `L`, `hL`, and `N` determine the physical antiperiodic lattice and radial
  cutoff.
- Chirality, external mode, and summation mode: `ω`, nonzero `p`, and retained `k` choose the two
  propagators and their external shift.
- Conclusion: the product reduces to the difference of the two cutoff-weighted inverse
  dispersions divided by the external Dirac dispersion. The finite sum still requires a translated
  support reindexing before it becomes the transition-annulus expression.
 -/

end TiltedIsing.Impl.RG
