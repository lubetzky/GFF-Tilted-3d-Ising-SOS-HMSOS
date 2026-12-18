-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
public import TiltedIsing.Impl.RG.ReferenceDensityBubbleFormula
import Mathlib.Tactic

/-!
# Mixed lower-cutoff bubbles on the reference torus

The finite mixed propagator and bubble are the torus versions of the `(M,N]` cutoffs. This module proves the finite shell-pair
expansion, the per-shell estimate from shifted-lattice counting, zero-momentum cancellation, and
the physical high-scale propagator difference. The three-case mixed lower-cutoff summation is
`referenceDensityMixedCutoffBubble_uniformBound` (`ReferenceDensityMixedCutoffBound.lean`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

private theorem referenceDensityShellMomentum_add_periodic (L : ℝ) (k p : ℤ × ℤ) :
    referenceDensityShellMomentum L (k + p) =
      referenceDensityShellMomentum L k + referenceDensityPeriodicMomentum L p := by
  ext <;>
    simp [referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, referenceDensityPeriodicMomentum,
      Prod.smul_mk] <;> ring

private theorem referenceDensityShellPropagator_eq_profile (L : ℝ) (h : ℤ)
    (chirality : Bool) (k : ℤ × ℤ) :
    referenceDensityShellPropagator L h chirality k =
      referenceDensityShellProfilePropagator h chirality
        (referenceDensityShellMomentum L k) := by
  rfl

private theorem referenceDensityMomentumNorm_sub_le (q r : ℝ × ℝ) :
    momentumNorm (q - r) ≤ momentumNorm q + momentumNorm r := by
  have hdisp : referenceDensityShellDispersion false (q - r) =
      referenceDensityShellDispersion false q - referenceDensityShellDispersion false r := by
    apply Complex.ext <;>
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;> ring
  calc
    momentumNorm (q - r) =
        ‖referenceDensityShellDispersion false (q - r)‖ :=
      (referenceDensityShellDispersion_norm false (q - r)).symm
    _ = ‖referenceDensityShellDispersion false q -
        referenceDensityShellDispersion false r‖ := by rw [hdisp]
    _ ≤ ‖referenceDensityShellDispersion false q‖ +
        ‖referenceDensityShellDispersion false r‖ := norm_sub_le _ _
    _ = momentumNorm q + momentumNorm r := by
          rw [referenceDensityShellDispersion_norm, referenceDensityShellDispersion_norm]

private theorem referenceDensityMomentumNorm_add_le (q r : ℝ × ℝ) :
    momentumNorm (q + r) ≤ momentumNorm q + momentumNorm r := by
  have hdisp : referenceDensityShellDispersion false (q + r) =
      referenceDensityShellDispersion false q + referenceDensityShellDispersion false r := by
    apply Complex.ext <;>
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;> ring
  calc
    momentumNorm (q + r) =
        ‖referenceDensityShellDispersion false (q + r)‖ :=
      (referenceDensityShellDispersion_norm false (q + r)).symm
    _ = ‖referenceDensityShellDispersion false q +
        referenceDensityShellDispersion false r‖ := by rw [hdisp]
    _ ≤ ‖referenceDensityShellDispersion false q‖ +
        ‖referenceDensityShellDispersion false r‖ := norm_add_le _ _
    _ = momentumNorm q + momentumNorm r := by
          rw [referenceDensityShellDispersion_norm, referenceDensityShellDispersion_norm]

/-- If two shell cutoffs are simultaneously active at a translated torus mode, the physical
external momentum cannot exceed the sum of their enclosing annulus radii. -/
theorem referenceDensityShellPair_active_externalMomentum_le
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0) :
    momentumNorm (referenceDensityPeriodicMomentum L p) <
      (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) := by
  have hshift : referenceDensityShellMomentum L (k + p) -
      referenceDensityShellMomentum L k = referenceDensityPeriodicMomentum L p := by
    rw [referenceDensityShellMomentum_add_periodic]
    ext <;> simp
  have hsupport := referenceDensityShellCutoff_ne_zero_support L h (k + p) hh
  have hsupport' := referenceDensityShellCutoff_ne_zero_support L h' k hh'
  calc
    momentumNorm (referenceDensityPeriodicMomentum L p) =
        momentumNorm (referenceDensityShellMomentum L (k + p) -
          referenceDensityShellMomentum L k) := by rw [hshift]
    _ ≤ momentumNorm (referenceDensityShellMomentum L (k + p)) +
          momentumNorm (referenceDensityShellMomentum L k) :=
            referenceDensityMomentumNorm_sub_le _ _
    _ < (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) :=
          add_lt_add hsupport.2 hsupport'.2

/-- If two active shells differ by at least three scales, their external momentum is bounded
below by the larger shell scale. Thus separated shell pairs are not identically zero for an
arbitrary external momentum; they can contribute only in a bounded dyadic window around that
momentum. -/
theorem referenceDensityShellPair_active_externalMomentum_ge_of_gap
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0)
    (hgap : h' + 3 ≤ h) :
    (2 : ℝ) ^ (h - 2) <
      momentumNorm (referenceDensityPeriodicMomentum L p) := by
  have hsupport := referenceDensityShellCutoff_ne_zero_support L h (k + p) hh
  have hsupport' := referenceDensityShellCutoff_ne_zero_support L h' k hh'
  have hscale : (2 : ℝ) ^ (h' + 1) ≤ (2 : ℝ) ^ (h - 2) := by
    exact zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hpow : (2 : ℝ) ^ (h - 1) = 2 * (2 : ℝ) ^ (h - 2) := by
    rw [show h - 1 = (h - 2) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hshift : referenceDensityShellMomentum L (k + p) =
      referenceDensityShellMomentum L k + referenceDensityPeriodicMomentum L p :=
    referenceDensityShellMomentum_add_periodic L k p
  have htriangle := referenceDensityMomentumNorm_add_le
    (referenceDensityShellMomentum L k) (referenceDensityPeriodicMomentum L p)
  rw [← hshift] at htriangle
  have hsum :
      (2 : ℝ) ^ (h - 1) < momentumNorm (referenceDensityShellMomentum L k) +
          momentumNorm (referenceDensityPeriodicMomentum L p) :=
    lt_of_lt_of_le hsupport.1 htriangle
  rw [hpow] at hsum
  linarith [hsupport'.2, hscale]

/-- If the unshifted shell is at least three scales above the translated shell, active supports
force the external momentum into the same dyadic window around the larger scale. -/
theorem referenceDensityShellPair_active_externalMomentum_ge_of_reverseGap
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0)
    (hgap : h + 3 ≤ h') :
    (2 : ℝ) ^ (h' - 2) <
      momentumNorm (referenceDensityPeriodicMomentum L p) := by
  have hsupport := referenceDensityShellCutoff_ne_zero_support L h (k + p) hh
  have hsupport' := referenceDensityShellCutoff_ne_zero_support L h' k hh'
  have hscale : (2 : ℝ) ^ (h + 1) ≤ (2 : ℝ) ^ (h' - 2) := by
    exact zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hpow : (2 : ℝ) ^ (h' - 1) = 2 * (2 : ℝ) ^ (h' - 2) := by
    rw [show h' - 1 = (h' - 2) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hshift : referenceDensityShellMomentum L (k + p) =
      referenceDensityShellMomentum L k + referenceDensityPeriodicMomentum L p :=
    referenceDensityShellMomentum_add_periodic L k p
  have htriangle := referenceDensityMomentumNorm_sub_le
    (referenceDensityShellMomentum L (k + p))
    (referenceDensityPeriodicMomentum L p)
  have hhigh : referenceDensityShellMomentum L k =
      referenceDensityShellMomentum L (k + p) -
        referenceDensityPeriodicMomentum L p := by
    rw [hshift]
    ext <;> simp
  rw [← hhigh] at htriangle
  have hsum : (2 : ℝ) ^ (h' - 1) <
      momentumNorm (referenceDensityShellMomentum L (k + p)) +
        momentumNorm (referenceDensityPeriodicMomentum L p) :=
    lt_of_lt_of_le hsupport'.1 htriangle
  rw [hpow] at hsum
  linarith [hsupport.2, hscale]

/-- A shell pair separated by at least three scales has disjoint supports when the external
momentum lies below the larger shell's inner scale. This is the zero-support part of the
separated-shell case; at larger external momentum the pair is instead localized near that
momentum's dyadic scale. -/
theorem referenceDensityFiniteShellPairBubble_zero_of_gap_smallMomentum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hgap : h' + 3 ≤ h)
    (hp : momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h - 2)) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0 := by
  classical
  unfold referenceDensityFiniteShellPairBubble
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hfirst : referenceDensityShellCutoff L h (k.1 + p) = 0
  · simp [referenceDensityShellPropagator, hfirst]
  · by_cases hsecond : referenceDensityShellCutoff L h' k.1 = 0
    · simp [referenceDensityShellPropagator, hsecond]
    · have hlarge := referenceDensityShellPair_active_externalMomentum_ge_of_gap
        L h h' k.1 p hfirst hsecond hgap
      exact False.elim (not_lt_of_ge hp hlarge)

/-- Reverse ordering version of the separated-shell support exclusion. -/
theorem referenceDensityFiniteShellPairBubble_zero_of_reverseGap_smallMomentum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hgap : h + 3 ≤ h')
    (hp : momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h' - 2)) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0 := by
  classical
  unfold referenceDensityFiniteShellPairBubble
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hfirst : referenceDensityShellCutoff L h (k.1 + p) = 0
  · simp [referenceDensityShellPropagator, hfirst]
  · by_cases hsecond : referenceDensityShellCutoff L h' k.1 = 0
    · simp [referenceDensityShellPropagator, hsecond]
    · have hlarge := referenceDensityShellPair_active_externalMomentum_ge_of_reverseGap
        L h h' k.1 p hfirst hsecond hgap
      exact False.elim (not_lt_of_ge hp hlarge)

/-- A shell-pair bubble is zero when the external shift exceeds the sum of the two support radii.
This is the low-scale support exclusion used in the mixed three-case sum. -/
theorem referenceDensityFiniteShellPairBubble_zero_of_largeMomentum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ)
    (hp : (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) ≤
      momentumNorm (referenceDensityPeriodicMomentum L p)) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0 := by
  classical
  unfold referenceDensityFiniteShellPairBubble
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hfirst : referenceDensityShellCutoff L h (k.1 + p) = 0
  · simp [referenceDensityShellPropagator, hfirst]
  · by_cases hsecond : referenceDensityShellCutoff L h' k.1 = 0
    · simp [referenceDensityShellPropagator, hsecond]
    · have hactive := referenceDensityShellPair_active_externalMomentum_le
        L h h' k.1 p hfirst hsecond
      exact False.elim (not_lt_of_ge hp hactive)

/-! ### Supporting statement — separated-shell support window

```lean
theorem referenceDensityShellPair_active_externalMomentum_ge_of_gap
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0)
    (hgap : h' + 3 ≤ h) :
    (2 : ℝ) ^ (h - 2) <
      momentumNorm (referenceDensityPeriodicMomentum L p)
```

- Shell scales: `h` is the higher scale and `h'` is at least three scales below it.
- Active support: `hh` and `hh'` require both translated shell symbols to be nonzero.
- Conclusion: the external momentum is at least the higher shell's dyadic scale. This localizes
  separated shell pairs to a bounded scale window around `p`; it does not say they vanish for
  arbitrary `p`.
 -/

/-- The dyadic transition index for a nonzero periodic external momentum. -/
noncomputable def referenceDensityBubbleTransitionScale (L : ℝ) (p : ℤ × ℤ) : ℤ :=
  Int.floor (Real.logb 2 (momentumNorm (referenceDensityPeriodicMomentum L p)))

/-- The transition scale brackets the physical external momentum between consecutive powers of
two. -/
theorem referenceDensityBubbleTransitionScale_brackets (L : ℝ) (p : ℤ × ℤ)
    (hp : 0 < momentumNorm (referenceDensityPeriodicMomentum L p)) :
    (2 : ℝ) ^ referenceDensityBubbleTransitionScale L p ≤
        momentumNorm (referenceDensityPeriodicMomentum L p) ∧
      momentumNorm (referenceDensityPeriodicMomentum L p) <
        (2 : ℝ) ^ (referenceDensityBubbleTransitionScale L p + 1) := by
  let q := momentumNorm (referenceDensityPeriodicMomentum L p)
  let t := referenceDensityBubbleTransitionScale L p
  have htlo : (t : ℝ) ≤ Real.logb 2 q := by
    dsimp [t, referenceDensityBubbleTransitionScale]
    exact Int.floor_le _
  have hthi : Real.logb 2 q < (t : ℝ) + 1 := by
    dsimp [t, referenceDensityBubbleTransitionScale]
    exact Int.lt_floor_add_one _
  have hpowLoReal : (2 : ℝ) ^ (t : ℝ) ≤ q :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hp).mp htlo
  have hpowHiReal : q < (2 : ℝ) ^ ((t : ℝ) + 1) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hp).mp hthi
  have hpowHiReal' : q < (2 : ℝ) ^ ((↑(t + 1) : ℝ)) := by
    simpa only [Int.cast_add, Int.cast_one] using hpowHiReal
  constructor
  · simpa only [Real.rpow_intCast] using hpowLoReal
  · change q < (2 : ℝ) ^ (t + 1)
    simpa only [Real.rpow_intCast] using hpowHiReal'

/-- A separated active shell pair forces its larger scale into a fixed window around the dyadic
scale of the external momentum. This is the correct support statement behind the separated-shell
sum: distant shell pairs need not vanish for arbitrary external momentum. -/
theorem referenceDensityShellPair_active_separatedScale_window
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0)
    (hgap : h' + 3 ≤ h)
    (hp : 0 < momentumNorm (referenceDensityPeriodicMomentum L p)) :
    referenceDensityBubbleTransitionScale L p - 1 ≤ h ∧
      h ≤ referenceDensityBubbleTransitionScale L p + 2 := by
  let t := referenceDensityBubbleTransitionScale L p
  let q := momentumNorm (referenceDensityPeriodicMomentum L p)
  have htrans : (2 : ℝ) ^ t ≤ q ∧ q < (2 : ℝ) ^ (t + 1) := by
    simpa [t, q] using referenceDensityBubbleTransitionScale_brackets L p hp
  have hlow : (2 : ℝ) ^ (h - 2) < q :=
    referenceDensityShellPair_active_externalMomentum_ge_of_gap L h h' k p hh hh' hgap
  have hupper0 := referenceDensityShellPair_active_externalMomentum_le L h h' k p hh hh'
  have hexp : h' + 1 ≤ h + 1 := by omega
  have hscale : (2 : ℝ) ^ (h' + 1) ≤ (2 : ℝ) ^ (h + 1) :=
    zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) hexp
  have hupper : q < (2 : ℝ) ^ (h + 2) := by
    calc
      q < (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) := hupper0
      _ ≤ (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h + 1) := by gcongr
      _ = (2 : ℝ) ^ (h + 2) := by
        have hz1 : (2 : ℝ) ^ (h + 1) = (2 : ℝ) ^ h * 2 := by
          rw [show h + 1 = h + (1 : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) h 1]
          norm_num
        have hz2 : (2 : ℝ) ^ (h + 2) = (2 : ℝ) ^ h * 4 := by
          rw [show h + 2 = h + (2 : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) h 2]
          norm_num
        rw [hz1, hz2]
        ring
  constructor
  ·
    by_contra hn
    have ht : h + 2 ≤ referenceDensityBubbleTransitionScale L p := by omega
    have hpows : (2 : ℝ) ^ (h + 2) ≤
        (2 : ℝ) ^ referenceDensityBubbleTransitionScale L p :=
      zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) ht
    linarith [hupper, htrans.1]
  ·
    by_contra hn
    have ht : referenceDensityBubbleTransitionScale L p + 1 ≤ h - 2 := by omega
    have hpows : (2 : ℝ) ^ (referenceDensityBubbleTransitionScale L p + 1) ≤
        (2 : ℝ) ^ (h - 2) :=
      zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) ht
    linarith [hlow, htrans.2]

/-- Two shells below the external transition scale cannot overlap after the momentum shift. -/
theorem referenceDensityFiniteShellPairBubble_zero_belowTransition
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hp : 0 < momentumNorm (referenceDensityPeriodicMomentum L p))
    (hh : h ≤ referenceDensityBubbleTransitionScale L p - 2)
    (hh' : h' ≤ referenceDensityBubbleTransitionScale L p - 2) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0 := by
  have htrans := referenceDensityBubbleTransitionScale_brackets L p hp
  have hpowh : (2 : ℝ) ^ (h + 1) ≤
      (2 : ℝ) ^ (referenceDensityBubbleTransitionScale L p - 1) :=
    zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hpowh' : (2 : ℝ) ^ (h' + 1) ≤
      (2 : ℝ) ^ (referenceDensityBubbleTransitionScale L p - 1) :=
    zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hdouble : 2 * (2 : ℝ) ^
      (referenceDensityBubbleTransitionScale L p - 1) =
        (2 : ℝ) ^ referenceDensityBubbleTransitionScale L p := by
    rw [show referenceDensityBubbleTransitionScale L p =
        (referenceDensityBubbleTransitionScale L p - 1) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hradii : (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) ≤
      (2 : ℝ) ^ referenceDensityBubbleTransitionScale L p := by
    calc
      _ ≤ (2 : ℝ) ^ (referenceDensityBubbleTransitionScale L p - 1) +
          (2 : ℝ) ^ (referenceDensityBubbleTransitionScale L p - 1) :=
            add_le_add hpowh hpowh'
      _ = _ := by rw [← two_mul]; exact hdouble
  exact referenceDensityFiniteShellPairBubble_zero_of_largeMomentum L hL N h h'
    chirality p (hradii.trans htrans.1)

/-! ### Supporting statement — shells below the momentum transition scale

```lean
theorem referenceDensityFiniteShellPairBubble_zero_belowTransition
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hp : 0 < momentumNorm (referenceDensityPeriodicMomentum L p))
    (hh : h ≤ referenceDensityBubbleTransitionScale L p - 2)
    (hh' : h' ≤ referenceDensityBubbleTransitionScale L p - 2) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0
```

- Torus and cutoff: `L`, `hL`, and `N` specify the finite torus sum.
- External momentum: `hp` excludes the zero mode.
- Shell scales: `hh` and `hh'` place both shells below the transition scale.
- Conclusion: the shell-pair bubble vanishes by support separation.
 -/

/-! ### Supporting statement — separated-shell transition window

```lean
theorem referenceDensityShellPair_active_separatedScale_window
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0)
    (hgap : h' + 3 ≤ h)
    (hp : 0 < momentumNorm (referenceDensityPeriodicMomentum L p)) :
    referenceDensityBubbleTransitionScale L p - 1 ≤ h ∧
      h ≤ referenceDensityBubbleTransitionScale L p + 2
```

- Shell scales: `h` is at least three scales above `h'`.
- Active support and external momentum: `hh`, `hh'`, and `hp` specify a contributing shell pair
  and a nonzero periodic momentum.
- Conclusion: `h` lies in a four-scale window centered at the dyadic scale of the shift.
 -/

/-! ### Supporting statement — external momentum transition scale

```lean
theorem referenceDensityBubbleTransitionScale_brackets (L : ℝ) (p : ℤ × ℤ)
    (hp : 0 < momentumNorm (referenceDensityPeriodicMomentum L p)) :
    (2 : ℝ) ^ referenceDensityBubbleTransitionScale L p ≤
        momentumNorm (referenceDensityPeriodicMomentum L p) ∧
      momentumNorm (referenceDensityPeriodicMomentum L p) <
        (2 : ℝ) ^ (referenceDensityBubbleTransitionScale L p + 1)
```

- Momentum: `p` is a periodic integer mode and `hp` excludes the zero mode.
- Conclusion: the integer floor of the base-two logarithm brackets the physical momentum.
 -/

/-! ### Supporting statement — separated shells below the external scale

```lean
theorem referenceDensityFiniteShellPairBubble_zero_of_gap_smallMomentum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hgap : h' + 3 ≤ h)
    (hp : momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h - 2)) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0
```

- Torus and cutoff: `L`, `hL`, and `N` specify the finite antiperiodic carrier.
- Shell ordering: `hgap` places the translated shell at least three scales above the other shell.
- Momentum regime: `hp` places the external shift below the larger shell's support window.
- Conclusion: no mode lies in both translated annuli, so the shell-pair bubble is zero.
 -/

private theorem referenceDensityMomentumNorm_add_lower (q d : ℝ × ℝ)
    (R : ℝ) (hq : 2 * R ≤ momentumNorm q) (hd : momentumNorm d ≤ R) :
    R ≤ momentumNorm (q + d) := by
  have htriangle := referenceDensityMomentumNorm_sub_le (q + d) d
  have hqeq : (q + d) - d = q := by ext <;> simp
  rw [hqeq] at htriangle
  have hsum : momentumNorm q ≤ momentumNorm (q + d) + R := by
    calc
      momentumNorm q ≤ momentumNorm (q + d) + momentumNorm d := htriangle
      _ ≤ momentumNorm (q + d) + R := by nlinarith [hd]
  linarith

private theorem referenceDensityShellPair_shifted_lower
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hclose : h - 2 ≤ h')
    (hh' : referenceDensityShellCutoff L h' k ≠ 0)
    (hd : momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h - 4)) :
    (2 : ℝ) ^ (h - 4) ≤
      momentumNorm (referenceDensityShellMomentum L (k + p)) := by
  have hsupport := referenceDensityShellCutoff_ne_zero_support L h' k hh'
  have hscale : (2 : ℝ) ^ (h - 3) ≤ (2 : ℝ) ^ (h' - 1) := by
    exact zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hq : 2 * (2 : ℝ) ^ (h - 4) ≤
      momentumNorm (referenceDensityShellMomentum L k) := by
    have hdouble : 2 * (2 : ℝ) ^ (h - 4) = (2 : ℝ) ^ (h - 3) := by
      rw [show h - 3 = (h - 4) + 1 by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [hdouble]
    exact hscale.trans_lt hsupport.1 |>.le
  have hshift : referenceDensityShellMomentum L (k + p) =
      referenceDensityShellMomentum L k + referenceDensityPeriodicMomentum L p :=
    referenceDensityShellMomentum_add_periodic L k p
  rw [hshift]
  exact referenceDensityMomentumNorm_add_lower _ _ _ hq hd

/-- The physical torus shell symbol inherits the high-scale finite-difference estimate. The
integer shift `p` changes physical momentum by exactly `(2π/L)p`, so the estimate is stated in
physical momentum units and is uniform over the shifted antiperiodic carrier. -/
theorem referenceDensityTorusShellPropagator_finiteDifference :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (h : ℤ) (chirality : Bool) (k p : ℤ × ℤ),
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm (referenceDensityShellMomentum L k) →
      (2 : ℝ) ^ (h - 4) ≤
        momentumNorm (referenceDensityShellMomentum L (k + p)) →
      ‖referenceDensityShellPropagator L h chirality (k + p) -
        referenceDensityShellPropagator L h chirality k‖ ≤
        C * (2 : ℝ) ^ (-2 * h) *
          momentumNorm (referenceDensityPeriodicMomentum L p) := by
  obtain ⟨C, hCpos, hC⟩ := referenceDensityShellProfilePropagator_finiteDifference
  refine ⟨C, hCpos, ?_⟩
  intro L h chirality k p hk hp
  have hdiff : referenceDensityShellMomentum L (k + p) -
      referenceDensityShellMomentum L k = referenceDensityPeriodicMomentum L p := by
    rw [referenceDensityShellMomentum_add_periodic]
    ext <;> simp
  have h := hC h chirality (referenceDensityShellMomentum L (k + p))
    (referenceDensityShellMomentum L k) hp hk
  simpa [referenceDensityShellPropagator_eq_profile, hdiff] using h

/-- For adjacent shells above the external momentum, the shell-pair bubble gains the finite
difference factor. The explicit shifted-lattice cardinality factor is retained here; it is the
input used when summing the high-scale tail in the three-case argument. -/
theorem referenceDensityFiniteShellPairBubble_norm_le_highScale :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ)
      (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      h - 2 ≤ h' → h' ≤ h + 2 →
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h - 4) →
      ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
        C * momentumNorm (referenceDensityPeriodicMomentum L p) *
          (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
          ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * (L ^ 2)⁻¹ := by
  obtain ⟨Cfd, hCfd, hfd⟩ := referenceDensityTorusShellPropagator_finiteDifference
  refine ⟨100 * Cfd, by positivity, ?_⟩
  intro L hL hLpos N h h' chirality p hbelow habove hp
  classical
  let active : Finset (ReferenceDensityRetainedMode L hLpos N) :=
    Finset.univ.filter (fun k => referenceDensityShellCutoff L h' k.1 ≠ 0)
  let pnorm : ℝ := momentumNorm (referenceDensityPeriodicMomentum L p)
  let perTerm : ℝ := Cfd * (2 : ℝ) ^ (-2 * h) * pnorm *
    (2 : ℝ) ^ (-(h' - 1))
  have hpNonneg : 0 ≤ pnorm := momentumNorm_nonneg _
  have hperTerm : 0 ≤ perTerm := by
    dsimp [perTerm, pnorm]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCfd.le
      (zpow_nonneg (by norm_num) _)) hpNonneg) (zpow_nonneg (by norm_num) _)
  have hscaleLow (k : ReferenceDensityRetainedMode L hLpos N)
      (hk : k ∈ active) : (2 : ℝ) ^ (h - 4) ≤
        momentumNorm (referenceDensityShellMomentum L k.1) := by
    have hs := referenceDensityShellCutoff_ne_zero_support L h' k.1
      (Finset.mem_filter.mp hk).2
    have hexp : h - 4 ≤ h' - 1 := by omega
    have hpows : (2 : ℝ) ^ (h - 4) ≤ (2 : ℝ) ^ (h' - 1) :=
      zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) hexp
    exact hpows.trans hs.1.le
  have hsumDifference :
      (∑ k : ReferenceDensityRetainedMode L hLpos N,
        referenceDensityShellPropagator L h chirality (k.1 + p) *
          referenceDensityShellPropagator L h' chirality k.1) =
      ∑ k : ReferenceDensityRetainedMode L hLpos N,
        (referenceDensityShellPropagator L h chirality (k.1 + p) -
          referenceDensityShellPropagator L h chirality k.1) *
          referenceDensityShellPropagator L h' chirality k.1 := by
    have hshift0 (k : ℤ × ℤ) : k + (0, 0) = k := by ext <;> simp
    have hzeroBubble := referenceDensityFiniteShellPairBubble_zero
      L hLpos N h h' chirality
    unfold referenceDensityFiniteShellPairBubble at hzeroBubble
    have hcoef : ((L : ℂ) ^ 2)⁻¹ ≠ 0 := by
      apply inv_ne_zero
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hLpos))
    have hzeroRaw :
        ∑ k : ReferenceDensityRetainedMode L hLpos N,
          referenceDensityShellPropagator L h chirality k.1 *
            referenceDensityShellPropagator L h' chirality k.1 = 0 := by
      have hzeroBubble' : ((L : ℂ) ^ 2)⁻¹ *
          (∑ k : ReferenceDensityRetainedMode L hLpos N,
            referenceDensityShellPropagator L h chirality k.1 *
              referenceDensityShellPropagator L h' chirality k.1) = 0 := by
        simpa only [hshift0] using hzeroBubble
      rcases mul_eq_zero.mp hzeroBubble' with hLzero | hraw
      · exact False.elim (hcoef hLzero)
      · exact hraw
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hLpos N,
          ((referenceDensityShellPropagator L h chirality (k.1 + p) -
              referenceDensityShellPropagator L h chirality k.1) *
              referenceDensityShellPropagator L h' chirality k.1 +
            referenceDensityShellPropagator L h chirality k.1 *
              referenceDensityShellPropagator L h' chirality k.1) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = (∑ k : ReferenceDensityRetainedMode L hLpos N,
            (referenceDensityShellPropagator L h chirality (k.1 + p) -
              referenceDensityShellPropagator L h chirality k.1) *
              referenceDensityShellPropagator L h' chirality k.1) +
            ∑ k : ReferenceDensityRetainedMode L hLpos N,
              referenceDensityShellPropagator L h chirality k.1 *
                referenceDensityShellPropagator L h' chirality k.1 :=
          Finset.sum_add_distrib
      _ = _ := by rw [hzeroRaw, add_zero]
  have hsumNorm :
      ‖∑ k : ReferenceDensityRetainedMode L hLpos N,
        (referenceDensityShellPropagator L h chirality (k.1 + p) -
          referenceDensityShellPropagator L h chirality k.1) *
          referenceDensityShellPropagator L h' chirality k.1‖ ≤
        (active.card : ℝ) * perTerm := by
    calc
      _ ≤ ∑ k : ReferenceDensityRetainedMode L hLpos N,
          ‖(referenceDensityShellPropagator L h chirality (k.1 + p) -
            referenceDensityShellPropagator L h chirality k.1) *
            referenceDensityShellPropagator L h' chirality k.1‖ := norm_sum_le _ _
      _ ≤ ∑ k : ReferenceDensityRetainedMode L hLpos N,
          if k ∈ active then perTerm else 0 := by
            apply Finset.sum_le_sum
            intro k hk
            by_cases ha : k ∈ active
            · rw [if_pos ha, norm_mul]
              have hq := hscaleLow k ha
              have hqp := referenceDensityShellPair_shifted_lower L h h' k.1 p
                hbelow (Finset.mem_filter.mp ha).2 hp
              have hdiff := hfd L h chirality k.1 p hq hqp
              have hprop := referenceDensityShellPropagator_norm_le L h'
                chirality k.1 (Finset.mem_filter.mp ha).2
              dsimp [perTerm, pnorm]
              have hdiffNonneg : 0 ≤ Cfd * (2 : ℝ) ^ (-2 * h) *
                  momentumNorm (referenceDensityPeriodicMomentum L p) :=
                mul_nonneg (mul_nonneg hCfd.le (zpow_nonneg (by norm_num) _)) hpNonneg
              exact mul_le_mul hdiff hprop (norm_nonneg _) hdiffNonneg
            · rw [if_neg ha]
              have hz : referenceDensityShellCutoff L h' k.1 = 0 := by
                by_contra hn
                exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hn⟩)
              simp [referenceDensityShellPropagator, hz]
      _ = (active.card : ℝ) * perTerm := by
            rw [← Finset.sum_filter]
            simp [active, perTerm]
  have hcountNat := referenceDensityShellActiveModes_card_le
    L hL hLpos N h' (0, 0)
  have hball := referenceDensityShiftedLatticeBall_ncard_le L
    ((2 : ℝ) ^ (h' + 1)) hL (by positivity)
  have hcount : (active.card : ℝ) ≤
      100 * ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) := by
    have hshift0 (k : ℤ × ℤ) : k + (0, 0) = k := by ext <;> simp
    have hcountNat' : active.card ≤
        (referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h' + 1))).ncard := by
      dsimp [active]
      simpa only [hshift0] using hcountNat
    have hcast : (active.card : ℝ) ≤
        (referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h' + 1))).ncard := by
      exact_mod_cast hcountNat'
    exact hcast.trans hball.2
  have hfactor : ‖((L : ℂ) ^ 2)⁻¹‖ = (L ^ 2)⁻¹ := by
    simp [norm_inv, norm_pow, Complex.norm_real, abs_of_pos hLpos]
  unfold referenceDensityFiniteShellPairBubble
  rw [hsumDifference, norm_mul, hfactor]
  calc
    (L ^ 2)⁻¹ *
        ‖∑ k : ReferenceDensityRetainedMode L hLpos N,
          (referenceDensityShellPropagator L h chirality (k.1 + p) -
            referenceDensityShellPropagator L h chirality k.1) *
            referenceDensityShellPropagator L h' chirality k.1‖ ≤
      (L ^ 2)⁻¹ * ((active.card : ℝ) * perTerm) :=
        mul_le_mul_of_nonneg_left hsumNorm (by positivity)
    _ ≤ (L ^ 2)⁻¹ *
        (100 * ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * perTerm) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcount hperTerm) (by positivity)
    _ = 100 * Cfd * pnorm * (2 : ℝ) ^ (-2 * h) *
        (2 : ℝ) ^ (-(h' - 1)) * ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) *
          (L ^ 2)⁻¹ := by
            dsimp [perTerm]
            ring

/-- A nonzero periodic integer mode has physical momentum at least the torus fundamental scale.
This lower bound controls the lattice-counting `+1` term uniformly when the external momentum is
in the high-scale finite-difference regime. -/
theorem referenceDensityPeriodicMomentum_norm_ge_inv (L : ℝ) (hL : 0 < L)
    {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    L⁻¹ ≤ momentumNorm (referenceDensityPeriodicMomentum L p) := by
  have hpcoord : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hp (Prod.ext hn.1 hn.2)
  have hcoords : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    rcases hpcoord with hp1 | hp2
    · rcases lt_or_gt_of_ne hp1 with hneg | hpos
      · have hcast : (p.1 : ℝ) ≤ -1 := by
          exact_mod_cast (show p.1 ≤ -1 by omega)
        nlinarith [sq_nonneg (p.2 : ℝ)]
      · have hcast : (1 : ℝ) ≤ (p.1 : ℝ) := by
          exact_mod_cast (show (1 : ℤ) ≤ p.1 by omega)
        nlinarith [sq_nonneg (p.2 : ℝ)]
    · rcases lt_or_gt_of_ne hp2 with hneg | hpos
      · have hcast : (p.2 : ℝ) ≤ -1 := by
          exact_mod_cast (show p.2 ≤ -1 by omega)
        nlinarith [sq_nonneg (p.1 : ℝ)]
      · have hcast : (1 : ℝ) ≤ (p.2 : ℝ) := by
          exact_mod_cast (show (1 : ℤ) ≤ p.2 by omega)
        nlinarith [sq_nonneg (p.1 : ℝ)]
  have hcoordNorm : (1 : ℝ) ≤ momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) := by
    unfold momentumNorm
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hcoords
  have hcoef : 1 / L ≤ 2 * Real.pi / L := by
    rw [div_le_div_iff_of_pos_right hL]
    nlinarith [Real.pi_gt_three]
  have hcoefpos : 0 < 2 * Real.pi / L := by positivity
  have hq : momentumNorm (referenceDensityPeriodicMomentum L p) =
      (2 * Real.pi / L) * momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) := by
    change momentumNorm ((2 * Real.pi / L) * (p.1 : ℝ),
        (2 * Real.pi / L) * (p.2 : ℝ)) = _
    exact momentumNorm_scale ((p.1 : ℝ), (p.2 : ℝ)) _ hcoefpos
  rw [hq]
  have hcoefInv : L⁻¹ ≤ 2 * Real.pi / L := by
    simpa only [one_div] using hcoef
  calc
    L⁻¹ = L⁻¹ * 1 := by ring
    _ ≤ (2 * Real.pi / L) * momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) :=
      mul_le_mul hcoefInv hcoordNorm (by positivity) (by positivity)

/-- Above the external momentum scale, the shifted-lattice `+1` in the shell count is absorbed
by the nonzero periodic lattice gap. Thus comparable shell pairs have a genuinely geometric
high-scale tail. -/
theorem referenceDensityFiniteShellPairBubble_norm_le_highScale_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ)
      (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      h - 2 ≤ h' → h' ≤ h + 2 → p ≠ (0, 0) →
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h - 4) →
      ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
        C * momentumNorm (referenceDensityPeriodicMomentum L p) * (2 : ℝ) ^ (-h) := by
  obtain ⟨C₀, hC₀, hbound⟩ := referenceDensityFiniteShellPairBubble_norm_le_highScale
  refine ⟨64 * C₀, by positivity, ?_⟩
  intro L hL hLpos N h h' chirality p hbelow habove hpne hp
  by_cases hpzero : p = (0, 0)
  · subst p
    rw [referenceDensityFiniteShellPairBubble_zero L hLpos N h h' chirality]
    simp [momentumNorm, referenceDensityPeriodicMomentum]
  have hqmin := referenceDensityPeriodicMomentum_norm_ge_inv L hLpos hpne
  have hpow16 : 16 * (2 : ℝ) ^ (h - 4) = (2 : ℝ) ^ h := by
    rw [show h = (4 : ℤ) + (h - 4) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hq16 : 16 * momentumNorm (referenceDensityPeriodicMomentum L p) ≤
      (2 : ℝ) ^ h := by
    calc
      _ ≤ 16 * (2 : ℝ) ^ (h - 4) := by gcongr
      _ = (2 : ℝ) ^ h := hpow16
  have hLq : 1 ≤ L * momentumNorm (referenceDensityPeriodicMomentum L p) := by
    have hqmin' : 1 / L ≤ momentumNorm (referenceDensityPeriodicMomentum L p) := by
      simpa only [one_div] using hqmin
    have hmul := (div_le_iff₀ hLpos).mp hqmin'
    simpa [mul_comm] using hmul
  have hLscale : 16 ≤ L * (2 : ℝ) ^ h := by
    calc
      16 ≤ 16 * (L * momentumNorm (referenceDensityPeriodicMomentum L p)) := by
        nlinarith [hLq]
      _ = L * (16 * momentumNorm (referenceDensityPeriodicMomentum L p)) := by ring
      _ ≤ L * (2 : ℝ) ^ h := by gcongr
  have hpowPrev : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by
    rw [show h = (h - 1) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hLscalePrev : 8 ≤ L * (2 : ℝ) ^ (h - 1) := by
    have heq : L * (2 : ℝ) ^ h = (L * (2 : ℝ) ^ (h - 1)) * 2 := by
      rw [hpowPrev]
      ring
    nlinarith [hLscale, heq]
  have hexp : h - 1 ≤ h' + 1 := by omega
  have hpow : (2 : ℝ) ^ (h - 1) ≤ (2 : ℝ) ^ (h' + 1) :=
    zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) hexp
  have hcountScale : 1 ≤ L * (2 : ℝ) ^ (h' + 1) := by
    have := mul_le_mul_of_nonneg_left hpow hLpos.le
    linarith [hLscalePrev]
  have hcount :
      ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * (L ^ 2)⁻¹ ≤
        2 * ((2 : ℝ) ^ (h' + 1)) ^ 2 := by
    have hx := hcountScale
    have hx2 : 1 ≤ (L * (2 : ℝ) ^ (h' + 1)) ^ 2 := by nlinarith
    have hsum : (L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1 ≤
        2 * (L * (2 : ℝ) ^ (h' + 1)) ^ 2 := by nlinarith
    calc
      _ ≤ (2 * (L * (2 : ℝ) ^ (h' + 1)) ^ 2) * (L ^ 2)⁻¹ := by
        gcongr
      _ = 2 * ((2 : ℝ) ^ (h' + 1)) ^ 2 := by
        field_simp [ne_of_gt hLpos]
  have hfactorPower :
      (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
        (2 * ((2 : ℝ) ^ (h' + 1)) ^ 2) = (2 : ℝ) ^ (h' - 2 * h + 4) := by
    have hsq : ((2 : ℝ) ^ (h' + 1)) ^ 2 = (2 : ℝ) ^ (2 * (h' + 1)) := by
      calc
        ((2 : ℝ) ^ (h' + 1)) ^ 2 = ((2 : ℝ) ^ (h' + 1)) ^ (2 : ℤ) := by
          exact (zpow_natCast ((2 : ℝ) ^ (h' + 1)) 2).symm
        _ = (2 : ℝ) ^ ((h' + 1) * 2) := by
          rw [← zpow_mul (2 : ℝ) (h' + 1) 2]
        _ = (2 : ℝ) ^ (2 * (h' + 1)) := by congr 1 <;> omega
    calc
      _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-2 * h) *
          (2 : ℝ) ^ (-(h' - 1)) * (2 : ℝ) ^ (2 * (h' + 1)) := by
            rw [hsq]
            norm_num
            ring
      _ = (2 : ℝ) ^ (1 + (-2 * h) + (-(h' - 1)) + 2 * (h' + 1)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = (2 : ℝ) ^ (h' - 2 * h + 4) := by congr 1 <;> omega
  have hexpFinal : h' - 2 * h + 4 ≤ -h + 6 := by omega
  have hpowFinal := zpow_le_zpow_right₀
    (le_of_lt (by norm_num : (1 : ℝ) < 2)) hexpFinal
  have hfactor :
      (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
        ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * (L ^ 2)⁻¹ ≤
        64 * (2 : ℝ) ^ (-h) := by
    calc
      _ = (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
          (((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * (L ^ 2)⁻¹) := by ring
      _ ≤ (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
          (2 * ((2 : ℝ) ^ (h' + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (2 : ℝ) ^ (h' - 2 * h + 4) := hfactorPower
      _ ≤ (2 : ℝ) ^ (-h + 6) := hpowFinal
      _ = 64 * (2 : ℝ) ^ (-h) := by
        rw [show -h + 6 = (-h) + 6 by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
  have hraw := hbound L hL hLpos N h h' chirality p hbelow habove hp
  calc
    ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
        C₀ * momentumNorm (referenceDensityPeriodicMomentum L p) *
          (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
          ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * (L ^ 2)⁻¹ := hraw
    _ ≤ (64 * C₀) * momentumNorm (referenceDensityPeriodicMomentum L p) *
        (2 : ℝ) ^ (-h) := by
          calc
            _ = (C₀ * momentumNorm (referenceDensityPeriodicMomentum L p)) *
                ((2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
                  ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * (L ^ 2)⁻¹) := by ring
            _ ≤ (C₀ * momentumNorm (referenceDensityPeriodicMomentum L p)) *
                (64 * (2 : ℝ) ^ (-h)) := by
                  exact mul_le_mul_of_nonneg_left hfactor
                    (mul_nonneg hC₀.le (momentumNorm_nonneg _))
            _ = (64 * C₀) * momentumNorm (referenceDensityPeriodicMomentum L p) *
                (2 : ℝ) ^ (-h) := by ring

/-- A finite interval of dyadic inverse scales has a geometric bound independent of its upper
endpoint. -/
theorem referenceDensityDyadicInverse_sum_Icc_le (a b : ℤ) (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-j)) ≤ 2 * (2 : ℝ) ^ (-a) := by
  classical
  rw [Int.Icc_eq_finset_map]
  rw [Finset.sum_map]
  have hterm (i : ℕ) :
      (2 : ℝ) ^ (-(a + (i : ℤ))) =
        (2 : ℝ) ^ (-a) * ((1 / 2 : ℝ) ^ i) := by
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [one_div, zpow_neg, zpow_natCast]
  change (∑ i ∈ Finset.range (b + 1 - a).toNat,
      (2 : ℝ) ^ (-(a + (i : ℤ)))) ≤ _
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc
    (2 : ℝ) ^ (-a) *
        ∑ i ∈ Finset.range (b + 1 - a).toNat, (1 / 2 : ℝ) ^ i ≤
      (2 : ℝ) ^ (-a) * 2 :=
        mul_le_mul_of_nonneg_left
          (sum_geometric_two_le _) (zpow_nonneg (by norm_num) _)
    _ = 2 * (2 : ℝ) ^ (-a) := by ring

/-- The dyadic separation weights below a fixed larger shell have a uniform geometric sum. -/
theorem referenceDensityDyadicSeparation_sum_Icc_le (a b h : ℤ)
    (hab : a ≤ b) (hgap : b + 3 ≤ h) :
    (∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-(h - j))) ≤ 1 / 4 := by
  classical
  have hbij :
      (∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-(h - j))) =
        ∑ d ∈ Finset.Icc (h - b) (h - a), (2 : ℝ) ^ (-d) := by
    apply Finset.sum_bij (fun j _ => h - j)
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      simp only [Finset.mem_Icc]
      omega
    · intro j hj k hk heq
      omega
    · intro d hd
      have hd' := Finset.mem_Icc.mp hd
      refine ⟨h - d, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        omega
      · omega
    · intro j hj
      congr 1
  rw [hbij]
  have hsum := referenceDensityDyadicInverse_sum_Icc_le (h - b) (h - a) (by omega)
  have hexp : -(h - b) ≤ (-3 : ℤ) := by omega
  have hpow := zpow_le_zpow_right₀
    (le_of_lt (by norm_num : (1 : ℝ) < 2)) hexp
  calc
    (∑ d ∈ Finset.Icc (h - b) (h - a), (2 : ℝ) ^ (-d)) ≤
        2 * (2 : ℝ) ^ (-(h - b)) := hsum
    _ ≤ 2 * (2 : ℝ) ^ (-3 : ℤ) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (1 / 4 : ℝ) := by norm_num

/-- The separated-shell geometric bound holds on every finite subset of the lower interval. -/
theorem referenceDensityDyadicSeparation_sum_subset_le (S : Finset ℤ) (a b h : ℤ)
    (hS : S ⊆ Finset.Icc a b) (hab : a ≤ b) (hgap : b + 3 ≤ h) :
    (∑ j ∈ S, (2 : ℝ) ^ (-(Int.natAbs (h - j) : ℤ))) ≤ 1 / 4 := by
  have hterm (j : ℤ) (hj : j ∈ Finset.Icc a b) :
      (2 : ℝ) ^ (-(Int.natAbs (h - j) : ℤ)) = (2 : ℝ) ^ (-(h - j)) := by
    have hnon : 0 ≤ h - j := by
      have hj' := Finset.mem_Icc.mp hj
      omega
    rw [Int.natAbs_of_nonneg hnon]
  calc
    (∑ j ∈ S, (2 : ℝ) ^ (-(Int.natAbs (h - j) : ℤ))) ≤
        ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-(Int.natAbs (h - j) : ℤ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hS
          intro j hj hnot
          exact zpow_nonneg (by norm_num) _
    _ = ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-(h - j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm j hj
    _ ≤ 1 / 4 := referenceDensityDyadicSeparation_sum_Icc_le a b h hab hgap

/-- The mixed lower-cutoff propagator formed by summing shell scales `M < h ≤ N`. -/
noncomputable def referenceDensityMixedCutoffPropagator (L : ℝ) (M : ℤ) (N : ℕ)
    (chirality : Bool) (k : ℤ × ℤ) : ℂ :=
  ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
    referenceDensityShellPropagator L h chirality k

/-- The mixed lower-cutoff torus bubble with independent lower scales `M` and `M'`. -/
noncomputable def referenceDensityMixedCutoffBubble (L : ℝ) (hL : 0 < L) (N : ℕ)
    (M M' : ℤ) (chirality : Bool) (p : ℤ × ℤ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ *
    ∑ k : ReferenceDensityRetainedMode L hL N,
      referenceDensityMixedCutoffPropagator L M N chirality (k.1 + p) *
        referenceDensityMixedCutoffPropagator L M' N chirality k.1

/-- Expanding both mixed propagators writes the mixed bubble as the finite sum of its shell-pair
bubbles. This is the algebraic starting point for the three-case estimate.
-/
theorem referenceDensityMixedCutoffBubble_eq_sum_shellPairs (L : ℝ) (hL : 0 < L)
    (N : ℕ) (M M' : ℤ) (chirality : Bool) (p : ℤ × ℤ) :
    referenceDensityMixedCutoffBubble L hL N M M' chirality p =
      ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
        ∑ h' ∈ Finset.Icc (M' + 1) (N : ℤ),
          referenceDensityFiniteShellPairBubble L hL N h h' chirality p := by
  classical
  unfold referenceDensityMixedCutoffBubble referenceDensityFiniteShellPairBubble
  simp only [referenceDensityMixedCutoffPropagator]
  let S := Finset.Icc (M + 1) (N : ℤ)
  let S' := Finset.Icc (M' + 1) (N : ℤ)
  have hprod (k : ReferenceDensityRetainedMode L hL N) :
      (∑ h ∈ S, referenceDensityShellPropagator L h chirality (k.1 + p)) *
        (∑ h' ∈ S', referenceDensityShellPropagator L h' chirality k.1) =
      ∑ h ∈ S, ∑ h' ∈ S',
        referenceDensityShellPropagator L h chirality (k.1 + p) *
          referenceDensityShellPropagator L h' chirality k.1 := by
    rw [Finset.sum_mul_sum]
  have hreorder :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        ∑ h ∈ S, ∑ h' ∈ S',
          referenceDensityShellPropagator L h chirality (k.1 + p) *
            referenceDensityShellPropagator L h' chirality k.1) =
      ∑ h ∈ S, ∑ h' ∈ S',
        ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityShellPropagator L h chirality (k.1 + p) *
            referenceDensityShellPropagator L h' chirality k.1 := by
    calc
      _ = ∑ h ∈ S, ∑ k : ReferenceDensityRetainedMode L hL N,
          ∑ h' ∈ S',
            referenceDensityShellPropagator L h chirality (k.1 + p) *
              referenceDensityShellPropagator L h' chirality k.1 := by
                exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro h hh
        exact Finset.sum_comm
  calc
    _ = ((L : ℂ) ^ 2)⁻¹ *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          ∑ h ∈ S, ∑ h' ∈ S',
            referenceDensityShellPropagator L h chirality (k.1 + p) *
              referenceDensityShellPropagator L h' chirality k.1 := by
          congr 1
          apply Fintype.sum_congr
          intro k
          exact hprod k
    _ = ((L : ℂ) ^ 2)⁻¹ *
        ∑ h ∈ S, ∑ h' ∈ S',
          ∑ k : ReferenceDensityRetainedMode L hL N,
            referenceDensityShellPropagator L h chirality (k.1 + p) *
              referenceDensityShellPropagator L h' chirality k.1 := by
          rw [hreorder]
    _ = _ := by simp [S, S', Finset.mul_sum]

/-- A mixed lower-cutoff propagator has the same quarter-turn phase as each shell. -/
theorem referenceDensityMixedCutoffPropagator_quarterTurn (L : ℝ) (hL : 0 < L)
    (M : ℤ) (N : ℕ) (chirality : Bool) (k : ℤ × ℤ) :
    referenceDensityMixedCutoffPropagator L M N chirality
        (referenceDensityQuarterTurn k) =
      -(if chirality then Complex.I else -Complex.I) *
        referenceDensityMixedCutoffPropagator L M N chirality k := by
  unfold referenceDensityMixedCutoffPropagator
  calc
    (∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
        referenceDensityShellPropagator L h chirality (referenceDensityQuarterTurn k)) =
      ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
        (-(if chirality then Complex.I else -Complex.I)) *
          referenceDensityShellPropagator L h chirality k := by
            apply Finset.sum_congr rfl
            intro h hh
            exact referenceDensityShellPropagator_quarterTurn L hL h chirality k
    _ = -(if chirality then Complex.I else -Complex.I) *
        ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
          referenceDensityShellPropagator L h chirality k := by
            rw [Finset.mul_sum]

/-- The uniform per-shell bubble estimate. -/
theorem referenceDensityPerShellBubbleBound :
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (N : ℕ)
    (h h' : ℤ) (hh : h ≤ (N : ℤ)) (hh' : h' ≤ (N : ℤ))
    (chirality : Bool) (p : ℤ × ℤ),
      ‖referenceDensityFiniteShellPairBubble L (by linarith [hL]) N h h' chirality p‖ ≤
        C * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
  refine ⟨3200, by norm_num, ?_⟩
  intro L hL N h h' hh hh' chirality p
  have hLpos : 0 < L := by linarith
  exact referenceDensityFiniteShellPairBubble_norm_le L hL hLpos N h h' chirality p

/-- The mixed lower-cutoff bubble vanishes at zero external momentum. -/
theorem referenceDensityMixedCutoffBubble_zero (L : ℝ) (hL : 0 < L)
    (N : ℕ) (M M' : ℤ) (chirality : Bool) :
    referenceDensityMixedCutoffBubble L hL N M M' chirality (0, 0) = 0 := by
  unfold referenceDensityMixedCutoffBubble
  have hrot := Equiv.sum_comp (referenceDensityRetainedQuarterTurn L hL N)
    (fun k : ReferenceDensityRetainedMode L hL N =>
      referenceDensityMixedCutoffPropagator L M N chirality k.1 *
        referenceDensityMixedCutoffPropagator L M' N chirality k.1)
  have hsumrot :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityMixedCutoffPropagator L M N chirality
            (referenceDensityQuarterTurn k.1) *
          referenceDensityMixedCutoffPropagator L M' N chirality
            (referenceDensityQuarterTurn k.1)) =
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityMixedCutoffPropagator L M N chirality k.1 *
          referenceDensityMixedCutoffPropagator L M' N chirality k.1 := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          (fun j : ReferenceDensityRetainedMode L hL N =>
            referenceDensityMixedCutoffPropagator L M N chirality j.1 *
              referenceDensityMixedCutoffPropagator L M' N chirality j.1)
            (referenceDensityRetainedQuarterTurn L hL N k) := by
              apply Fintype.sum_congr
              intro k
              rfl
      _ = _ := hrot
  have hnegative :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityMixedCutoffPropagator L M N chirality k.1 *
          referenceDensityMixedCutoffPropagator L M' N chirality k.1) =
      -(∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityMixedCutoffPropagator L M N chirality k.1 *
          referenceDensityMixedCutoffPropagator L M' N chirality k.1) := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityMixedCutoffPropagator L M N chirality
              (referenceDensityQuarterTurn k.1) *
            referenceDensityMixedCutoffPropagator L M' N chirality
              (referenceDensityQuarterTurn k.1) := hsumrot.symm
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          -(referenceDensityMixedCutoffPropagator L M N chirality k.1 *
            referenceDensityMixedCutoffPropagator L M' N chirality k.1) := by
          apply Fintype.sum_congr
          intro k
          rw [referenceDensityMixedCutoffPropagator_quarterTurn L hL M N chirality,
            referenceDensityMixedCutoffPropagator_quarterTurn L hL M' N chirality]
          cases chirality with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
              calc
                (Complex.I * referenceDensityMixedCutoffPropagator L M N false k.1) *
                    (Complex.I * referenceDensityMixedCutoffPropagator L M' N false k.1) =
                    Complex.I ^ 2 *
                      (referenceDensityMixedCutoffPropagator L M N false k.1 *
                        referenceDensityMixedCutoffPropagator L M' N false k.1) := by ring
                _ = -(referenceDensityMixedCutoffPropagator L M N false k.1 *
                    referenceDensityMixedCutoffPropagator L M' N false k.1) := by
                      rw [Complex.I_sq]
                      ring
          | true =>
              simp only [↓reduceIte]
              calc
                (-Complex.I * referenceDensityMixedCutoffPropagator L M N true k.1) *
                    (-Complex.I * referenceDensityMixedCutoffPropagator L M' N true k.1) =
                    Complex.I ^ 2 *
                      (referenceDensityMixedCutoffPropagator L M N true k.1 *
                        referenceDensityMixedCutoffPropagator L M' N true k.1) := by ring
                _ = -(referenceDensityMixedCutoffPropagator L M N true k.1 *
                    referenceDensityMixedCutoffPropagator L M' N true k.1) := by
                      rw [Complex.I_sq]
                      ring
      _ = _ := by rw [Finset.sum_neg_distrib]
  have hzero :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityMixedCutoffPropagator L M N chirality k.1 *
          referenceDensityMixedCutoffPropagator L M' N chirality k.1) = 0 := by
    have htwice := congrArg (fun z : ℂ => z +
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityMixedCutoffPropagator L M N chirality k.1 *
          referenceDensityMixedCutoffPropagator L M' N chirality k.1) hnegative
    have h2 : (2 : ℂ) *
        (∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityMixedCutoffPropagator L M N chirality k.1 *
            referenceDensityMixedCutoffPropagator L M' N chirality k.1) = 0 := by
      linear_combination htwice
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hp : ∀ k : ReferenceDensityRetainedMode L hL N, k.1 + (0, 0) = k.1 := by
    intro k
    ext <;> simp
  simp_rw [hp]
  rw [hzero]
  simp

/-! ### Per-shell bubble estimate

```lean
theorem referenceDensityPerShellBubbleBound :
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (N : ℕ)
    (h h' : ℤ) (hh : h ≤ (N : ℤ)) (hh' : h' ≤ (N : ℤ))
    (chirality : Bool) (p : ℤ × ℤ),
      ‖referenceDensityFiniteShellPairBubble L (by linarith [hL]) N h h' chirality p‖ ≤
        C * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ))
```

- Constant: the absolute constant is witnessed by `C = 3200`.
- Torus and cutoff: the second conjunct quantifies over `L ≥ 1` and `N : ℕ`.
- Shell scales: `h`, `h'` satisfy the UV restrictions `h ≤ N` and `h' ≤ N`.
- Chirality and external momentum: `chirality` and `p` quantify universally.
- Conclusion: the finite shell-pair bubble has the uniform dyadic separation bound.
 -/

/-! ### Mixed zero-momentum cancellation

```lean
theorem referenceDensityMixedCutoffBubble_zero (L : ℝ) (hL : 0 < L)
    (N : ℕ) (M M' : ℤ) (chirality : Bool) :
    referenceDensityMixedCutoffBubble L hL N M M' chirality (0, 0) = 0
```

- Torus and UV cutoff: `L > 0` and `N` specify the retained finite torus modes.
- Independent lower scales: `M` and `M'` select the two mixed shell sums.
- Chirality: `chirality` selects the propagator phase.
- Conclusion: the mixed bubble cancels at zero external momentum by quarter-turn symmetry.
 -/

/-! ### Supporting statement — finite shell-pair expansion

```lean
theorem referenceDensityMixedCutoffBubble_eq_sum_shellPairs (L : ℝ) (hL : 0 < L)
    (N : ℕ) (M M' : ℤ) (chirality : Bool) (p : ℤ × ℤ) :
    referenceDensityMixedCutoffBubble L hL N M M' chirality p =
      ∑ h ∈ Finset.Icc (M + 1) (N : ℤ),
        ∑ h' ∈ Finset.Icc (M' + 1) (N : ℤ),
          referenceDensityFiniteShellPairBubble L hL N h h' chirality p
```

- Cutoffs: `M`, `M'`, and `N` are the two lower endpoints and common upper endpoint.
- Chirality and external momentum: `chirality` and `p` select the shell-pair summand.
- Conclusion: finite distributivity expands the mixed bubble into all shell pairs. The analytic
  three-case bound is not part of this identity.
 -/

/-! ### Supporting statement — shell support separation

```lean
theorem referenceDensityShellPair_active_externalMomentum_le
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0) :
    momentumNorm (referenceDensityPeriodicMomentum L p) <
      (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1)
```

- Shell supports: `hh` and `hh'` assert simultaneous activity at the shifted and unshifted modes.
- Conclusion: their annular upper radii bound the physical external momentum. This is the support
  separation input for the first two cases of the mixed estimate.
 -/

/-! ### Physical torus shell finite difference

```lean
theorem referenceDensityTorusShellPropagator_finiteDifference :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (h : ℤ) (chirality : Bool) (k p : ℤ × ℤ),
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm (referenceDensityShellMomentum L k) →
      (2 : ℝ) ^ (h - 4) ≤
        momentumNorm (referenceDensityShellMomentum L (k + p)) →
      ‖referenceDensityShellPropagator L h chirality (k + p) -
        referenceDensityShellPropagator L h chirality k‖ ≤
        C * (2 : ℝ) ^ (-2 * h) *
          momentumNorm (referenceDensityPeriodicMomentum L p)
```

- Torus carrier: `k` is an antiperiodic shifted mode and `p` an integer periodic shift.
- Shell scale and chirality: `h` and `chirality` select the source-scale propagator.
- High-scale region: both translated physical momenta lie outside `2^(h-4)`.
- Conclusion: the finite difference costs `2^(-2h)` times the physical shift size, uniformly
  over the shifted lattice, as needed in the third case of the three-case shell-pair estimate.
 -/

/-! ### High-scale shell-pair finite-difference bound

```lean
theorem referenceDensityFiniteShellPairBubble_norm_le_highScale :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ)
      (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      h - 2 ≤ h' → h' ≤ h + 2 →
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h - 4) →
      ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
        C * momentumNorm (referenceDensityPeriodicMomentum L p) *
          (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (-(h' - 1)) *
          ((L * (2 : ℝ) ^ (h' + 1)) ^ 2 + 1) * (L ^ 2)⁻¹
```

- Torus and cutoff: `L`, `hL`, `hLpos`, and `N` specify the finite carrier.
- Shell scales: `h` and `h'` differ by at most two dyadic scales.
- High-scale condition: the periodic momentum is at most `2^(h-4)`.
- Conclusion: zero-momentum cancellation and finite differences bound each pair by its shifted
  annulus count. The explicit count factor remains to be simplified when summing the UV tail.
 -/

/-! ### Supporting statement — shell-pair support exclusion

```lean
theorem referenceDensityFiniteShellPairBubble_zero_of_largeMomentum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ)
    (hp : (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) ≤
      momentumNorm (referenceDensityPeriodicMomentum L p)) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0
```

- Torus and shells: `L`, `hL`, `N`, `h`, and `h'` specify the finite shell-pair bubble.
- External momentum: `hp` places the shift outside the sum of the two shell support radii.
- Conclusion: no retained mode activates both shell factors, so the bubble vanishes.
 -/

/-! ### Supporting statement — reverse separated-shell support

```lean
theorem referenceDensityShellPair_active_externalMomentum_ge_of_reverseGap
    (L : ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceDensityShellCutoff L h (k + p) ≠ 0)
    (hh' : referenceDensityShellCutoff L h' k ≠ 0)
    (hgap : h + 3 ≤ h') :
    (2 : ℝ) ^ (h' - 2) <
      momentumNorm (referenceDensityPeriodicMomentum L p)
```

- Active supports: `hh` and `hh'` require overlap at the shifted and unshifted modes.
- Shell order: `hgap` makes the unshifted shell larger by at least three scales.
- Conclusion: the external momentum is bounded below by the larger shell scale.
 -/

/-! ### Supporting statement — reverse separated-shell bubble exclusion

```lean
theorem referenceDensityFiniteShellPairBubble_zero_of_reverseGap_smallMomentum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hgap : h + 3 ≤ h')
    (hp : momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h' - 2)) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality p = 0
```

- Torus and shells: `L`, `hL`, `N`, `h`, and `h'` specify the shell-pair bubble.
- Momentum regime: `hgap` orders the shells and `hp` keeps the shift below the larger support.
- Conclusion: the supports cannot meet, so the pair bubble vanishes.
 -/

/-! ### Supporting statement — nonzero periodic momentum gap

```lean
theorem referenceDensityPeriodicMomentum_norm_ge_inv (L : ℝ) (hL : 0 < L)
    {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    L⁻¹ ≤ momentumNorm (referenceDensityPeriodicMomentum L p)
```

- Torus: `L` and `hL` specify a positive side length.
- Mode: `hp` requires a nonzero integer periodic mode.
- Conclusion: its physical momentum is at least the fundamental scale `1/L`.
 -/

/-! ### Supporting statement — high-scale shell-pair decay

```lean
theorem referenceDensityFiniteShellPairBubble_norm_le_highScale_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ)
      (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ),
      h - 2 ≤ h' → h' ≤ h + 2 → p ≠ (0, 0) →
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ (2 : ℝ) ^ (h - 4) →
      ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
        C * momentumNorm (referenceDensityPeriodicMomentum L p) * (2 : ℝ) ^ (-h)
```

- Torus and cutoffs: `L`, `hL`, `hLpos`, and `N` quantify over the finite carrier.
- Scales: `h` and `h'` differ by at most two, and `p ≠ (0,0)` is the nonzero shift.
- High-scale condition: `hp` puts the shift below `2^(h-4)`.
- Conclusion: the shell-pair bubble has a geometric tail `C |p| 2^(-h)`.
 -/

/-! ### Supporting statement — dyadic geometric sums

```lean
theorem referenceDensityDyadicInverse_sum_Icc_le (a b : ℤ) (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-j)) ≤ 2 * (2 : ℝ) ^ (-a)

theorem referenceDensityDyadicSeparation_sum_Icc_le (a b h : ℤ)
    (hab : a ≤ b) (hgap : b + 3 ≤ h) :
    (∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (-(h - j))) ≤ 1 / 4
```

- Interval: `hab` bounds the finite integer interval.
- Separation: `hgap` puts the fixed larger shell at least three scales above it.
- Conclusion: the inverse dyadic weights are geometrically summable, uniformly in interval size.
 -/

end TiltedIsing.Impl.RG
