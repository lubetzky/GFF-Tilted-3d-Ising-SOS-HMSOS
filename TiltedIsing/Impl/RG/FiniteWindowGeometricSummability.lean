-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowOrderedMajorant
public import TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
public import TiltedIsing.Impl.RG.FiniteWindowFieldMajorant
public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Tactic

/-! # Geometric comparison for finite-window seed coefficients

The ordered BBF measures have an exponential total-variation bound. The normalized lift preserves
it, and testing against the finite Fourier fields costs a factor depending only on the period and
the tested Grassmann monomial. Consequently the seed coefficients are geometrically bounded from
order two onward, which gives a common small-coupling radius at each physical window (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The finite-window seed coefficients have an order-two geometric majorant. The exponential
base is independent of the auxiliary period and tested monomial; the prefactor may depend on both
(the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeWindowSeedCoeff_norm_le_geometric_majorant (w : Window) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ B
      (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))),
      ∃ T : ℝ≥0, ∀ r, 2 ≤ r →
        ‖seedCoeff w B r S‖ ≤ T * K^r := by
  obtain ⟨K, hK, hordered⟩ := nativeWindowOrderedVariation_norm_le_pow w
  refine ⟨K, hK, ?_⟩
  intro B S
  obtain ⟨T, hfield⟩ := nativeWindowSeedCoeff_norm_le_of_lift_variation w B S
  refine ⟨T, ?_⟩
  intro r hr
  let m : ℝ≥0 := K^r
  have horderedBound : ∀ (β : Fin S.card → Bool × Bool) (o : Slots S.card 0),
      (ordered w r (Fin.elim0 : Fin 0 → Bool) β o).variation Set.univ ≤
        (m : ℝ≥0∞) := by
    intro β o
    have h := hordered r S.card hr β o
    simpa [m, ENNReal.coe_pow] using h
  have hlift := nativeWindowLift_preserves_variation_bound w r S.card m horderedBound
  exact hfield r m hlift

/-- At each fixed physical window, the seed power series is summable for all auxiliary periods
and tested monomials on a common positive radius depending only on the window. Orders zero and one
are finite initial terms; the order-two geometric majorant controls the tail. -/
theorem nativeWindowSeedCoeff_summable_small_of_ordered_majorant (w : Window) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ B
      (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) (g : ℝ),
      |g| < ρ →
        Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r S) := by
  obtain ⟨K, hK, hmajorant⟩ := nativeWindowSeedCoeff_norm_le_geometric_majorant w
  let k : ℝ := (K : ℝ)
  let ρ : ℝ := 1 / k
  have hk1 : 1 ≤ k := by exact_mod_cast hK
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  refine ⟨ρ, ?_, ?_⟩
  · dsimp [ρ]
    positivity
  · intro B S g hg
    obtain ⟨T, hT⟩ := hmajorant B S
    let q : ℝ := |g| * k
    have hq0 : 0 ≤ q := by positivity
    have hgdiv : |g| < 1 / k := by simpa [ρ] using hg
    have hq1 : q < 1 := by
      dsimp [q]
      exact (lt_div_iff₀ hkpos).mp hgdiv
    have hgeom : Summable (fun r : ℕ => q^r) :=
      summable_geometric_of_lt_one hq0 hq1
    have hboundSeries : Summable (fun r : ℕ => (T : ℝ) * q^r) :=
      hgeom.mul_left (T : ℝ)
    have hnormBound : ∀ᶠ r : ℕ in Filter.atTop,
        ‖(g : ℂ)^r * seedCoeff w B r S‖ ≤ (T : ℝ) * q^r := by
      filter_upwards [Filter.eventually_atTop.2 ⟨2, fun r hr => hr⟩] with r hr
      have hcoef := hT r hr
      have hcoefR : ‖seedCoeff w B r S‖ ≤ (T : ℝ) * k^r := by
        simpa [k, NNReal.coe_pow] using hcoef
      calc
        ‖(g : ℂ)^r * seedCoeff w B r S‖ ≤
            ‖(g : ℂ)^r‖ * ‖seedCoeff w B r S‖ := norm_mul_le _ _
        _ = |g|^r * ‖seedCoeff w B r S‖ := by simp [Complex.norm_real]
        _ ≤ |g|^r * ((T : ℝ) * k^r) :=
          mul_le_mul_of_nonneg_left hcoefR (pow_nonneg (abs_nonneg g) r)
        _ = (T : ℝ) * q^r := by
          dsimp [q]
          rw [mul_pow]
          ring
    exact Summable.of_norm_bounded_eventually_nat hboundSeries hnormBound

/-- The direct finite-window seed majorant supplies the summability conjunct of
`ScalarHistoryRegularity`, with its small-coupling radius fixed before the auxiliary period and
field monomial (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeWindowSeedSummability_conjunct (w : Window) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ g : ℝ, |g| < ρ →
      ∀ᶠ B : ℝ in Filter.atTop,
        ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)),
          Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r S) := by
  obtain ⟨ρ, hρ, hsum⟩ := nativeWindowSeedCoeff_summable_small_of_ordered_majorant w
  refine ⟨ρ, hρ, ?_⟩
  intro g hg
  filter_upwards [] with B
  intro S
  exact hsum B S g hg

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
