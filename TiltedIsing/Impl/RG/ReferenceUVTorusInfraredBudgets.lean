-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
public import TiltedIsing.Impl.RG.ReferenceUVShellGram
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic

/-! # Base budgets of the reference UV shells at infrared scales (route (a))

This file supplies the scale inputs of the one-step estimates at the infrared
scales `j_L - 1 < k ≤ 0` of a torus of fixed side `L`: the shells below the first
antiperiodic momentum vanish identically, the Gram bound `1000 * 2^j` holds at every
scale, and the weighted edge mass of a shell is at most `C L² e^{2κ₀√L} 2^{-k}` at
every scale.

## Inventory: where the chain uses `0 ≤ h` or `0 < k`

Method: a script listed, for every declaration of `ReferenceUV*.lean` with a hypothesis
`0 ≤ h`, `0 < h`, `0 ≤ k`, `0 < k` or `0 ≤ j`, every line of its proof that mentions the
hypothesis. 46 files, 66 declarations. All but the leaves below only FORWARD the
hypothesis to the next lemma of the chain (their proofs are scale-generic).

Leaves (the proof itself uses the restriction):
* (L1) `referenceUV_finiteShell_gram` (`ReferenceUVShellGram`): uses `1 ≤ 2^j` only to get
 `1 ≤ L 2^j` for the lattice count. Handled here for all `j`
 (`referenceUV_finiteShell_gram_allScales`): if `L 2^j < 1` the shell is empty.
* (L2) `referenceUV_torusShell_assignmentWeight_le` and the reserves of
 `ReferenceUVTorusShellBranchingWeights` (via `hΓ : 1 ≤ 1000 * 2^h` in
 `ReferenceUVTorusShellOrderedNorm`, `ReferenceUVTorusShellArityBound`,
 `ReferenceUVTorusShellArityDifferenceNorm`): `Γ^⌊Σc/2⌋ ≤ √Γ^{Σc}` needs `Γ ≥ 1` when `Σc`
 is odd. At a non-empty infrared shell `L 2^h > π/√2`, so `Γ = 1000·2^h > 2221/L`, which
 is `< 1` once `L > 2221`. Two remedies: (i) a parity argument (odd
 contracted counts are unbalanced and contribute zero, cf.
 `referenceUV_torusPlacedCumulant_eq_zero_of_unbalanced`), threaded into the ordered norm;
 (ii) for `b ≥ 2` absorb the lost factor `Γ^{-1/2}` into the edge budget
 (`μ ↦ μ·max(1, Γ^{-1/2})`), which only changes the constant `C` of the edge budget.
* (L3) the edge budget `hEdge` (`0 < k` in `referenceUV_torusShellAndBubbleBudgets`, through
 `referenceUV_finiteShell_weighted_mass`, which uses `1 ≤ 2^h` to dominate the Steiner
 weight by the shell decay). Supplied here at all scales with an `L`-dependent constant
 (`referenceUV_torusShellEdgeMass_le_allScales`). The bubble budget (second clause) is
 NOT extended here.
* (L4) the scalar/dangerous sector: `referenceUV_torusDangerousDifference_le_of_scalarMass`
 (`2^{-hq} ≤ 1`, `uvNormScale h ≤ 1`), `uvNormScale_le_cutoffPower`
 (`ReferenceUVTorusScalarCutoffMemory`), `scalar_source_factor_le`
 (`ReferenceUVTorusHigherScalarBounds`), `referenceUV_torusTestedScalarDifferenceOrderMass_zero_le`
 (`omega`), and the `0 < k` edge inputs of `ReferenceUVTorusScalarScaleBudget`,
 `ReferenceUVTorusCutoffAbsoluteInputs`, `ReferenceUVTorusHigherScalarComparison`. At
 `h < 0` these factors are `≤ 4^{|h|}`, bounded at fixed `L`, but they change the
 constants in the CONCLUSIONS, so these lemmas need restated versions.
* `referenceUV_shellBranchingParameter_le` uses `0 ≤ h`, but the chain consumes the exact
 identity `referenceUV_shellBranchingParameter_eq_scaled` (no restriction).

Consequence for route (a): an abstract edge budget alone does not make the one-step lemmas
available at negative scales; (L1) is handled here, (L2) and (L4) need new versions of
the ordered/branching norms and of the scalar lemmas, and every forwarding lemma between
the leaves and `referenceUV_torusCutoffDecay_of_dangerousStep` (about 45 declarations,
about 5600 lines in the fermionic chain alone) needs a version without `0 ≤ h`.

Observation for route (b) (dilation), not used here: a shell is non-empty only when
`L 2^h > π/√2` (`referenceDensityShellCutoff_eq_zero_of_small`), so after the dilation
`x ↦ 2^{t} x` with `L' = 2^{t} L ∈ (2, 4]` every non-empty infrared shell of side `L` becomes
a shell at a scale `≥ 0` of side `L' ≥ 1`, where the reference bounds apply unchanged.
## Statement
* `referenceDensityScaleCutoff_eq_zero_of_small`, `referenceDensityShellCutoff_eq_zero_of_small`,
 `referenceDensityFiniteTorusShellKernel_eq_zero_of_small`: premise `L * 2^h ≤ 2`, `0 < L`;
 all antiperiodic modes, all `N`, `ω`, `x`. Helpers (definition of the shells; momenta `(2π/L)(ℤ² + (1/2,1/2))`).
* `referenceUV_finiteShell_gram_allScales`: as `referenceUV_finiteShell_gram`
 with the premise `0 ≤ j` removed; same constant `1000 * 2^j`; premises `0 < L`, `1 ≤ L`.
* `referenceUV_torusShellEdgeMass_le_allScales` (O2 step (2), base edge budget): `∃ κ₀ C > 0`
 (absolute) `∀ L ≥ 1, M, h ≤ M, ω, κ ≤ κ₀`: weighted edge mass `≤ C L² e^{2κ₀√L} 2^{-h}`.
 Quantifier order: constants before `L`; the only volume dependence is the explicit factor
 `L² e^{2κ₀√L}`. At `h ≥ 0` it is implied by `referenceUV_torusShellEdgeMass_le` (whose
 sharper `C 2^{-h}` is kept there). No premise beyond the displayed ones.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.RG

private theorem intSq_add_half_ge (k : ℤ) : (1 : ℝ)/4 ≤ ((k : ℝ) + 1/2)^2 := by
  have hk : (0 : ℤ) ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h | h
    · positivity
    · nlinarith
  have hk' : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hk
  nlinarith

/-- Below the first antiperiodic momentum the cumulative scale cutoff vanishes:
every antiperiodic mode has `|p| ≥ √2 π / L ≥ 2 · 2^h` when `L 2^h ≤ 2`. -/
theorem referenceDensityScaleCutoff_eq_zero_of_small (L : ℝ) (hL : 0 < L) (h : ℤ)
    (hs : L * (2 : ℝ)^h ≤ 2) (k : ℤ × ℤ) : referenceDensityScaleCutoff L h k = 0 := by
  unfold referenceDensityScaleCutoff honeycombShellCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : 0 < (2 : ℝ)^h := by positivity
  set t : ℝ := (2 : ℝ)^(-h) * (2 * Real.pi / L) with ht
  have htπ : Real.pi ≤ t := by
    rw [ht, zpow_neg, ← div_eq_inv_mul, div_div, le_div_iff₀ (by positivity)]
    have := Real.pi_pos
    nlinarith
  have hq : ((2 : ℝ)^(-h) • referenceDensityShellMomentum L k).1 ^ 2 +
      ((2 : ℝ)^(-h) • referenceDensityShellMomentum L k).2 ^ 2 =
      t^2 * (((k.1 : ℝ) + 1/2)^2 + ((k.2 : ℝ) + 1/2)^2) := by
    simp only [referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ht]
    ring
  rw [hq]
  have h1 := intSq_add_half_ge k.1
  have h2' := intSq_add_half_ge k.2
  have hπ : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have ht2 : 9 ≤ t^2 := by nlinarith
  have : 4 ≤ t^2 * (((k.1 : ℝ) + 1/2)^2 + ((k.2 : ℝ) + 1/2)^2) := by nlinarith
  linarith

/-- A reference shell below the first antiperiodic momentum is identically zero. -/
theorem referenceDensityShellCutoff_eq_zero_of_small (L : ℝ) (hL : 0 < L) (h : ℤ)
    (hs : L * (2 : ℝ)^h ≤ 2) (k : ℤ × ℤ) : referenceDensityShellCutoff L h k = 0 := by
  have hs' : L * (2 : ℝ)^(h-1) ≤ 2 := by
    calc L * (2 : ℝ)^(h-1) ≤ L * (2 : ℝ)^h :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hL.le
      _ ≤ 2 := hs
  unfold referenceDensityShellCutoff
  rw [referenceDensityScaleCutoff_eq_zero_of_small L hL h hs,
    referenceDensityScaleCutoff_eq_zero_of_small L hL (h-1) hs', sub_zero]

/-- The finite torus shell kernel vanishes below the first antiperiodic momentum. -/
theorem referenceDensityFiniteTorusShellKernel_eq_zero_of_small (L : ℝ) (hL : 0 < L)
    (N : ℕ) (h : ℤ) (hs : L * (2 : ℝ)^h ≤ 2) (ω : Bool) (x : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel L hL N h ω x = 0 := by
  unfold referenceDensityFiniteTorusShellKernel
  simp [referenceDensityShellPropagator, referenceDensityShellCutoff_eq_zero_of_small L hL h hs]

/-- The Gram representation of `referenceUV_finiteShell_gram` at EVERY scale `j`, with the
same constant `1000 * 2^j`. Where `L 2^j < 1` the shell is empty
(`referenceDensityShellCutoff_eq_zero_of_small`). -/
theorem referenceUV_finiteShell_gram_allScales (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (j : ℤ) (ω : Bool) :
    let μ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, referenceDensityFiniteTorusShellKernel L hL M j ω (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ 1000 * (2 : ℝ)^j) ∧
      (∀ y, ‖B y‖^2 ≤ 1000 * (2 : ℝ)^j) := by
  classical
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
  have hscale : (2 : ℝ)^(-(j-1)) = 2/s := by
    rw [show -(j-1) = 1-j by omega, zpow_sub₀ (by norm_num), zpow_one]
  have hconst : (L^2)⁻¹ * (S.card : ℝ) * (2 : ℝ)^(-(j-1)) ≤ 1000*s := by
    by_cases hLs : 1 ≤ L*s
    · have hcard : (S.card : ℝ) ≤ 100 * ((L * (2*s))^2 + 1) := by
        have hn : S.card ≤ (referenceDensityShiftedLatticeBall L ((2 : ℝ)^(j+1))).ncard := by
          have hz (k : ℤ × ℤ) : k + (0, 0) = k := by ext <;> simp
          simpa [S, referenceUV_shellActive, hz] using
            referenceDensityShellActiveModes_card_le L hL₁ hL M j (0, 0)
        have hn' := referenceDensityShiftedLatticeBall_ncard_le L ((2 : ℝ)^(j+1)) hL₁
          (by positivity)
        have he : (2 : ℝ)^(j+1) = 2*s := by
          rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
        have hcast : (S.card : ℝ) ≤
            ((referenceDensityShiftedLatticeBall L ((2 : ℝ)^(j+1))).ncard : ℝ) := by
          exact_mod_cast hn
        exact hcast.trans (by simpa only [he] using hn'.2)
      have hsq : 1 ≤ (L*s)^2 := one_le_pow₀ hLs
      calc
        _ ≤ (L^2)⁻¹ * (500*(L*s)^2) * (2/s) := by
          rw [hscale]
          gcongr
          nlinarith only [hcard, hsq]
        _ = _ := by field_simp; ring
    · have hsmall : L * (2 : ℝ)^j ≤ 2 := by dsimp [s] at hLs; linarith
      have hS : S = ∅ := by
        apply Finset.filter_false_of_mem
        intro k _
        simpa using referenceDensityShellCutoff_eq_zero_of_small L hL j hsmall k.1
      rw [hS, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
      positivity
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

private theorem planarWeight_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := fun t : ℝ => (1 + t)^2 * Real.exp (-a * Real.sqrt t))]
  have hint (n : ℕ) : IntegrableOn
      (fun t : ℝ => t ^ n * Real.exp (-a * Real.sqrt t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (n : ℝ))
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) ha)
  have hsum := (hint 1).add (((hint 2).const_mul 2).add (hint 3))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, hdim, Nat.reduceSub, pow_one, smul_eq_mul]
  ring

/-- The weighted edge mass of a reference shell at EVERY scale `h ≤ M` of a torus of side
`L ≥ 1`, with the volume-dependent factor `L² e^{2κ₀√L}`. At `h ≥ 0` this is
`referenceUV_torusShellEdgeMass_le`; below the first antiperiodic momentum the shell
vanishes; in between (`h < 0`, `L 2^h > 2`) the Steiner weight is bounded by its value at
`|x| = L` and the factor `(1 + |x|)² ≤ (1 + 2^h|x|)² 4^{-h}` is paid by `4^{-h} ≤ L²/4`. -/
theorem referenceUV_torusShellEdgeMass_le_allScales :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L → ∀ (M : ℕ) (h : ℤ) (ω : Bool) (κ : ℝ),
        h ≤ M → κ ≤ κ₀ →
          (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤
            ENNReal.ofReal (C * (L^2 * Real.exp (2*κ₀*Real.sqrt L)) * (2 : ℝ)^(-h)) := by
  obtain ⟨κ₁, C₁, hκ₁, hC₁, hUV⟩ := referenceUV_torusShellEdgeMass_le 1 one_pos
  obtain ⟨C₀, a, hC₀, ha, hdec⟩ := referenceUV_finiteShell_decay 2 two_pos
  let G := fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)
  have hG : Integrable G := planarWeight_integrable a ha
  let I := ∫ x, G x
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨κ₁, C₁ + C₀*(I+1), hκ₁, by positivity, ?_⟩
  intro L _ hL hL₁ M h ω κ hM hκ
  set E := Real.exp (2*κ₁*Real.sqrt L) with hEdef
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hW : 1 ≤ L^2 * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL₁) hE
  have h2 : 0 < (2 : ℝ)^(-h) := by positivity
  have hCC : 0 ≤ C₀*(I+1) := by positivity
  rcases le_or_gt 0 h with h0 | h0
  · refine (hUV L hL M h ω κ h0 hM ?_ hκ).trans (ENNReal.ofReal_le_ofReal ?_)
    · exact one_le_mul_of_one_le_of_one_le hL₁ (one_le_zpow₀ (by norm_num) h0)
    · calc C₁ * (2 : ℝ)^(-h) ≤ (C₁ + C₀*(I+1)) * (2 : ℝ)^(-h) := by gcongr; linarith
        _ = (C₁ + C₀*(I+1)) * 1 * (2 : ℝ)^(-h) := by ring
        _ ≤ _ := by gcongr
  rcases le_or_gt (L * (2 : ℝ)^h) 2 with hs | hs
  · have hz : ∀ z, referenceUV_torusShellEdgeMass L hL M h ω κ z = 0 := by
      intro z
      unfold referenceUV_torusShellEdgeMass
      simp [referenceDensityFiniteTorusShellKernel_eq_zero_of_small L hL M h hs]
    simp only [hz, MeasureTheory.lintegral_zero]
    exact bot_le
  let s : ℝ := (2 : ℝ)^h
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := (zpow_lt_one_of_neg₀ (by norm_num) h0).le
  have hsinv : (2 : ℝ)^(-h) = s⁻¹ := zpow_neg _ _
  let F := fun x : ℝ × ℝ => ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2*κ*Real.sqrt ‖x‖))
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hF : Continuous F := by
    unfold F referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hi : Integrable F m := hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hn : 0 ≤ᵐ[m] F := Filter.Eventually.of_forall fun x => by unfold F; positivity
  change (∫⁻ z, ENNReal.ofReal (F (referenceUV_squareCellLift L z)) ∂volume) ≤ _
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hF.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  apply ENNReal.ofReal_le_ofReal
  have hM' : Integrable (fun x : ℝ × ℝ => C₀ * E * s⁻¹ * G (s • x)) :=
    (hG.comp_smul hs0.ne').const_mul _
  have hdom (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall (0 : ℝ × ℝ) (L/2)) :
      F x ≤ C₀ * E * s⁻¹ * G (s • x) := by
    have hx' : ‖x‖ ≤ L / 2 := by simpa [dist_zero_right] using hx
    have hk := hdec L hL M h ω x hM hs.le hx'
    have hlin : 1 + ‖x‖ ≤ (1 + s*‖x‖)/s := by
      rw [le_div_iff₀ hs0]; nlinarith [norm_nonneg x]
    have hsq : (1 + ‖x‖)^2 ≤ ((1 + s*‖x‖)/s)^2 := pow_le_pow_left₀ (by positivity) hlin 2
    have hexp : Real.exp (2*κ*Real.sqrt ‖x‖) ≤ E := by
      rw [hEdef]
      apply Real.exp_le_exp.mpr
      have hr : Real.sqrt ‖x‖ ≤ Real.sqrt L := Real.sqrt_le_sqrt (by linarith)
      have hr0 : 0 ≤ Real.sqrt ‖x‖ := Real.sqrt_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hκ hr0, mul_le_mul_of_nonneg_left hr hκ₁.le]
    have hGs : G (s • x) = (1 + s*‖x‖)^2 * Real.exp (-a * Real.sqrt (s*‖x‖)) := by
      simp only [G, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    rw [hGs]
    calc F x ≤ (C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖))) * (((1 + s*‖x‖)/s)^2 * E) := by
          unfold F
          gcongr
      _ = C₀ * E * s⁻¹ * ((1 + s*‖x‖)^2 * Real.exp (-a * Real.sqrt (s*‖x‖))) := by
          field_simp
  have hint : (∫ x, C₀ * E * s⁻¹ * G (s • x)) = C₀ * E * s⁻¹ * ((s^2)⁻¹ * I) := by
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs0.le)]
    rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
  have hs2 : (s^2)⁻¹ ≤ L^2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  calc (∫ x in Metric.closedBall (0 : ℝ × ℝ) (L/2), F x)
      ≤ ∫ x in Metric.closedBall (0 : ℝ × ℝ) (L/2), C₀ * E * s⁻¹ * G (s • x) :=
        setIntegral_mono_on hi hM'.integrableOn measurableSet_closedBall hdom
    _ ≤ ∫ x, C₀ * E * s⁻¹ * G (s • x) :=
        setIntegral_le_integral hM' (Filter.Eventually.of_forall fun _ => by
          dsimp [G]; positivity)
    _ = C₀ * E * s⁻¹ * ((s^2)⁻¹ * I) := hint
    _ ≤ C₀ * E * s⁻¹ * (L^2 * (I + 1)) := by gcongr; nlinarith
    _ ≤ (C₁ + C₀*(I+1)) * (L^2 * E) * (2 : ℝ)^(-h) := by
        rw [hsinv]
        have : C₀ * E * s⁻¹ * (L^2 * (I + 1)) = (C₀*(I+1)) * (L^2 * E) * s⁻¹ := by ring
        rw [this]
        gcongr
        linarith

end TiltedIsing.Impl.RG
