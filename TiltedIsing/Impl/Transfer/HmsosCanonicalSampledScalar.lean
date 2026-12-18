-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalFiniteSourceComparison
import Mathlib.Tactic

/-! # Marked scalar coefficients on the canonical sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- The scalar contraction at positive source order `m + 1`. Tuples are
ordered and may repeat edges. Coefficients include the Taylor normalization
(§5.5.1 [`sec:bulk-sources`]; eq. (5.40) [`eq:finite-source-shell-difference`]). -/
@[expose] noncomputable def hmsosSampledScalarOrder {E : Finset CoefficientRgEdge}
    (m : ℕ) (K : (Fin (m + 1) → E) → ℂ) (A : CoefficientRgFiniteSource E) : ℂ :=
  ∑ e : Fin (m + 1) → E, K e * ∏ i, A (e i)

/-- Marked Taylor coefficients for an actual scalar increment or difference.
The exponential mark or the terminal scale factor is common to all positive
orders. The expansion concerns the centered readout (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosSampledScalarTaylorRows (E : Finset CoefficientRgEdge) (r B factor : ℝ)
    (f : CoefficientRgFiniteSource E → ℂ) where
  coefficient : (m : ℕ) → (Fin (m + 1) → E) → ℂ
  bound : ∀ m e, ‖coefficient m e‖ ≤ B ^ (m + 1) * factor
  expansion : ∀ A, ‖A‖ ≤ r → f A = ∑' m, hmsosSampledScalarOrder m (coefficient m) A

/-- The three source-only coefficient estimates at the same finite sampled
prefix. `bulkUV` and `bulkShell` are the ultraviolet and source-only terms
of that member. In the instantiation the latter is the
`sourceRGSampledSourceOnlyScaleTerm`; the finite shells are read from the
centered connected outputs, including the bare annulus at index zero.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
structure HmsosCanonicalSampledScalarInputs (T : RGTorusShape) (D : InfraredShellData)
    (S : HmsosCanonicalStoppedSourceReadouts) (E : Finset CoefficientRgEdge) (r B c : ℝ)
    (bulkUV : CoefficientRgFiniteSource E → ℂ)
    (bulkShell : ℕ → CoefficientRgFiniteSource E → ℂ) where
  ultraviolet : HmsosSampledScalarTaylorRows E r B
    (Real.exp (-c * Real.sqrt ((T.scale : ℝ) * D.dStar.val)))
    (fun A => S.ultraviolet E A - bulkUV A)
  shells : ∀ j < S.J, HmsosSampledScalarTaylorRows E r B
    (dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * D.dStar.val) j)
    (fun A => S.shell E j A - bulkShell j A)
  terminal : HmsosSampledScalarTaylorRows E r B
    (Real.sqrt (infraredScale D (S.J + 1))) (S.terminal E)

private theorem sampledScalarTaylor_norm_le {E : Finset CoefficientRgEdge} {r B factor : ℝ}
    {f : CoefficientRgFiniteSource E → ℂ} (R : HmsosSampledScalarTaylorRows E r B factor f)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hf : 0 ≤ factor)
    (hdisc : (E.card : ℝ) * B * r ≤ 1 / 2)
    (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ r) : ‖f A‖ ≤ factor := by
  classical
  let a := (E.card : ℝ) * B * r
  let F m := hmsosSampledScalarOrder m (R.coefficient m) A
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have horder (m : ℕ) : ‖F m‖ ≤ (1 / 2 : ℝ) ^ m * (factor / 2) := by
    calc
      _ ≤ ∑ e : Fin (m + 1) → E, ‖R.coefficient m e * ∏ i, A (e i)‖ := norm_sum_le _ _
      _ ≤ ∑ _e : Fin (m + 1) → E, (B ^ (m + 1) * factor) * r ^ (m + 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul, norm_prod]
        have hsource : (∏ i, ‖A (e i)‖) ≤ r ^ (m + 1) := by
          calc
            _ ≤ ∏ _ : Fin (m + 1), r := Finset.prod_le_prod₀
              (fun _ _ => norm_nonneg _) (fun i _ => (norm_le_pi_norm A (e i)).trans hA)
            _ = _ := by simp
        exact mul_le_mul (R.bound m e) hsource (by positivity) (by positivity)
      _ = a ^ (m + 1) * factor := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        dsimp only [a]
        rw [mul_pow, mul_pow]
        ring
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) * factor :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hdisc _) hf
      _ = _ := by rw [pow_succ]; ring
  have hg : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m * (factor / 2)) :=
    (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num)).mul_right _
  have hsum := hg.of_nonneg_of_le (fun m => norm_nonneg (F m)) horder
  rw [R.expansion A hA]
  calc
    ‖∑' m, F m‖ ≤ ∑' m, ‖F m‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m * (factor / 2) := hsum.tsum_le_tsum horder hg
    _ = factor := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

private theorem sampledScalar_uv_le {d d₀ c N : ℝ} (hd : 0 < d) (hd₀ : d ≤ d₀)
    (hc : 0 < c) (hN : 0 < N) :
    Real.exp (-c * Real.sqrt (N * d₀)) ≤
      (c * Real.sqrt d)⁻¹ * N ^ (-(1 / 2) : ℝ) := by
  have hroot : Real.sqrt (N * d) ≤ Real.sqrt (N * d₀) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd₀ hN.le)
  let u := c * Real.sqrt (N * d)
  have hu : 0 < u := mul_pos hc (Real.sqrt_pos.2 (mul_pos hN hd))
  have hdecay : Real.exp (-u) ≤ u⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hu ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u))
  have hu' : u ≤ c * Real.sqrt (N * d₀) := mul_le_mul_of_nonneg_left hroot hc.le
  calc
    _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ u⁻¹ := hdecay
    _ = _ := by
      dsimp only [u]
      rw [Real.sqrt_mul hN.le, Real.rpow_neg hN.le, ← Real.sqrt_eq_rpow]
      ring

private theorem sampledScalar_terminal_le {N s lo : ℝ} (hN : 0 < N)
    (hstop : N * s ≤ 2 * lo) :
    Real.sqrt s ≤ Real.sqrt (2 * lo) * N ^ (-(1 / 2) : ℝ) := by
  rw [Real.rpow_neg hN.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.sqrt_pos.2 hN)).mpr
  rw [mul_comm, ← Real.sqrt_mul hN.le]
  exact Real.sqrt_le_sqrt hstop

set_option backward.isDefEq.respectTransparency false in
/-- Supply `scalarPieces` at every sampled stop chosen on the empty-source
tail. The source amplitude is guarded by the maximum of the empty and
specified support cutoffs. The Taylor radius and tail bound are common
to the sampled bulk family; the constant in the conclusion is chosen
before any active temperature, torus or twist. This sums the source
orders in the finite-size estimate, leaving the shell sum to
`hmsosStoppedScalar_sub_le_of_shells` (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledScalarPieces_of_sharedStop
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {Member : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → Type*}
    {Coordinates : ∀ {β ξ w}, Member β ξ w → RGTorusShape → (Fin 3 → ℂ) → Type*}
    (X : HmsosCanonicalSharedSampledStop K hK W Member Coordinates)
    {d lo c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (B L : Finset CoefficientRgEdge → ℝ) (hB : ∀ E, 0 < B E)
    (hdisc : ∀ E, (E.card : ℝ) * B E * X.sourceRadius E ≤ 1 / 2)
    (bulkTail : ∀ β hlarge hβ ξ hξ w hw E,
      let m := X.member β hlarge hβ ξ hξ w hw
      let U := (X.response m).sourceFunctional E
      X.sourceRadius E ≤ U.smallerRadius ∧ U.tailConstant ≤ L E)
    (stop : ∀ β hlarge hβ ξ hξ w hw T (hT : T ∈ ((FH K hK).slice β).tori)
        (hN : X.Ncan β ∅ ≤ (T.scale : ℕ)) y hy hyunit,
      let m := X.member β hlarge hβ ξ hξ w hw
      let S := X.readouts (X.coordinates β hlarge hβ ξ hξ w hw T hT hN y hy hyunit)
      d ≤ (X.cutoff m).shell.dStar.val ∧
        (T.scale : ℝ) * infraredScale (X.cutoff m).shell (S.J + 1) ≤ 2 * lo)
    (rows : ∀ β hlarge hβ ξ hξ w hw T (hT : T ∈ ((FH K hK).slice β).tori)
        (hN : X.Ncan β ∅ ≤ (T.scale : ℕ)) y hy hyunit E,
      max (X.Ncan β ∅) (X.Ncan β E) ≤ (T.scale : ℕ) →
      let m := X.member β hlarge hβ ξ hξ w hw
      let S := X.readouts (X.coordinates β hlarge hβ ξ hξ w hw T hT hN y hy hyunit)
      Nonempty (HmsosCanonicalSampledScalarInputs T (X.cutoff m).shell S E
        (X.sourceRadius E) (B E) c (X.sampledUltraviolet m E) (X.sampledShell m E))) :
    ∃ C : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < C E) ∧
      ∀ β hlarge hβ ξ hξ w hw T (hT : T ∈ ((FH K hK).slice β).tori)
        (hN : X.Ncan β ∅ ≤ (T.scale : ℕ)) y hy hyunit E,
        max (X.Ncan β ∅) (X.Ncan β E) ≤ (T.scale : ℕ) →
        let m := X.member β hlarge hβ ξ hξ w hw
        let S := X.readouts (X.coordinates β hlarge hβ ξ hξ w hw T hT hN y hy hyunit)
        let U := (X.response m).sourceFunctional E
        ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ X.sourceRadius E →
          ‖A‖ ≤ U.smallerRadius ∧ U.tailConstant ≤ C E ∧
          ‖S.ultraviolet E A - U.ultraviolet A‖ ≤ C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ∧
          ‖S.terminal E A‖ ≤ C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ∧
          ∀ j < S.J, ‖S.shell E j A - U.scaleTerm j A‖ ≤ C E *
            dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * (X.cutoff m).shell.dStar.val) j := by
  let C E := max (max 1 (L E)) (max (c * Real.sqrt d)⁻¹ (Real.sqrt (2 * lo)))
  have hC₁ (E) : 1 ≤ C E := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, fun E => zero_lt_one.trans_le (hC₁ E), ?_⟩
  intro β hlarge hβ ξ hξ w hw T hT hN y hy hyunit E hNE m S U A hA
  obtain ⟨hr, htail⟩ := bulkTail β hlarge hβ ξ hξ w hw E
  obtain ⟨hfloor, hstop⟩ := stop β hlarge hβ ξ hξ w hw T hT hN y hy hyunit
  obtain ⟨R⟩ := rows β hlarge hβ ξ hξ w hw T hT hN y hy hyunit E hNE
  have hN₀ : 0 < (T.scale : ℝ) := Nat.cast_pos.mpr T.scale.pos
  have hx : 0 ≤ (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hN₀.le _
  have hnorm {factor : ℝ} {f : CoefficientRgFiniteSource E → ℂ}
      (R : HmsosSampledScalarTaylorRows E (X.sourceRadius E) (B E) factor f) (hf : 0 ≤ factor) :
      ‖f A‖ ≤ factor :=
    sampledScalarTaylor_norm_le R (X.sourceRadius_pos E).le (hB E).le hf (hdisc E) A hA
  refine ⟨hA.trans hr, htail.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_, ?_, ?_⟩
  · change ‖S.ultraviolet E A - ((X.response m).sourceFunctional E).ultraviolet A‖ ≤ _
    rw [X.ultraviolet_eq m E]
    exact (hnorm R.ultraviolet (Real.exp_pos _).le).trans ((sampledScalar_uv_le hd hfloor hc hN₀).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hx))
  · exact (hnorm R.terminal (Real.sqrt_nonneg _)).trans ((sampledScalar_terminal_le hN₀ hstop).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hx))
  · intro j hj
    change ‖S.shell E j A - ((X.response m).sourceFunctional E).scaleTerm j A‖ ≤ _
    rw [X.shell_eq m E]
    have hfactor : 0 ≤ dyadicSourceTerm (1 / 2) c
        ((T.scale : ℝ) * (X.cutoff m).shell.dStar.val) j := by
      unfold dyadicSourceTerm dyadicWeight
      positivity
    exact (hnorm (R.shells j hj) hfactor).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hC₁ E) hfactor)

end TiltedIsing.Impl.Transfer

end
