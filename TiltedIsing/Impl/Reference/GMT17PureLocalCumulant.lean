-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
public import TiltedIsing.Impl.Reference.GMT17PureLocalBetaEstimate
public import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Construction lemma, sub-step (2): the vacuum factor and the connected expansion of one step

One step of the pure-local recursion is `V^{(J+1)} = logNormalized (∫ P_g(dξ) exp X)`, with
`X = V̂^{(J)}(φ + ξ)` (`GMT20Parameters.pureLocalStepExponent`) and the single-scale covariance
`g` (`pureLocalStepCovariance`). The source's expansion of this step is GMT17 (6.52), GMT20
(6.49)–(6.52): the logarithm of the Gaussian integral is the sum of the truncated expectations,
`V^{(J+1)}(φ) = Σ_{n≥1} (1/n!) E^T_g(X; n)` with the constant removed, and the constant is the
logarithm of the vacuum factor. In this file the truncated expectations enter through the ordinary
logarithmic coefficients of the moment series `Σ_n λⁿ E(Xⁿ)/n!`
(`RG.firstSourceOrdinaryLogCoefficient`, `RG.firstSourceExternalMomentSeries`); their identification
with the repeated-input cumulant is `RG.FirstSourcesRepeatedLogarithm`.

* `scalarPart_partialWick_expTrunc_eq_exp_of_summable`: if the scalar logarithmic coefficients are
 absolutely summable, the vacuum factor is `exp(Σ c_n)`, hence nonzero.
* `GMT20Parameters.pureLocal_vacuum_of_summable`: the vacuum clause of `PureLocalConstruction`
 at every step follows from the eventual (in `L`) absolute summability of the scalar logarithmic
 coefficients at every step. The induction over steps uses `scalarPart_logNormalized`: a nonzero
 vacuum factor makes the next potential scalar-free, so the next exponent is scalar-free and the
 exponential is exact (`GMT17PureLocalNilpotent`).
* `logNormalized_partialWick_expTrunc_of_summable`: the connected expansion of one step: if all
 coordinates of the logarithmic coefficients are absolutely summable, then
 `logNormalized (∫ P_g exp X) = S - scalarPart S`, `S = Σ_n c_n`, and the vacuum factor is
 `exp (scalarPart S)`.

The summability premises are the cluster (BBF/Gram) bound of sub-step (3); they are premises of
conditional helpers (`..._of_summable`), not source statements.

Project closure: Mathlib, `Reference/*` (Mathlib-only), and the Mathlib-only resummation chain
`RG/FirstSources{FormalExponential, AnalyticResummation}` and its imports.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TwoBlock

namespace TwoBlock

variable {m : ℕ}

/-- The generators have zero scalar part. -/
theorem scalarPart_gen (i : Fin (4 * m)) : scalarPart (gen i : Alg m) = 0 := by
  rw [scalarPart_apply, gen]
  simp [ExteriorAlgebra.algebraMapInv]

theorem scalarPart_phi (plus : Bool) (a : Fin m) : scalarPart (phi plus a : Alg m) = 0 :=
  scalarPart_gen _

/-- The vacuum factor of a scalar-free exponent, given absolutely summable scalar logarithmic
coefficients: `∫ P_g(dξ) e^{X}|_{φ=0} = exp(Σ_n c_n) ≠ 0`. Conditional helper: the summability
premise is the cluster bound. -/
theorem scalarPart_partialWick_expTrunc_eq_exp_of_summable (g : Fin m → ℂ) {X : Alg m}
    (hX : scalarPart X = 0)
    (hsum : Summable fun n => ‖RG.firstSourceOrdinaryLogCoefficient
      (RG.firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick g) X) n‖) :
    scalarPart (partialWick g (expTrunc X)) = Complex.exp (∑' n,
      RG.firstSourceOrdinaryLogCoefficient
        (RG.firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick g) X) n) := by
  set E : Alg m →ₗ[ℂ] ℂ := scalarPart ∘ₗ partialWick g
  have hf : PowerSeries.coeff 0 (RG.firstSourceExternalMomentSeries E X) = 1 := by
    simp [RG.firstSourceExternalMomentSeries, E, partialWick_one, scalarPart_one]
  have h := RG.firstSourceOrdinary_exp_log_tsum_of_summable _ hf hsum
  rw [Complex.exp_eq_exp_ℂ, h]
  rw [tsum_eq_sum (s := Finset.range (4 * m + 2)) fun n hn => ?_]
  · simp only [RG.firstSourceExternalMomentSeries, PowerSeries.coeff_mk, expTrunc, map_sum,
      map_smul, smul_eq_mul, E, LinearMap.comp_apply]
  · simp only [Finset.mem_range, not_lt] at hn
    simp [RG.firstSourceExternalMomentSeries,
      pow_eq_zero_of_scalarPart_eq_zero_of_le hX (by omega : 4 * m + 1 ≤ n)]

theorem scalarPart_partialWick_expTrunc_ne_zero_of_summable (g : Fin m → ℂ) {X : Alg m}
    (hX : scalarPart X = 0)
    (hsum : Summable fun n => ‖RG.firstSourceOrdinaryLogCoefficient
      (RG.firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick g) X) n‖) :
    scalarPart (partialWick g (expTrunc X)) ≠ 0 := by
  rw [scalarPart_partialWick_expTrunc_eq_exp_of_summable g hX hsum]
  exact Complex.exp_ne_zero _

/-- The logarithmic coefficients of the `Alg m`-valued moment series of one step. -/
noncomputable def stepLogCoefficient (g : Fin m → ℂ) (X : Alg m) (n : ℕ) : Alg m :=
  RG.firstSourceOrdinaryLogCoefficient (RG.firstSourceExternalMomentSeries (partialWick g) X) n

/-- Their coordinatewise sums `S = Σ_n c_n`, coordinate by coordinate. -/
noncomputable def stepLogSum (g : Fin m → ℂ) (X : Alg m) : Alg m :=
  ∑ U, (∑' n, (basis m).coord U (stepLogCoefficient g X n)) • basis m U

set_option backward.isDefEq.respectTransparency false in
/-- **Connected expansion of one step** (GMT17 (6.52), GMT20 (6.49)–(6.52)), conditional helper:
if every coordinate of the logarithmic coefficients `c_n` of `λ ↦ ∫ P_g(dξ) e^{λX}` is absolutely
summable, then with `S = Σ_n c_n` the vacuum factor is `exp(scalarPart S)` and
`logNormalized (∫ P_g e^{X}) = S - scalarPart S`. The summability premise is the cluster bound. -/
theorem partialWick_expTrunc_of_summable (g : Fin m → ℂ) {X : Alg m} (hX : scalarPart X = 0)
    (hsum : ∀ U, Summable fun n => ‖(basis m).coord U (stepLogCoefficient g X n)‖) :
    scalarPart (partialWick g (expTrunc X)) = Complex.exp (scalarPart (stepLogSum g X)) ∧
      logNormalized (partialWick g (expTrunc X)) =
        stepLogSum g X - algebraMap ℂ (Alg m) (scalarPart (stepLogSum g X)) := by
  let _ : FiniteDimensional ℂ (Alg m) := Module.Finite.of_basis (basis m)
  let _ : NormedRing (Alg m) := RG.firstSourceFiniteAlgebraNormedRing (Alg m)
  let _ : NormedAlgebra ℂ (Alg m) := RG.firstSourceFiniteAlgebraNormedAlgebra (Alg m)
  have _ : NormOneClass (Alg m) := RG.firstSourceFiniteAlgebra_normOne (Alg m)
  have _ : CompleteSpace (Alg m) := RG.firstSourceFiniteAlgebra_complete (Alg m)
  have hrep : ∀ x : Alg m, ∑ U, (basis m).coord U x • basis m U = x := fun x => by
    simp [Module.Basis.coord_apply]
  set c := stepLogCoefficient g X with hc
  set S := stepLogSum g X with hS
  -- the exponential of a scalar-free element is `expTrunc`
  have hexp : ∀ Y : Alg m, scalarPart Y = 0 → NormedSpace.exp Y = expTrunc Y := by
    intro Y hY
    rw [NormedSpace.exp_eq_tsum ℂ, expTrunc]
    refine tsum_eq_sum fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    rw [pow_eq_zero_of_scalarPart_eq_zero_of_le hY (by omega), smul_zero]
  -- coordinatewise summability gives norm summability and the tsum `S`
  have hcs : ∀ U, Summable fun n => (basis m).coord U (c n) := fun U => (hsum U).of_norm
  have hnorm : Summable fun n => ‖c n‖ := by
    have hs : Summable (fun n => ∑ U, ‖(basis m).coord U (c n)‖ * ‖basis m U‖) :=
      summable_sum (fun U _ => (hsum U).mul_right _)
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    calc ‖c n‖ = ‖∑ U, (basis m).coord U (c n) • basis m U‖ := by
          rw [hrep]
      _ ≤ ∑ U, ‖(basis m).coord U (c n) • basis m U‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul]
  have htsum : ∑' n, c n = S := by
    calc ∑' n, c n = ∑' n, ∑ U, (basis m).coord U (c n) • basis m U := by
          simp only [hrep]
      _ = ∑ U, ∑' n, (basis m).coord U (c n) • basis m U :=
          Summable.tsum_finsetSum fun U _ => (hcs U).smul_const _
      _ = S := by
          rw [hS, stepLogSum]
          exact Finset.sum_congr rfl fun U _ => (hcs U).tsum_smul_const _
  -- the resummation identity of `RG.FirstSourcesAnalyticResummation`
  let E : Alg m →L[ℂ] Alg m := LinearMap.toContinuousLinearMap (partialWick g)
  have hE1 : E 1 = 1 := partialWick_one g
  have hkey := RG.firstSourceFunctional_exp_log_of_summable E hE1 X hnorm
  change NormedSpace.exp (∑' n, c n) = partialWick g (NormedSpace.exp X) at hkey
  rw [htsum, hexp X hX] at hkey
  -- split `S = s + S₀`
  set s := scalarPart S with hs
  set S₀ := S - algebraMap ℂ (Alg m) s with hS₀
  have hS₀0 : scalarPart S₀ = 0 := by rw [hS₀, map_sub, scalarPart_algebraMap, sub_self]
  have hsplit : NormedSpace.exp S = Complex.exp s • expTrunc S₀ := by
    have hrad : ∀ Y : Alg m, Y ∈ Metric.eball (0 : Alg m) (NormedSpace.expSeries ℂ (Alg m)).radius :=
      fun Y => by
        rw [NormedSpace.expSeries_radius_eq_top]
        exact edist_lt_top _ _
    have hSS : S = algebraMap ℂ (Alg m) s + S₀ := by rw [hS₀]; abel
    rw [hSS, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Algebra.commutes s S₀)
      (hrad _) (hrad _), ← NormedSpace.algebraMap_exp_comm, hexp S₀ hS₀0, Complex.exp_eq_exp_ℂ,
      Algebra.smul_def]
  rw [hsplit] at hkey
  have hne : Complex.exp s ≠ 0 := Complex.exp_ne_zero s
  refine ⟨?_, ?_⟩
  · rw [← hkey, map_smul, scalarPart_expTrunc_of_scalarPart_eq_zero hS₀0, smul_eq_mul, mul_one]
  · rw [← hkey, logNormalized_smul hne, logNormalized_expTrunc hS₀0]

end TwoBlock

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

theorem scalarPart_phiMode (L : ℝ) (plus : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    scalarPart (phiMode c0 L plus n w) = 0 := by
  classical
  unfold phiMode
  split_ifs
  · exact scalarPart_phi _ _
  · exact map_zero _

theorem scalarPart_localQuartic (L : ℝ) : scalarPart (localQuartic c0 L) = 0 := by
  simp [localQuartic, map_sum, scalarPart_mul, scalarPart_phiMode]

theorem scalarPart_localQuadratic (L : ℝ) (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    scalarPart (localQuadratic c0 L nu grad) = 0 := by
  simp [localQuadratic, map_sum, scalarPart_mul, scalarPart_phiMode]

/-- The exponent `X = V̂^{(J)}(φ + ξ)` of step `J`, `V̂ = tF + R V^{(J)}(φ/√(1+z_J))`. -/
noncomputable def pureLocalStepExponent (t : ℝ) (j : ℕ) (L : ℝ) : Alg (irDim c0 L) :=
  let r := limitLocalValues c0 (P.pureLocalPotential c0 t j)
  let z := P.scalarRatio r
  let RV := P.pureLocalPotential c0 t j L - localQuadratic c0 L r.nu r.grad -
    r.quartic • localQuartic c0 L
  substitute ((t : ℂ) • localQuartic c0 L + rescaleEven ((1 + z)⁻¹) RV)

/-- The single-scale covariance of step `J`: `L² f̃_J/D̄_ω` at the absorbed shell. -/
noncomputable def pureLocalStepCovariance (t : ℝ) (j : ℕ) (L : ℝ) : Fin (irDim c0 L) → ℂ :=
  P.shellCovariance c0 L j (P.pureLocalScalarRatio c0 t j)

theorem pureLocalStepArgument_eq (t : ℝ) (j : ℕ) (L : ℝ) :
    P.pureLocalStepArgument c0 t j L =
      partialWick (P.pureLocalStepCovariance c0 t j L) (expTrunc (P.pureLocalStepExponent c0 t j L)) :=
  rfl

/-- The scalar logarithmic coefficients of step `J` at volume `L`: the coefficients of
`log ∫ P_g(dξ) e^{λX}|_{φ=0}` in `λ`, i.e. `(1/n!)` times the scalar truncated expectations. -/
noncomputable def pureLocalVacuumLogCoefficient (t : ℝ) (j : ℕ) (L : ℝ) (n : ℕ) : ℂ :=
  RG.firstSourceOrdinaryLogCoefficient (RG.firstSourceExternalMomentSeries
    (scalarPart ∘ₗ partialWick (P.pureLocalStepCovariance c0 t j L))
    (P.pureLocalStepExponent c0 t j L)) n

/-- A scalar-free potential gives a scalar-free exponent. -/
theorem scalarPart_pureLocalStepExponent {t : ℝ} {j : ℕ} {L : ℝ}
    (hV : scalarPart (P.pureLocalPotential c0 t j L) = 0) :
    scalarPart (P.pureLocalStepExponent c0 t j L) = 0 := by
  simp only [pureLocalStepExponent, scalarPart_substitute, map_add, map_smul,
    scalarPart_rescaleEven, map_sub, hV, scalarPart_localQuartic, scalarPart_localQuadratic,
    smul_zero, sub_zero, add_zero]

/-- The vacuum clause of one step, given the cluster summability at that step. -/
theorem scalarPart_pureLocalStepArgument_ne_zero_of_summable {t : ℝ} {j : ℕ} {L : ℝ}
    (hV : scalarPart (P.pureLocalPotential c0 t j L) = 0)
    (hsum : Summable fun n => ‖P.pureLocalVacuumLogCoefficient c0 t j L n‖) :
    scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0 :=
  scalarPart_partialWick_expTrunc_ne_zero_of_summable _
    (P.scalarPart_pureLocalStepExponent c0 hV) hsum

/-- Scalar-freeness and vacuum nonvanishing propagate along the steps, eventually in `L`. -/
theorem pureLocal_scalarFree_and_vacuum_of_summable {t : ℝ}
    (hsum : ∀ J, ∀ᶠ L in atTop, Summable fun n => ‖P.pureLocalVacuumLogCoefficient c0 t J L n‖)
    (J : ℕ) : ∀ᶠ L in atTop, scalarPart (P.pureLocalPotential c0 t J L) = 0 ∧
      scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 := by
  induction J with
  | zero =>
    filter_upwards [hsum 0] with L hL
    have hV : scalarPart (P.pureLocalPotential c0 t 0 L) = 0 := by
      change scalarPart (0 : Alg (irDim c0 L)) = 0
      exact map_zero _
    exact ⟨hV, P.scalarPart_pureLocalStepArgument_ne_zero_of_summable c0 hV hL⟩
  | succ J ih =>
    filter_upwards [ih, hsum (J + 1)] with L hL hL'
    have hV : scalarPart (P.pureLocalPotential c0 t (J + 1) L) = 0 := by
      rw [pureLocalPotential_succ]
      exact scalarPart_logNormalized hL.2
    exact ⟨hV, P.scalarPart_pureLocalStepArgument_ne_zero_of_summable c0 hV hL'⟩

/-- **Vacuum clause of the construction lemma from the cluster summability** (conditional
helper). If, at every step `J`, the scalar logarithmic coefficients are absolutely summable for
all large `L`, then the vacuum factor of every step is eventually nonzero. -/
theorem pureLocal_vacuum_of_summable {t : ℝ}
    (hsum : ∀ J, ∀ᶠ L in atTop, Summable fun n => ‖P.pureLocalVacuumLogCoefficient c0 t J L n‖)
    (J : ℕ) : ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 :=
  (P.pureLocal_scalarFree_and_vacuum_of_summable c0 hsum J).mono fun _ h => h.2

/-- **Connected expansion of the pure-local step** (GMT17 (6.52)), conditional helper: on a
scalar-free potential, if every coordinate of the logarithmic coefficients of step `J` is
absolutely summable, then `V^{(J+1)} = S - scalarPart S` with `S = Σ_n c_n`, and the vacuum factor
is `exp (scalarPart S)`. -/
theorem pureLocalPotential_succ_eq_connected_of_summable {t : ℝ} {j : ℕ} {L : ℝ}
    (hV : scalarPart (P.pureLocalPotential c0 t j L) = 0)
    (hsum : ∀ U, Summable fun n => ‖(basis _).coord U (stepLogCoefficient
      (P.pureLocalStepCovariance c0 t j L) (P.pureLocalStepExponent c0 t j L) n)‖) :
    scalarPart (P.pureLocalStepArgument c0 t j L) = Complex.exp (scalarPart (stepLogSum
      (P.pureLocalStepCovariance c0 t j L) (P.pureLocalStepExponent c0 t j L))) ∧
    P.pureLocalPotential c0 t (j + 1) L =
      stepLogSum (P.pureLocalStepCovariance c0 t j L) (P.pureLocalStepExponent c0 t j L) -
        algebraMap ℂ _ (scalarPart (stepLogSum (P.pureLocalStepCovariance c0 t j L)
          (P.pureLocalStepExponent c0 t j L))) :=
  partialWick_expTrunc_of_summable _ (P.scalarPart_pureLocalStepExponent c0 hV) hsum

/-- The construction obligation reduces to three clauses on one `t`-interval: convergence of the
local values, `‖z_J‖ < 1/2`, and the cluster summability of the scalar logarithmic coefficients
(which gives the vacuum clause). Conditional helper. -/
theorem pureLocalConstruction_of_summable
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      (∀ J : ℕ, LocalValuesConverge c0 (P.pureLocalPotential c0 t J)) ∧
      (∀ J : ℕ, ‖P.pureLocalScalarRatio c0 t J‖ < 1 / 2) ∧
      ∀ J : ℕ, ∀ᶠ L in atTop, Summable fun n => ‖P.pureLocalVacuumLogCoefficient c0 t J L n‖) :
    P.PureLocalConstruction c0 := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun t ht J => ⟨(h t ht).1 J, (h t ht).2.1 J, ?_⟩⟩
  exact P.pureLocal_vacuum_of_summable c0 (h t ht).2.2 J

end GMT20Parameters

end TiltedIsing.Impl.Reference
