-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
public import TiltedIsing.Impl.RG.CriticalFlowHistoryNorms
import Mathlib.Tactic

/-! # Complex histories for the normalized canonical beta

§5.4.2 [`sec:critical-flow`]. Complex scalar absorption uses the complex slope
coefficient itself. In particular it does not take its real part as
in the physical real-history readout.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Complex history before the analytic estimates. The quadratic jet
uses the engineering units at the output of the preceding step. -/
structure SourceCriticalComplexHistory where
  q : ℕ → (Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)
  lambda : ℕ → ℂ

/-- The domain in §5.4.2 [`sec:critical-flow`], with the enlargement encoded in R. -/
@[expose] def SourceCriticalComplexHistory.InDomain
    (H : SourceCriticalComplexHistory) (R : ℝ) : Prop :=
  (∀ k, criticalFlowHistoryWeight k * ‖H.q k‖ ≤ R) ∧
    ∀ k, ‖H.lambda k‖ ≤ R

/-- Product of the absorbed complex scalar ratios through step j. -/
@[expose] def criticalComplexCumulativeNormalization (z : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => criticalComplexCumulativeNormalization z j * (1 + z (j + 1))

/-- The multiplier in the outer chart, with only earlier scalar jets. -/
@[expose] noncomputable def criticalComplexShells
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (reference : Bool) :
    SourceRGNormalizedShells :=
  fun j w => jetWickAdaptedRunningMultiplier D j w
    (fun q => 1 + z j * (adaptedInfraredCutoff D j q : ℂ))
    (criticalComplexCumulativeNormalization z (j - 1)) (1 + z j) reference

/-- Unrescaled output before the scalar absorption of the current step. -/
@[expose] noncomputable def criticalComplexCanonicalUnrescaled
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory)
    (V₀ : JetKernel D.shell.p) (z : ℕ → ℂ) (reference : Bool) (j : ℕ) :
    JetKernel D.shell.p :=
  letI _sampling : JetSamplingKernel := jetF54SamplingKernel D
  let p : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨fun w => (H.q k).1 w / 2, (H.q k).2, H.lambda k⟩,
      fun k => if k < j then 1 + z (k + 1) else 1⟩
  let G := sourceRGIntegration D (criticalComplexShells D z reference)
  G.integration j (G.flowInput D.shell p V₀ j)

/-- Pure reference history on the complex quartic coordinates. -/
@[expose] def criticalComplexPureHistory (l : ℕ → ℂ) : SourceCriticalComplexHistory :=
  ⟨fun _ => 0, l⟩

/-- The complex scalar recurrence is computed from the slope on the
pure quartic history. Each right-hand side reads only an input prefix. -/
@[expose] noncomputable def criticalComplexScalarHistory
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 =>
    let z := fun k => if _h : k < j + 1 then criticalComplexScalarHistory D l k else 0
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j
    let slope := (U.localReadout (infraredScale D.shell (j + 1))).slope 0 0
    slope / linearDispersion D.shell 0 (jetMomentumBasis 0)
termination_by n => n
decreasing_by exact _h

/-- A shell compares cumulative normalization only up to its input
scale, also on the complex history domain. -/
theorem criticalComplexCumulativeNormalization_congr_prefix
    {z z' : ℕ → ℂ} (j : ℕ) (h : ∀ k ≤ j, z k = z' k) :
    criticalComplexCumulativeNormalization z j = criticalComplexCumulativeNormalization z' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [criticalComplexCumulativeNormalization, criticalComplexCumulativeNormalization, h _ le_rfl,
        ih (fun k hk => h k (Nat.le_succ_of_le hk))]

/-- Extension of the prescribed scalar prefix does not change an
unrescaled complex jet. The shell at j uses z through j and field
rescaling at j has not been applied. -/
theorem criticalComplexCanonicalUnrescaled_congr_prefix
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalComplexHistory)
    (V₀ : JetKernel D.shell.p) {z z' : ℕ → ℂ} (reference : Bool) (j : ℕ)
    (hz : ∀ k ≤ j, z k = z' k) :
    criticalComplexCanonicalUnrescaled D H V₀ z reference j =
      criticalComplexCanonicalUnrescaled D H V₀ z' reference j := by
  let sampling : JetSamplingKernel := jetF54SamplingKernel D
  let A (u : ℕ → ℂ) (k : ℕ) := sourceRGShellPairing D (criticalComplexShells D u reference k)
  let p (u : ℕ → ℂ) : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨fun w => (H.q k).1 w / 2, (H.q k).2, H.lambda k⟩,
      fun k => if k < j then 1 + u (k + 1) else 1⟩
  have ha (k : ℕ) (hk : k ≤ j) : A z k = A z' k := by
    have hZ := criticalComplexCumulativeNormalization_congr_prefix (z := z) (z' := z') (k - 1)
      (fun l hl => hz l (hl.trans ((Nat.sub_le k 1).trans hk)))
    change sourceRGShellPairing D (criticalComplexShells D z reference k) =
      sourceRGShellPairing D (criticalComplexShells D z' reference k)
    apply congrArg (sourceRGShellPairing D)
    funext w q
    simp only [criticalComplexShells, hz k hk, hZ]
  have hp (k : ℕ) (hk : k < j) : (p z).normalization k = (p z').normalization k := by
    simp only [p, ite_eq_left hk, hz (k + 1) (Nat.succ_le_of_lt hk)]
  have hI := canonicalIrrelevantFlow_congr_prefix D.shell V₀ (g := A z) (g' := A z')
    (H := p z) (H' := p z') j (fun k hk => ha k hk.le) (fun _ _ => rfl) hp
  change (jetKernelCanonicalIntegration (A z)).integration j
      ((jetKernelCanonicalIntegration (A z)).flowInput D.shell (p z) V₀ j) =
    (jetKernelCanonicalIntegration (A z')).integration j
      ((jetKernelCanonicalIntegration (A z')).flowInput D.shell (p z') V₀ j)
  rw [canonicalIntegration_congr_step j (ha j le_rfl)]
  simp only [JetKernelIntegration.flowInput, hI]
  rfl

/-- The causal normalization is the scalar readout of its own
unrescaled complex reference recursion at every scale. -/
theorem criticalComplexScalarHistory_step
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (j : ℕ) :
    let z := criticalComplexScalarHistory D l
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j
    z (j + 1) = ((U.localReadout (infraredScale D.shell (j + 1))).slope 0 0) /
      linearDispersion D.shell 0 (jetMomentumBasis 0) := by
  dsimp only
  conv_lhs => rw [criticalComplexScalarHistory]
  have h := criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory l)
    (JetKernel.zero D.shell.p)
    (z := fun k => if _h : k < j + 1 then criticalComplexScalarHistory D l k else 0)
    (z' := criticalComplexScalarHistory D l) true j
    (fun k hk => dite_eq_left (Nat.lt_succ_of_le hk))
  rw [h]

/-- Halving the readout scale doubles the dimensionless mass of a fixed kernel. -/
theorem criticalComplexLocalReadout_halfScale_mass
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) (s : ℝ) (w : Fin 2) :
    (U.localReadout (s / 2)).nu w = 2 * (U.localReadout s).nu w := by
  change U.symbol 1 (jetQuadraticLabels w) 0 / (((s / 2 : ℝ)) : ℂ) =
    2 * (U.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ))
  push_cast
  ring

/-- The nonreference forcing on the complex domain (§5.4.2 [`sec:critical-flow`]).

For the adapted chart `D`, initial kernel `V₀`,
complex history `H` and step `j`, normalize the full output `U` and
pure-reference output `R` by the common causal ratio `ζ = 1 + z (j + 1)`.
The mass of `U` is read at the outgoing half-chart scale `s / 2`,
where `s` is the outgoing outer scale. Subtract `2 * (H.q j).1 w`,
the lone-endpoint engineering term (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]).
The slope subtracts the propagated slope and the absorbed kinetic jet
in outgoing field units. The quartic subtracts the pure-reference
output in those fields. The complex enlargement in §5.4.2 [`sec:critical-flow`]
restricts the estimates for this vector. -/
@[expose] noncomputable def sourceCriticalComplexNonreferenceBeta
    (D : AdaptedInfraredCutoffData) (V₀ : JetKernel D.shell.p)
    (H : SourceCriticalComplexHistory) (j : ℕ) : JetFlowLocalVector :=
  let z := criticalComplexScalarHistory D H.lambda
  let ζ := 1 + z (j + 1)
  let s := infraredScale D.shell (j + 1)
  let U := (criticalComplexCanonicalUnrescaled D H V₀ z false j).normalize ζ
  let R := (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory H.lambda)
    (JetKernel.zero D.shell.p) z true j).normalize ζ
  (fun w => (U.localReadout (s / 2)).nu w - 2 * (H.q j).1 w,
    fun w a => (U.localReadout s).slope w a - (H.q j).2 w a -
      z (j + 1) * linearDispersion D.shell w (jetMomentumBasis a) / ζ,
    (U.localReadout s).quartic - (R.localReadout s).quartic)

end TiltedIsing.Impl.RG
