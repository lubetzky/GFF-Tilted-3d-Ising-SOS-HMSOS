-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import Mathlib.Tactic

/-! # Effective actions on the physical momentum carrier

An action is represented by its balanced, alternating ordered kernel,
with the signed Fermi momenta included. The class discards all differences
outside the physical carrier of the remaining modes. Zero-momentum
localization is the quadratic value and first derivatives and the
ordered quartic value, §5.4.1 [`sec:infrared-scales`].
-/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- All slow legs lie in the adapted region; the sum of their signed
physical momenta is reciprocal. -/
@[expose] def SourceRGPhysicalMomenta (D : AdaptedInfraredCutoffData) (j : ℕ)
    {n : ℕ} (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) : Prop :=
  (∀ i, momentumNorm (D.A (q i)) ≤ 2 * infraredScale D.shell j) ∧
    InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p α q i)

/-- Two representatives give the same action when their ordered
amplitudes agree at every allowed array of momenta. -/
@[expose] def sourceRGActionSetoid (D : AdaptedInfraredCutoffData) (j : ℕ) :
    Setoid (JetKernel D.shell.p) where
  r K L := ∀ n α q, SourceRGPhysicalMomenta D j α q →
    K.symbol n α q = L.symbol n α q
  iseqv := ⟨fun _ _ _ _ _ => rfl, fun h n α q hq => (h n α q hq).symm,
    fun h₁ h₂ n α q hq => (h₁ n α q hq).trans (h₂ n α q hq)⟩

/-- The source's effective interaction restricted to the remaining
slow fields. The field-independent constant is suppressed. -/
abbrev SourceRGAction (D : AdaptedInfraredCutoffData) (j : ℕ) :=
  Quotient (sourceRGActionSetoid D j)

/-- Equal physical symbols have equal Taylor jets at zero. -/
theorem sourceRGAction_localReadout_congr
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (h : (sourceRGActionSetoid D j).r K L) (s : ℝ) :
    K.localReadout s = L.localReadout s := by
  have hs : 0 < 2 * infraredScale D.shell j :=
    mul_pos (by norm_num) (div_pos D.shell.dStar.property (by positivity))
  have h0 (w : Fin 2) :
      K.symbol 1 (jetQuadraticLabels w) 0 = L.symbol 1 (jetQuadraticLabels w) 0 := by
    apply h
    refine ⟨fun _ => ?_, (jetPhysicalCarrier_quadratic w 0
      (show momentumNorm (0 : ℝ × ℝ) ≤ 0 by simp [momentumNorm])).2⟩
    simpa [momentumNorm] using hs.le
  have h1 (w a : Fin 2) :
      (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a))
        =ᶠ[𝓝 0]
      (fun t : ℝ => L.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) := by
    have hc : Continuous (fun t : ℝ => momentumNorm (D.A (t • jetMomentumBasis a))) :=
      (by fun_prop [momentumNorm] : Continuous momentumNorm).comp
        (D.A.continuous.comp (by fun_prop))
    have ht : ∀ᶠ t : ℝ in 𝓝 0,
        momentumNorm (D.A (t • jetMomentumBasis a)) < 2 * infraredScale D.shell j :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa [momentumNorm] using hs)
    filter_upwards [ht] with t ht
    apply h
    exact ⟨fun _ => ht.le, (jetPhysicalCarrier_quadratic w _ le_rfl).2⟩
  have h4 : K.symbol 3 id 0 = L.symbol 3 id 0 := by
    apply h
    refine ⟨fun _ => ?_, (jetPhysicalCarrier_quartic_zero D.shell.p 0 le_rfl).2⟩
    simpa [momentumNorm] using hs.le
  unfold JetKernel.localReadout
  congr 1
  · funext w
    rw [h0]
  · funext w a
    exact (h1 w a).deriv_eq

/-- Localization at zero quasi-momentum, §5.4.1 [`sec:infrared-scales`].
The constant quadratic jet is divided by the scale of the action. -/
@[expose] noncomputable def SourceRGAction.localPart
    {D : AdaptedInfraredCutoffData} {j : ℕ} (V : SourceRGAction D j) :
    JetLocalCoefficients :=
  Quotient.liftOn V (fun K => K.localReadout (infraredScale D.shell j))
    (fun _ _ h => sourceRGAction_localReadout_congr D j h _)

/-- On a representative, the class-level local part is the actual
zero-momentum Taylor readout. -/
theorem sourceRGAction_localPart_mk
    (D : AdaptedInfraredCutoffData) (j : ℕ) (K : JetKernel D.shell.p) :
    SourceRGAction.localPart (D := D) (j := j) (Quotient.mk (sourceRGActionSetoid D j) K) =
      K.localReadout (infraredScale D.shell j) := rfl

/-- The beta increment is the change in the normalized local
coefficients, in output units. The input argument is the propagated
local coefficient in the same units, with field normalization included. -/
@[expose] noncomputable def SourceRGAction.betaIncrement
    {D : AdaptedInfraredCutoffData} {j : ℕ} (U : SourceRGAction D j)
    (propagated : JetLocalCoefficients) : JetLocalCoefficients :=
  ⟨fun w => U.localPart.nu w - propagated.nu w,
    fun w a => U.localPart.slope w a - propagated.slope w a,
    U.localPart.quartic - propagated.quartic⟩

/-- Equality on an enclosing circular physical carrier suffices for
equality of source action classes on the adapted region. -/
theorem sourceRGAction_eq_of_symbolEquivalent
    (D : AdaptedInfraredCutoffData) (j : ℕ) (R : ℝ)
    {K L : JetKernel D.shell.p}
    (h : K.SymbolEquivalent R L)
    (hR : ∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j →
      momentumNorm q ≤ R) :
    Quotient.mk (sourceRGActionSetoid D j) K =
      Quotient.mk (sourceRGActionSetoid D j) L :=
  Quotient.sound (fun n α q hq =>
    h n α q ⟨fun i => hR (q i) (hq.1 i), hq.2⟩)

end TiltedIsing.Impl.RG
