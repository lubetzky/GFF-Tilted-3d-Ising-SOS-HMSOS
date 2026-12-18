-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalBeta
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalKernelReality
import Mathlib.Tactic

/-! # Reality of the all-scale critical beta (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]) -/

public section
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Reality is preserved by exact Taylor subtraction. -/
theorem sourceRGRemainder_physicalReal
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) {K : JetKernel p} (hK : K.PhysicalReal) :
    (sourceRGRemainder s K).PhysicalReal := by
  intro n a x
  have hL := JetKernel.localize_physicalReal p s (K.localReadout s) (hK.localReadout s)
  simp only [sourceRGRemainder, JetKernel.add, JetKernel.smul, hK n a x, hL n a x,
    map_add, map_mul, map_neg, map_one]

/-- All physical absorbed shells have reflection-conjugation if the
initial matching shell has that symmetry. -/
theorem criticalCausalShells_reflect
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (hi : ∀ w q, initial (criticalFermiExchange w) (-q) = conj (initial w q))
    (z Z : ℕ → ℝ) (reference : Bool) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalCausalShells D initial z Z reference j (criticalFermiExchange w) (-q) =
      conj (criticalCausalShells D initial z Z reference j w q) := by
  cases j with
  | zero => exact hi w q
  | succ k =>
    simpa only [criticalCausalShells, criticalAbsorbedShell, Complex.ofReal_add, Complex.ofReal_one]
      using criticalRunningMultiplier_reflect D k w (Z k) (1 + z (k + 1)) (z (k + 1)) reference q

/-- The full recursion preserves position-space reality at every scale. -/
theorem sourceRGIntegratedKernel_physicalReal
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (hV₀ : V₀.PhysicalReal) (hloc : ∀ j, CriticalLocalCoefficientsReal (H.localCoefficients j))
    (hζ : ∀ j, ∃ r : ℝ, H.normalization j = (r : ℂ))
    (hg : ∀ j w q, shells j (criticalFermiExchange w) (-q) = conj (shells j w q))
    (j : ℕ) : (sourceRGIntegratedKernel D shells H V₀ j).PhysicalReal := by
  induction j with
  | zero => exact hV₀
  | succ j ih =>
    let s := infraredScale D.shell j
    let T := JetKernel.localize D.shell.p s (H.localCoefficients j)
    let U := sourceRGRemainder s (sourceRGIntegratedKernel D shells H V₀ j)
    have hT := JetKernel.localize_physicalReal D.shell.p s (H.localCoefficients j) (hloc j)
    have hU := sourceRGRemainder_physicalReal s ih
    have hV : (T.add U).PhysicalReal := by
      intro n a x
      change T.value n (criticalJetLegExchange ∘ a) x +
        U.value n (criticalJetLegExchange ∘ a) x = conj (T.value n a x + U.value n a x)
      rw [hT n a x, hU n a x, map_add]
    obtain ⟨r, hr⟩ := hζ j
    have hstep := sourceRGGaussianStep_physicalReal_of_reflect D j shells (hg j) _ hV
    simpa only [sourceRGIntegratedKernel, hr] using hstep.normalize r

/-- The full causal beta, including the absorbed slope correction,
satisfies all three physical reality identities on real input histories. -/
theorem sourceCausalCriticalBeta_real
    (D : AdaptedInfraredCutoffData) (initialFull initialReference : Fin 2 → (ℝ × ℝ) → ℂ)
    (hi : ∀ w q, initialFull (criticalFermiExchange w) (-q) = conj (initialFull w q))
    (V₀ : JetKernel D.shell.p) (hV₀ : V₀.PhysicalReal) (H : SourceCriticalHistory)
    (hν : ∀ j w, (H.q j).1 (criticalFermiExchange w) = conj ((H.q j).1 w))
    (hv : ∀ j w a, (H.q j).2 (criticalFermiExchange w, a) = -conj ((H.q j).2 (w, a)))
    (j : ℕ) :
    CriticalLocalCoefficientsReal (sourceCausalCriticalBeta D initialFull initialReference V₀ H j) := by
  let R := sourceCriticalNormalization D initialReference H.lambda
  let ζ := fun k => 1 + (R.z (k + 1) : ℂ)
  let g := criticalCausalShells D initialFull R.z R.Z false
  let P := sourceCriticalPrescribedHistory H ζ
  have hloc (k : ℕ) : CriticalLocalCoefficientsReal (P.localCoefficients k) :=
    ⟨hν k, hv k, Complex.conj_ofReal _⟩
  have hζ (k : ℕ) : ∃ r : ℝ, P.normalization k = (r : ℂ) :=
    ⟨1 + R.z (k + 1), by change ζ k = _; simp [ζ]⟩
  have hG := sourceRGIntegratedKernel_physicalReal D g P V₀ hV₀ hloc hζ
    (criticalCausalShells_reflect D initialFull hi R.z R.Z false) (j + 1)
  have hB : CriticalLocalCoefficientsReal (sourceRGCriticalBeta D g P V₀ j) := by
    apply sourceRGAction_betaIncrement_real_of_localParts
    · exact hG.localReadout _
    · exact ⟨fun w => by
        change 2 * (P.localCoefficients j).nu (criticalFermiExchange w) =
          conj (2 * (P.localCoefficients j).nu w)
        rw [map_mul, (hloc j).1 w, map_ofNat], hv j, Complex.conj_ofReal _⟩
  refine ⟨hB.1, ?_, hB.2.2⟩
  intro w a
  change (sourceRGCriticalBeta D g P V₀ j).slope (criticalFermiExchange w) a - _ =
    -conj ((sourceRGCriticalBeta D g P V₀ j).slope w a - _)
  have hL : linearDispersion D.shell (criticalFermiExchange w) (jetMomentumBasis a) =
      -conj (linearDispersion D.shell w (jetMomentumBasis a)) := by
    have he := criticalLinearDispersion_reflect D w (jetMomentumBasis a)
    rw [show linearDispersion D.shell (criticalFermiExchange w) (-jetMomentumBasis a) =
      -linearDispersion D.shell (criticalFermiExchange w) (jetMomentumBasis a) from
        (D.shell.differential _).map_neg _] at he
    exact neg_eq_iff_eq_neg.mp he
  rw [hB.2.1, hL]
  simp only [map_sub, map_add, map_div₀, map_mul, Complex.conj_ofReal, map_one]
  ring

end TiltedIsing.Impl.RG
