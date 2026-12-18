-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceBoundary
public import TiltedIsing.Impl.RG.CriticalFlowReferenceRestart
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import Mathlib.Tactic

/-! # Causal readout of the half-cutoff restart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- The real or complex first-shell zero quartic gives zero outgoing ratio.
The remaining causal ratios restart at the half cutoff with exactly the
same shifted quartic schedule. -/
theorem physicalPacketFour_referenceRatios_restart
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℂ) (hl : l 0 = 0) (j : ℕ) :
    criticalComplexScalarHistory D l (j + 1) =
      criticalComplexScalarHistory (criticalHalfCutoff D) (fun k => l (k + 1)) j := by
  let Dh := criticalHalfCutoff D
  let l' (k : ℕ) := l (k + 1)
  let z := criticalComplexScalarHistory D l
  let z' := criticalComplexScalarHistory Dh l'
  change z (j + 1) = z' j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      have h := criticalComplexScalarHistory_step D l 0
      dsimp only at h
      rw [physicalPacketFour_referenceUnrescaled_zero D l _ hl] at h
      change z (0 + 1) = _
      rw [show z' 0 = 0 by simp only [z', criticalComplexScalarHistory]]
      simpa [JetKernel.localReadout, JetKernel.symbol, JetKernel.zero] using h
    | succ n =>
      have hOut := physicalPacketFour_referenceUnrescaled_restart D l z hl n
      have hPrefix := criticalComplexCanonicalUnrescaled_congr_prefix Dh
        (criticalComplexPureHistory l') (JetKernel.zero Dh.shell.p)
        (z := fun k => z (k + 1)) (z' := z') true n
        (fun k hk => ih k (Nat.lt_succ_of_le hk))
      have hs := criticalComplexScalarHistory_step D l (n + 1)
      have hs' := criticalComplexScalarHistory_step Dh l' n
      dsimp only at hs hs'
      change z (n + 1 + 1) =
        ((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
          (JetKernel.zero D.shell.p) z true (n + 1)).localReadout
            (infraredScale D.shell (n + 1 + 1))).slope 0 0 /
          linearDispersion D.shell 0 (jetMomentumBasis 0) at hs
      change z' (n + 1) = _ at hs'
      rw [hs, hs', hOut, hPrefix, criticalHalfCutoff_scale]
      rfl

/-- The reference beta of a prefix with a zero first quartic reads the
same normalized quartic on the shifted half-cutoff prefix. This equality
includes the recomputed outgoing scalar and the propagated quartic. -/
theorem physicalPacketFour_referencePrefixBeta_restart
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : Fin (j + 1 + 1) → ℂ) (hq : q 0 = 0) :
    coefficientRgComplexReferencePrefixBeta D (j + 1) q =
      coefficientRgComplexReferencePrefixBeta (criticalHalfCutoff D) j (fun k => q k.succ) := by
  let Dh := criticalHalfCutoff D
  let l := criticalExtendComplexPrefix q
  let l' (k : ℕ) := l (k + 1)
  let z := criticalComplexScalarHistory D l
  let z' := criticalComplexScalarHistory Dh l'
  have hl : l 0 = 0 := by
    have hpos : 0 < j + 1 + 1 := by omega
    have hzero : (⟨0, hpos⟩ : Fin (j + 1 + 1)) = 0 := Fin.ext rfl
    simpa only [l, criticalExtendComplexPrefix, dite_eq_left hpos, hzero] using hq
  have hL : criticalExtendComplexPrefix (fun k : Fin (j + 1) => q k.succ) = l' := by
    funext k
    by_cases hk : k < j + 1
    · simp only [criticalExtendComplexPrefix, dite_eq_left hk, l', l,
        dite_eq_left (Nat.succ_lt_succ hk)]
      rfl
    · simp only [l', l, criticalExtendComplexPrefix, dite_eq_right hk,
        dite_eq_right (show ¬ k + 1 < j + 1 + 1 by omega)]
  have hOut := physicalPacketFour_referenceUnrescaled_restart D l z hl j
  have hPrefix := criticalComplexCanonicalUnrescaled_congr_prefix Dh (criticalComplexPureHistory l')
    (JetKernel.zero Dh.shell.p) (z := fun k => z (k + 1)) (z' := z') true j
    (fun k _ => physicalPacketFour_referenceRatios_restart D l hl k)
  unfold coefficientRgComplexReferencePrefixBeta
  simp only [hL]
  change criticalComplexPrescribedReferenceBeta D l z (j + 1) =
    criticalComplexPrescribedReferenceBeta Dh l' z' j
  unfold criticalComplexPrescribedReferenceBeta
  have hRatio := physicalPacketFour_referenceRatios_restart D l hl (j + 1)
  rw [← criticalComplexScalarHistory_eq_prescribedScalar D l (j + 1),
    ← criticalComplexScalarHistory_eq_prescribedScalar Dh l' j, hRatio]
  change (((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true (j + 1)).localReadout
        (infraredScale D.shell (j + 1 + 1))).quartic / (1 + z' (j + 1)) ^ 2 - l (j + 1)) =
    (((criticalComplexCanonicalUnrescaled Dh (criticalComplexPureHistory l')
      (JetKernel.zero Dh.shell.p) z' true j).localReadout
        (infraredScale Dh.shell (j + 1))).quartic / (1 + z' (j + 1)) ^ 2 - l' j)
  rw [hOut, hPrefix, criticalHalfCutoff_scale]
  rfl

/-- The quantitative upper-shell comparison for the normalized beta
is on the actual sampled recursions at the two start cutoffs. Its
constant and activity ceiling precede the member and depth. -/
theorem physicalPacketFour_referenceBeta_halfCutoffError_on_member
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (t : ℂ), ‖t‖ ≤ e₀ → ∀ j : ℕ,
            ‖coefficientRgComplexReferencePrefixBeta D (j + 1) (fun _ => t) -
              coefficientRgComplexReferencePrefixBeta (criticalHalfCutoff D) j (fun _ => t)‖ ≤
              C * ‖t‖ ^ 2 * memory (3 / 4) (j + 1) 0 := by
  obtain ⟨S,e₀,C,hS,he₀,hC,hBound⟩ :=
    physicalPacketFour_referenceBoundary_on_member support hsupport
  refine ⟨S,e₀,C,hS,he₀,hC,?_⟩
  intro W s b P hs i y D t ht j
  let q := Function.update (fun _ : Fin (j + 1 + 1) => t) 0 0
  have h := (hBound W s b P hs i y t ht (j + 1)).2
  change ‖coefficientRgComplexReferencePrefixBeta D (j + 1) (fun _ => t) -
    coefficientRgComplexReferencePrefixBeta D (j + 1) q‖ ≤ _ at h
  rw [physicalPacketFour_referencePrefixBeta_restart D j q (Function.update_self ..)] at h
  have hq : (fun k : Fin (j + 1) => q k.succ) = fun _ => t := by
    funext k
    simp only [q, Function.update_of_ne (Fin.succ_ne_zero k)]
  simpa only [hq] using h

end TiltedIsing.Impl.RG.Packet3
