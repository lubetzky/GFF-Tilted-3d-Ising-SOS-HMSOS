-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceReadout
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrefixRestriction
import TiltedIsing.Impl.RG.CoefficientRgCausalTwoHistoryReadout
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # Common slope on real and complex reference prefixes -/

public section

namespace TiltedIsing.Impl.RG

/-- The unrescaled reference mass vanishes even if the next formal
field ratio is zero. The unrescaled output is independent of that
ratio, so inversion may be applied with unit outgoing normalization
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferenceUnrescaled_mass_eq_zero
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (s : ℝ) (w : Fin 2) :
    ((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j).localReadout s).nu w = 0 := by
  let u k := if k ≤ j then z k else 0
  have hu : u (j + 1) = 0 := ite_eq_right (Nat.not_succ_le_self _)
  have hU := criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory l)
    (JetKernel.zero D.shell.p) (z := u) (z' := z) true j (fun _ hk => ite_eq_left hk)
  have h := congrFun (criticalComplexReferenceOutputReadout_mass_eq_zero D l u j) w
  unfold criticalComplexOutputReadout at h
  rw [hU, hu, add_zero, JetKernel.localReadout_normalize] at h
  let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
    (JetKernel.zero D.shell.p) z true j
  have hmass : (U.localReadout (infraredScale D.shell (j + 1))).nu w = 0 := by
    change (1 : ℂ)⁻¹ * (U.localReadout (infraredScale D.shell (j + 1))).nu w = 0 at h
    simpa only [inv_one, one_mul] using h
  have hs : (infraredScale D.shell (j + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos D.shell.dStar.property (by positivity)).ne'
  have hsymbol : U.symbol 1 (jetQuadraticLabels w) 0 = 0 := by
    change U.symbol 1 (jetQuadraticLabels w) 0 /
      (infraredScale D.shell (j + 1) : ℂ) = 0 at hmass
    exact (div_eq_zero_iff.mp hmass).resolve_right hs
  change U.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ) = 0
  rw [hsymbol, zero_div]

/-- The normalized slope identity determines the unrescaled
kinetic jet whenever the outgoing field ratio is nonzero. The
coefficient is the same causal scalar used in the shell recursion. -/
theorem coefficientRgComplexReferenceUnrescaled_slope_eq_of_referenceSlope
    {D : AdaptedInfraredCutoffData} {H : SourceCriticalComplexHistory}
    (hslope : CoefficientRgComplexReferenceSlopeAt D H) (j : ℕ)
    (hζ : 1 + criticalComplexScalarHistory D H.lambda (j + 1) ≠ 0)
    (w i : Fin 2) :
    let z := criticalComplexScalarHistory D H.lambda
    let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory H.lambda)
      (JetKernel.zero D.shell.p) z true j
    (U.localReadout (infraredScale D.shell (j + 1))).slope w i =
      z (j + 1) * linearDispersion D.shell w (jetMomentumBasis i) := by
  intro z U
  let s := infraredScale D.shell (j + 1)
  let ζ := 1 + z (j + 1)
  have h := hslope j w i
  change (jetFlowLocalEncode ((U.normalize ζ).localReadout s)).2.1 w i =
    z (j + 1) * linearDispersion D.shell w (jetMomentumBasis i) / ζ at h
  rw [JetKernel.localReadout_normalize] at h
  change ζ⁻¹ * (U.localReadout s).slope w i = _ at h
  rw [mul_comm, ← div_eq_mul_inv] at h
  exact (div_left_inj' hζ).mp h

/-- One complex common slope suffices for both the forcing and
the real restriction of the causal beta. On real quartics, signed
agreement of the two reference integrations and the complex slope
identity identify the real causal ratios, with the whole kinetic jet
on the same history (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgCausalReferenceCommonSlope_of_complexSlope_and_symbols
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) :
    let Dh := criticalHalfCutoff D
    let ref := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true
    let R := sourceCriticalNormalization Dh ref l
    let H := criticalComplexPureHistory (fun k => (l k : ℂ))
    let z := criticalComplexScalarHistory D H.lambda
    CoefficientRgComplexReferenceSlopeAt D H →
    (∀ j, 1 + z (j + 1) ≠ 0) →
    (∀ j, ∃ a : ℝ, 0 < a ∧
      (criticalReferenceUnrescaled Dh ref l R.z j).SymbolEquivalent a
        (criticalCanonicalReferenceUnrescaled D l R.z j)) →
    (∀ k, z k = (R.z k : ℂ)) ∧
    ∀ j w i, ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
      (infraredScale D.shell (j + 1))).slope w i =
        (R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis i) := by
  intro Dh ref R H z hslope hζ hsymbols
  have hU (j : ℕ) (hz : ∀ k ≤ j, z k = (R.z k : ℂ)) :
      criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory H.lambda)
        (JetKernel.zero D.shell.p) z true j = criticalCanonicalReferenceUnrescaled D l R.z j :=
    (criticalComplexCanonicalUnrescaled_congr_prefix D _ _ true j hz).trans
      (coefficientRgComplexReferenceUnrescaled_ofReal D l R.z R.z_zero j)
  have hread (j : ℕ) (hz : ∀ k ≤ j, z k = (R.z k : ℂ)) (w i : Fin 2) :
      ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout
        (infraredScale D.shell (j + 1))).slope w i =
          z (j + 1) * linearDispersion D.shell w (jetMomentumBasis i) := by
    have h := coefficientRgComplexReferenceUnrescaled_slope_eq_of_referenceSlope hslope j (hζ j) w i
    dsimp only at h
    rw [hU j hz] at h
    exact h
  have hz (k : ℕ) : z k = (R.z k : ℂ) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        change criticalComplexScalarHistory D H.lambda 0 = _
        rw [criticalComplexScalarHistory, R.z_zero, Complex.ofReal_zero]
      | succ j =>
        have hpre (k : ℕ) (hk : k ≤ j) := ih k (Nat.lt_succ_of_le hk)
        let U := criticalCanonicalReferenceUnrescaled D l R.z j
        let s := infraredScale D.shell (j + 1)
        let L w := linearDispersion D.shell w (jetMomentumBasis 0)
        obtain ⟨a, ha, hcomp⟩ := hsymbols j
        have hq := coefficientRgReferenceScalar_im_eq_zero_of_commonSlope D l R.z j
          ⟨z (j + 1), fun w => hread j hpre w 0⟩
        change ((U.localReadout s).slope 0 0 / L 0).im = 0 at hq
        have hprefix (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
            criticalExtendPrefix (fun i : Fin (j + 1) => f i.val) k = f k :=
          dite_eq_left (Nat.lt_succ_of_le hk)
        have hR : R.z (j + 1) = ((U.localReadout s).slope 0 0 / L 0).re := by
          rw [(R.step j).1]
          change criticalReferenceScalarReadout Dh j
            (criticalReferenceUnrescaled Dh ref (criticalExtendPrefix (fun i : Fin (j + 1) => l i.val))
              (criticalExtendPrefix (fun i : Fin (j + 1) => R.z i.val)) j) = _
          rw [criticalReferenceUnrescaled_congr_prefix Dh ref j (hprefix l) (hprefix R.z),
            criticalReferenceScalarReadout,
            hcomp.localReadout_eq ha (infraredScale Dh.shell (j + 1))]
          rfl
        have hstep := criticalComplexScalarHistory_step D H.lambda j
        change z (j + 1) =
          ((criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory H.lambda)
            (JetKernel.zero D.shell.p) z true j).localReadout s).slope 0 0 / L 0 at hstep
        rw [hU j hpre] at hstep
        rw [hstep, hR]
        exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hq)
  refine ⟨hz, fun j w i => ?_⟩
  rw [← hz]
  exact hread j (fun k _ => hz k) w i

end TiltedIsing.Impl.RG
