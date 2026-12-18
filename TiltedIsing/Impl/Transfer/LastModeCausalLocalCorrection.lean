-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeCausalNormalization
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-! # Local jets of the causal chart correction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

/-- In the forward equation the prescribed slope minus the sampled
output slope is the negative scalar term in the causal beta, in the
normalized output fields. The constant jet and real quartic already
agree (§5.4.2 [`sec:critical-flow`]; Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem LastModeMatchedDispersion.localCorrection_readout_of_causalStep
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    let D := criticalHalfCutoff M.infrared
    let H := M.bulk.flow.history
    let full := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) false
    let reference := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) true
    let V := M.bulk.initialInteraction
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.infrared H.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let g := criticalCausalShells D full R.z R.Z false
    let prescribed := sourceCriticalPrescribedHistory H ζ
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta M.infrared V) H →
    ∀ j, let output := (coefficientRgSampledIntegratedKernel M.infrared g (criticalOuterHistory prescribed) V (j + 1)).localReadout
              (infraredScale D.shell (j + 1))
      let coeff := prescribed.localCoefficients (j + 1)
      (∀ w, coeff.nu w = output.nu w) ∧
      (∀ w a, coeff.slope w a - output.slope w a =
        -(R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) / ζ j) ∧
      coeff.quartic = output.quartic.re := by
  intro D H full reference V R ζ g prescribed h j output loc
  obtain ⟨hn, hv, hlam⟩ := h j
  have hν (w : Fin 2) : (loc.nu w : ℂ) =
      2 * (H.q j).1 w + (output.nu w - 2 * (H.q j).1 w) := by
    have he := congrFun hn w
    change (loc.nu w : ℂ) = _ at he
    simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_ofNat,
      sourceSampledCausalCriticalBeta, sourceCriticalPrescribedHistory,
      D, H, full, reference, V, R, ζ, g, prescribed, output, loc] using he
  have hs (w a : Fin 2) : loc.slope w a =
      (H.q j).2 (w, a) + (output.slope w a - (H.q j).2 (w, a) -
        (R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) / ζ j) := by
    have he := congrFun hv (w, a)
    exact he
  have hq : H.lambda (j + 1) - H.lambda j =
      (output.quartic - (H.lambda j : ℂ)).re := hlam
  refine ⟨fun w => by linear_combination hν w, fun w a => by linear_combination hs w a, ?_⟩
  change (H.lambda (j + 1) : ℂ) = (output.quartic.re : ℂ)
  apply Complex.ofReal_injective.eq_iff.mpr
  rw [Complex.sub_re, Complex.ofReal_re] at hq
  linarith

/-- The quadratic symbol of the canonical prescribed-minus-output
correction is the negative scalar kinetic term. This computes the
symbol of the actual localized jet kernel, including its constant
term and its ordered same-flavor labels. -/
theorem LastModeMatchedDispersion.localCorrection_symbol_of_causalStep
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    let D := criticalHalfCutoff M.infrared
    let H := M.bulk.flow.history
    let full := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) false
    let reference := criticalMatchingShell D (adaptedInfraredCutoff M.infrared 0) true
    let V := M.bulk.initialInteraction
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.infrared H.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let g := criticalCausalShells D full R.z R.Z false
    let prescribed := sourceCriticalPrescribedHistory H ζ
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta M.infrared V) H →
    ∀ j ω q, let s := infraredScale D.shell (j + 1)
      let output := (coefficientRgSampledIntegratedKernel M.infrared g (criticalOuterHistory prescribed) V (j + 1)).localReadout s
      let coeff := prescribed.localCoefficients (j + 1)
      let A := (JetKernel.localize D.shell.p s coeff).add
        ((JetKernel.localize D.shell.p s output).smul (-1))
      A.symbol 1 (jetQuadraticLabels ω) (fun _ => q) =
        -(R.z (j + 1) : ℂ) * linearDispersion D.shell ω q / ζ j := by
  intro D H full reference V R ζ g prescribed h j ω q s output coeff A
  obtain ⟨hn, hv, _⟩ := M.localCorrection_readout_of_causalStep h j
  let K := JetKernel.localize D.shell.p s coeff
  let J := JetKernel.localize D.shell.p s output
  let L := J.smul (-1)
  let α := jetQuadraticLabels ω
  let x : Fin 2 → ℝ × ℝ := fun _ => q
  have hK : K.IsOnsite := JetKernel.localize_isOnsite _ _ _
  have hJ : J.IsOnsite := JetKernel.localize_isOnsite _ _ _
  have hL : L.IsOnsite := by
    intro n a x hx
    change (-1 : ℂ) * J.value n a x = 0
    rw [hJ n a x hx, mul_zero]
  have hneg : L.symbol 1 α x = -J.symbol 1 α x := by
    rw [hL.symbol_eq, hJ.symbol_eq, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    change (-1 : ℂ) * J.value 2 _ _ * _ = _
    ring
  change (K.add L).symbol 1 α x = _
  rw [hK.symbol_add hL, hneg]
  dsimp only [K, J, α, x]
  have hmass : coeff.nu ω = output.nu ω := hn ω
  rw [JetKernel.localize_quadratic_symbol, JetKernel.localize_quadratic_symbol, hmass]
  have hv' (a : Fin 2) : coeff.slope ω a =
      output.slope ω a + -(R.z (j + 1) : ℂ) * linearDispersion D.shell ω (jetMomentumBasis a) / ζ j :=
    (sub_eq_iff_eq_add'.mp (hv ω a))
  have hq : q = q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1 := by
    apply Prod.ext <;> simp [jetMomentumBasis]
  have hlin : linearDispersion D.shell ω q =
      (q.1 : ℂ) * linearDispersion D.shell ω (jetMomentumBasis 0) +
        (q.2 : ℂ) * linearDispersion D.shell ω (jetMomentumBasis 1) := by
    conv_lhs => rw [hq]
    simp only [linearDispersion, map_add, map_smul, Complex.real_smul]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hv' 0, hv' 1, hlin]
  simp only [jetMomentumCoordinate, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  ring

end TiltedIsing.Impl.Transfer
