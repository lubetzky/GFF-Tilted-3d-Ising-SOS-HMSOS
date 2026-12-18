-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedPhysicalHistory
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
import Mathlib.Tactic

/-! # The physical kinetic counterterm of the sampled member -/

public section

namespace TiltedIsing.Impl.RG

open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false in
/-- Every untrimmed sampled output of the same real compensated input is real.
The intermediate representatives use trimming and the real outgoing ratios
(§5.4.2 [`sec:critical-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.sampledIntegratedKernel_physicalReal_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal)
    (hV : O.initialInteraction.PhysicalReal) (j : ℕ) :
    (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction j).PhysicalReal := by
  obtain ⟨t, x, hH, -, -, -, -, -, hg, hA, -⟩ := hO
  let H := sourceCriticalHistoryOfCoordinates t x
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let P := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
  change O.normalizedShells = g at hg
  change O.prescribedHistory = criticalOuterHistory P at hA
  rw [hg, hA]
  exact coefficientRgSampledIntegratedKernel_physicalReal_of_realHistory D O.initialInteraction H hV hH j

/-- The finite restart adds only the negative reference kinetic jet
in outgoing field units. Its coefficient uses the adjacent normalizations
of the very same sampled member. The forward mass and quartic coincide with
their sampled readouts (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection_succ_eq_of_causal_and_real
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal)
    (hV : O.initialInteraction.PhysicalReal) (j : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    let s := infraredScale D.shell (j + 1)
    O.gridCorrection (j + 1) = JetKernel.localize D.shell.p s
      ⟨fun _ => 0, fun w i => -(R.z (j + 1) : ℂ) *
        linearDispersion D.shell w (jetMomentumBasis i) / O.prescribedHistory.normalization j, 0⟩ := by
  intro R s
  have hreal := O.sampledIntegratedKernel_physicalReal_of_causal hO hV (j + 1)
  obtain ⟨t, x, -, hstep, -, hH, -, -, hg, hA, -⟩ := hO
  let H := sourceCriticalHistoryOfCoordinates t x
  let R' := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
    R'.z R'.Z false
  let P := sourceCriticalPrescribedHistory H (fun k => 1 + (R'.z (k + 1) : ℂ))
  let sh := infraredScale Dh.shell (j + 1)
  let U := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P)
    O.initialInteraction (j + 1)
  let L := U.localReadout sh
  change O.flow.history = H at hH
  change O.normalizedShells = g at hg
  change O.prescribedHistory = criticalOuterHistory P at hA
  have hK : U.PhysicalReal := by simpa only [U, hg, hA] using hreal
  have hquarticReal := (hK.localReadout sh).2.2
  obtain ⟨hm, hv, hq⟩ := hstep j
  have hm' (w : Fin 2) : (P.localCoefficients (j + 1)).nu w = L.nu w := by
    have he := congrFun hm w
    change (P.localCoefficients (j + 1)).nu w = (2 : ℝ) • (P.localCoefficients j).nu w +
      (L.nu w - 2 * (P.localCoefficients j).nu w) at he
    simpa only [Complex.real_smul, Complex.ofReal_ofNat, add_sub_cancel] using he
  have hv' (w i : Fin 2) : (P.localCoefficients (j + 1)).slope w i - L.slope w i =
      -(R'.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis i) /
        (P.normalization j) := by
    have he := congrFun hv (w, i)
    change (P.localCoefficients (j + 1)).slope w i = (P.localCoefficients j).slope w i +
      (L.slope w i - (P.localCoefficients j).slope w i -
      (R'.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis i) /
        P.normalization j) at he
    linear_combination he
  have hq' : (P.localCoefficients (j + 1)).quartic = L.quartic := by
    change H.lambda (j + 1) - H.lambda j = (L.quartic - (H.lambda j : ℂ)).re at hq
    rw [Complex.sub_re, Complex.ofReal_re, sub_left_inj] at hq
    change (H.lambda (j + 1) : ℂ) = L.quartic
    rw [hq]
    exact Complex.conj_eq_iff_re.mp hquarticReal
  have hloc : JetKernel.localize D.shell.p s (U.localReadout s) =
      JetKernel.localize D.shell.p sh L := by
    unfold L JetKernel.localize JetKernel.localReadout
    have hcancel (u : ℝ) (b : ℂ) (hu : 0 < u) : (u : ℂ) * (b / (u : ℂ)) = b := by
      field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hsh : 0 < sh := div_pos Dh.shell.dStar.property (by positivity)
    simp only [hcancel _ _ hs, hcancel _ _ hsh]
  unfold CoefficientRgSampledMatchedBulkFlowOutput.gridCorrection
  dsimp only [R]
  rw [hH, hg, hA]
  change ((JetKernel.localize D.shell.p s ((criticalOuterHistory P).localCoefficients (j + 1))).add
    ((JetKernel.localize D.shell.p s (U.localReadout s)).smul (-1))) = _
  rw [criticalOuterHistory_localize, hloc]
  change (JetKernel.localize D.shell.p sh (P.localCoefficients (j + 1))).add
    ((JetKernel.localize D.shell.p sh L).smul (-1)) =
    JetKernel.localize D.shell.p s
      ⟨fun _ => 0, fun w i => -(R'.z (j + 1) : ℂ) *
        linearDispersion D.shell w (jetMomentumBasis i) / P.normalization j, 0⟩
  apply JetKernel.ext_value
  funext n a u
  simp only [JetKernel.localize, JetKernel.add, JetKernel.smul, JetKernel.finSum, hm', hq',
    mul_zero, neg_one_mul, ← sub_eq_add_neg, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  rw [show (∑ w : Fin 2, (jetLocalQuadratic D.shell.p w JetMultiIndex.zero 0).value n a u) = 0 by
    simp [jetLocalQuadratic, JetKernel.onsite]]
  rw [zero_add, show (jetLocalQuartic D.shell.p 0).value n a u = 0 by
    simp [jetLocalQuartic, JetKernel.onsite], add_zero]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := hv' i.1 i.2
  simp only [jetLocalQuadratic, JetKernel.onsite]
  split_ifs <;> try simp only [sub_self]
  rw [← he]
  ring

end TiltedIsing.Impl.RG
