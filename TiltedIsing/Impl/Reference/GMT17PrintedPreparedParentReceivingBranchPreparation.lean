-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedQuadraticCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedPrepared
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedHigh
import Mathlib.Tactic

/-! # Signed preparation on an already matched contraction fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem normalize_lowForm_rescale (D : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) (z : ℝ) (d : ℕ)
    (φ : JetLowFamily (chartCellSamplingRadius D l) (2 * (d + 1))) :
    (K.normalize (1 + (z : ℂ))).lowForm (2 * d) φ =
      rescaleEven z d * K.lowForm (2 * d) φ := by
  rw [← JetKernel.lowForm_smul]
  have hv : (K.normalize (1 + (z : ℂ))).value (2 * d + 2) =
      (K.smul (rescaleEven z d)).value (2 * d + 2) := by
    funext α x
    have hn : (2 * d + 2) / 2 = d + 1 := by omega
    simp only [JetKernel.normalize, JetKernel.smul, rescaleEven, hn, inv_pow,
      Complex.ofReal_add, Complex.ofReal_one]
  simp only [JetKernel.lowForm, hv]

/-- A signed raw fibre identity on all common packets transports to the
prepared printed placement sum on the same addresses. The quadratic
and quartic readouts are taken after the outgoing field divisor. -/
theorem printedPreparedReceiving_hasSum_of_rawFibre {I : Type*} {j : ℕ}
    (D : InfraredShellData) (a z : ℝ) (s : ShellHistory (j + 1)) (τ : ShellTree (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (K : I → JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hpre : (∑' i, (wickJoinedReweight ((K i).normalize (1 + (z : ℂ))) κ
      (infraredScale D (j + 1))).pretrimNorm κ b (infraredScale D (j + 1))) < ⊤)
    (hK : (∑' i, ((K i).normalize (1 + (z : ℂ))).normAt κ b (infraredScale D (j + 2))) < ⊤)
    (hraw : ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
      HasSum (fun i => (K i).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) *
          preparedParentSampledForestFibre D a j s d q (.inr τ)))
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    HasSum (fun i => (printedPreparedReceivingRepresentative D (j + 2)
      ((K i).normalize (1 + (z : ℂ)))).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) d γ)) := by
  let N (i : I) := (K i).normalize (1 + (z : ℂ))
  have hnorm (d : ℕ) (Q : Probe (j + 2) (2 * (d + 1))) :
      HasSum (fun i => (N i).lowForm (2 * d) (preparedParentCellProbe D Q))
        (rescaleEven z d * (printedPreparedFibreFactor (2 * (d + 1)) *
          preparedParentSampledForestFibre D a j s d Q (.inr τ))) :=
    ((hraw d Q).mul_left _).congr_fun fun i =>
      normalize_lowForm_rescale D (j + 2) (K i) z d (preparedParentCellProbe D Q)
  rcases d with _ | _ | d
  · by_cases hq : InfraredBalancedLabels q.color
    · refine printedPreparedReceiving_quadratic_hasSum_of_raw D a z (j + 1) s τ hZ hD N
        hκ hb hpre hK (fun Q => ?_) q hq
      simpa only [printedPreparedTree_sampledQuadraticFibre_eq D a j s τ hZ hD hz Q] using hnorm 0 Q
    · have hzero := printedPreparedTree_preparedQuadratic_eq_zero_of_raw a z (j + 1) s τ hZ hD q
          (fun Q hQ => ?_)
      · simp only [hzero, mul_zero]
        exact hasSum_zero.congr_fun fun i => quadratic_lowForm_eq_zero_of_unbalanced D _ q hq
      · have h := (hraw 0 Q).tsum_eq
        rw [printedPreparedTree_sampledQuadraticFibre_eq D a j s τ hZ hD hz Q] at h
        have hQ' : ¬ InfraredBalancedLabels Q.color := hQ.symm ▸ hq
        simp only [quadratic_lowForm_eq_zero_of_unbalanced D _ Q hQ', tsum_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (by rw [printedPreparedFibreFactor_two]; norm_num)
  · refine printedPreparedReceiving_quartic_hasSum_of_raw D a z (j + 1) s τ hZ hD N
      hκ hb hK (fun Q => ?_) q
    simpa only [printedPreparedTree_sampledQuarticFibre_eq D a j s τ hZ hD hz Q] using hnorm 1 Q
  · have hp (p : τ.Positions (j + 1)) (γ : Fin (2 * (d + 2 + 1)) → Fin 4) :
        torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) (d + 2) γ) =
        rescaleEven z (d + 2) * torusPairing (preparedParentChargeProbe q γ)
          (τ.sampledForestSymbol D a j s p (d + 2) γ) := by
      have hrow : TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) (d + 2) γ =
          fun x => rescaleEven z (d + 2) * τ.sampledForestSymbol D a j s p (d + 2) γ x := by
        funext x
        rw [barePrepared_highSymbol z _ (by omega)]
        apply congrArg (rescaleEven z (d + 2) * ·)
        exact ((τ.sampledForestSymbol_eq D a j s hz p _ γ x).trans
          ((τ.signedForestSymbol_eq_folded a (j + 1) s hz p _ γ x).trans
            (τ.foldedParentSymbol_eq_words a (j + 1) s hz p _ γ x))).symm
      rw [hrow]
      exact torusPairing_const_mul (preparedParentChargeProbe q γ) _ _
    simp only [hp, tsum_mul_left, ← Finset.mul_sum]
    rw [mul_left_comm]
    exact ((hraw (d + 2) q).mul_left _).congr_fun fun i =>
      prepared_mixedHigh_lowForm D (j + 2) (K i) z (d + 2) (by omega) (preparedParentCellProbe D q)

end TiltedIsing.Impl.Reference.GMT17Printed
