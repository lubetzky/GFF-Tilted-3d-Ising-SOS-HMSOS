-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear
import Mathlib.Tactic

/-! # Signed history expansion on a retained jet fiber -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Summing the physical signed history differences at a fixed retained
word gives the original minus centered cumulant paired with the low test.
The two cumulants use the same endpoint multiplier. Absolute convergence
is required for the signed difference jointly over assignments and
histories (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredWickPairing_tsum_eq_of_summable
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ)
    (center : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) →
      (Fin (q + q + n) → JetLeg × (ℤ × ℤ)))
    (factor : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) → ℂ) :
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let jet (z : Z) (i : Fin n) := (z (sourceRetainedBlock q n i)).1
    let sites (z : Z) (i : Fin n) := (z (sourceRetainedBlock q n i)).2
    let covariance (z : Z) : Matrix (Fin q) (Fin q) ℂ :=
      fun b w => g.value (z (sourceBlackBlock q n b)) (z (sourceWhiteBlock q n w))
    let value (z : Z) (h : H) :=
      sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val (covariance z)
    let term (z : Z) (h : H) :=
      factor z * sourceRGWickHistorySign a h *
        (value z h * test (sites z) - value (center z) h * test (sites (center z)))
    Summable (fun u : {u : Z × H // jet u.1 = α} => term u.val.1 u.val.2) →
    (∑' u : {u : Z × H // jet u.1 = α}, term u.val.1 u.val.2) =
      ∑' z : {z : Z // jet z = α}, factor z.val *
        (renormalizedVertexCumulant a (covariance z.val) * test (sites z.val) -
          renormalizedVertexCumulant a (covariance (center z.val)) *
            test (sites (center z.val))) := by
  classical
  intro Z H jet sites covariance value term h
  let e : ({z : Z // jet z = α} × H) ≃ {u : Z × H // jet u.1 = α} :=
    { toFun := fun u => ⟨(u.1.val, u.2), u.1.property⟩
      invFun := fun u => (⟨u.val.1, u.property⟩, u.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h' : Summable (fun u : {z : Z // jet z = α} × H => term u.1.val u.2) :=
    (e.summable_iff.mpr h)
  rw [← e.tsum_eq]
  change (∑' u : {z : Z // jet z = α} × H, term u.1.val u.2) = _
  rw [h'.tsum_prod]
  apply tsum_congr
  intro z
  rw [tsum_fintype, renormalizedVertexCumulant_eq_sum_sourceRGWickHistory a heven,
    renormalizedVertexCumulant_eq_sum_sourceRGWickHistory a heven]
  simp only [term, value, Finset.sum_mul, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  ring

end TiltedIsing.Impl.RG
