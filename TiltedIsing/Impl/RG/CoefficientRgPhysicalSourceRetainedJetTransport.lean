-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import Mathlib.Tactic

/-! # Jet powers in the retained Wick representative -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Every contracted derivative power cancels between the child kernel and
the rescaled history. The resulting factor is the retained jet weight.
The covariance can use moved positions while the child coefficients keep
their original positions, as in both the centered and sampled terms
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGWickHistory_withChildJetWeight
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {s : ℝ} (hs : 0 < s) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z z' : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (hlabels : ∀ i, (z' i).1 = (z i).1)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let F (g₀ : JetKernelOneStepPairingData p) :=
      sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val
        (fun i j => g₀.value (z' (sourceBlackBlock q n i)) (z' (sourceWhiteBlock q n j)))
    let K' (i : Fin r) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      (s : ℂ) ^ jetWordOrder α * K i α x
    let retained := (s : ℂ) ^ jetWordOrder (fun i => (z (sourceRetainedBlock q n i)).1)
    F (sourceRGRescaledPairing g s) * jetKernelOneStepInputProduct a K' z =
      retained * (F g * jetKernelOneStepInputProduct a K z) := by
  intro F K' retained
  let f (i : Fin (q + q + n)) : ℂ := (s : ℂ) ^ (z i).1.2.order
  let B := ∏ i : Fin q, f (sourceBlackBlock q n i)
  let W := ∏ i : Fin q, f (sourceWhiteBlock q n i)
  let jet (i : Fin r) := (s : ℂ) ^ jetWordOrder (fun j => (z ((a.words i).get j)).1)
  have hj : (∏ i, jet i) = (B * W) * retained := by
    simp only [jet, retained, jetWordOrder, ← Finset.prod_pow_eq_pow_sum]
    rw [show (∏ i, ∏ j : Fin (a.words i).length, (s : ℂ) ^ (z ((a.words i).get j)).1.2.order) =
      ∏ j, f j from jetKernelOneStep_prod_occurrences a f]
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    rfl
  have hK : jetKernelOneStepInputProduct a K' z =
      (∏ i, jet i) * jetKernelOneStepInputProduct a K z := by
    unfold jetKernelOneStepInputProduct K' jet
    rw [Finset.prod_mul_distrib]
  have hF : F (sourceRGRescaledPairing g s) = (B⁻¹ * W⁻¹) * F g := by
    change sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val
      (fun i j => (sourceRGRescaledPairing g s).value
        (z' (sourceBlackBlock q n i)) (z' (sourceWhiteBlock q n j))) = _
    simp only [sourceRGRescaledPairing, jetKernelOneStepJetPairing, hlabels]
    simpa only [Finset.prod_inv_distrib] using
      sourceShellHistoryValue_row_column h.1.val a.blackVertex a.whiteVertex h.2.val
        (fun i j => g.value (z' (sourceBlackBlock q n i)) (z' (sourceWhiteBlock q n j)))
        (fun i => (f (sourceBlackBlock q n i))⁻¹) (fun j => (f (sourceWhiteBlock q n j))⁻¹)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hs')
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ hs')
  rw [hF, hK, hj]
  field_simp <;> ring

end TiltedIsing.Impl.RG
