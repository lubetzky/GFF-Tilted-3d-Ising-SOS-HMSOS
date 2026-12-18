-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickPairing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetSubtraction
import Mathlib.Tactic

/-! # Regrouping a rescaled signed Wick series -/

public section

namespace TiltedIsing.Impl.RG

/-- On a retained-word fiber the rescaled physical subtraction has a common
nonzero jet factor. Absolute convergence of the rescaled tested series
therefore suffices to group the raw series by Wick histories and recover the
physical cumulant (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). The centering map
preserves the labels while moving the tested positions. -/
theorem sourceRGCenteredWickPairing_summable_and_tsum_eq_of_rescaled
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ v, Even (a.words v).length) {s : ℝ} (hs : 0 < s)
    (α : Fin n → JetLeg) (test : (Fin n → ℤ × ℤ) → ℂ)
    (center : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) →
      (Fin (q + q + n) → JetLeg × (ℤ × ℤ)))
    (hcenter : ∀ z i, (center z i).1 = (z i).1)
    (K : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
      (Fin (a.words v).length → ℤ × ℤ) → ℂ) :
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let jet (z : Z) (i : Fin n) := (z (sourceRetainedBlock q n i)).1
    let sites (z : Z) (i : Fin n) := (z (sourceRetainedBlock q n i)).2
    let covariance (G : JetKernelOneStepPairingData p) (z : Z) : Matrix (Fin q) (Fin q) ℂ :=
      fun i l => G.value (z (sourceBlackBlock q n i)) (z (sourceWhiteBlock q n l))
    let value (G : JetKernelOneStepPairingData p) (z : Z) (h : H) :=
      sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val (covariance G z)
    let K' (v : Fin (r + 1)) (γ : Fin (a.words v).length → JetLeg)
        (x : Fin (a.words v).length → ℤ × ℤ) :=
      (s : ℂ) ^ jetWordOrder γ * K v γ x
    let coeff (z : Z) (U : (v : Fin (r + 1)) → (Fin (a.words v).length → JetLeg) →
        (Fin (a.words v).length → ℤ × ℤ) → ℂ) :=
      (((s ^ 2)⁻¹ : ℝ) : ℂ) * jetKernelOneStepInputProduct a U z
    let term (G : JetKernelOneStepPairingData p) (f : Z → ℂ) (z : Z) (h : H) :=
      f z * sourceRGWickHistorySign a h *
        (value G z h * test (sites z) - value G (center z) h * test (sites (center z)))
    let I := {u : Z × H // jet u.1 = α}
    Summable (fun u : I => term (sourceRGRescaledPairing g s) (fun z => coeff z K') u.val.1 u.val.2) →
    Summable (fun u : I => term g (fun z => coeff z K) u.val.1 u.val.2) ∧
      (∑' u : I, term g (fun z => coeff z K) u.val.1 u.val.2) =
        ∑' z : {z : Z // jet z = α}, coeff z.val K *
          (renormalizedVertexCumulant a (covariance g z.val) * test (sites z.val) -
            renormalizedVertexCumulant a (covariance g (center z.val)) *
              test (sites (center z.val))) := by
  intro Z H jet sites covariance value K' coeff term I h
  let c : ℂ := (s : ℂ) ^ jetWordOrder α
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have heq (u : I) :
      term (sourceRGRescaledPairing g s) (fun z => coeff z K') u.val.1 u.val.2 =
        c * term g (fun z => coeff z K) u.val.1 u.val.2 := by
    have hu := sourceRGWickHistory_sub_withChildJetWeight g hs a u.val.2
      u.val.1 u.val.1 (center u.val.1) (fun _ => rfl) (hcenter u.val.1) K
      ((((s ^ 2)⁻¹ : ℝ) : ℂ) * sourceRGWickHistorySign a u.val.2)
      (test (sites u.val.1)) (test (sites (center u.val.1)))
    change _ = (s : ℂ) ^ jetWordOrder (jet u.val.1) * _ at hu
    rw [u.property] at hu
    dsimp only [term, value, coeff, c, K', covariance] at *
    linear_combination hu
  have hraw : Summable (fun u : I => term g (fun z => coeff z K) u.val.1 u.val.2) := by
    refine (h.mul_left c⁻¹).congr ?_
    intro u
    change c⁻¹ * term (sourceRGRescaledPairing g s) (fun z => coeff z K') u.val.1 u.val.2 = _
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact ⟨hraw, sourceRGCenteredWickPairing_tsum_eq_of_summable g a heven α test
    center (fun z => coeff z K) hraw⟩

end TiltedIsing.Impl.RG
