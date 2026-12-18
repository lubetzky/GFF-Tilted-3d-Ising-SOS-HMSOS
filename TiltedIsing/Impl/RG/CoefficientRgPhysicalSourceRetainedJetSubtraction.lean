-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedJetTransport
import Mathlib.Tactic

/-! # Jet powers in the signed Wick subtraction -/

public section

namespace TiltedIsing.Impl.RG

/-- The retained jet factor is common to the two Wick evaluations of a
bilinear subtraction. Position moves preserve the jet labels. The formula
also applies to the sampled term by setting the second test coefficient
to zero (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGWickHistory_sub_withChildJetWeight
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {s : ℝ} (hs : 0 < s) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z y y' : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (hy : ∀ i, (y i).1 = (z i).1) (hy' : ∀ i, (y' i).1 = (z i).1)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (c t t' : ℂ) :
    let F (g₀ : JetKernelOneStepPairingData p) (x : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val
        (fun i j => g₀.value (x (sourceBlackBlock q n i)) (x (sourceWhiteBlock q n j)))
    let K' (i : Fin r) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      (s : ℂ) ^ jetWordOrder α * K i α x
    let retained := (s : ℂ) ^ jetWordOrder (fun i => (z (sourceRetainedBlock q n i)).1)
    c * jetKernelOneStepInputProduct a K' z *
      (F (sourceRGRescaledPairing g s) y * t - F (sourceRGRescaledPairing g s) y' * t') =
    retained * (c * jetKernelOneStepInputProduct a K z * (F g y * t - F g y' * t')) := by
  intro F K' retained
  have h₁ : F (sourceRGRescaledPairing g s) y * jetKernelOneStepInputProduct a K' z =
      retained * (F g y * jetKernelOneStepInputProduct a K z) :=
    sourceRGWickHistory_withChildJetWeight g hs a h z y hy K
  have h₂ : F (sourceRGRescaledPairing g s) y' * jetKernelOneStepInputProduct a K' z =
      retained * (F g y' * jetKernelOneStepInputProduct a K z) :=
    sourceRGWickHistory_withChildJetWeight g hs a h z y' hy' K
  calc
    _ = c * (F (sourceRGRescaledPairing g s) y * jetKernelOneStepInputProduct a K' z * t -
        F (sourceRGRescaledPairing g s) y' * jetKernelOneStepInputProduct a K' z * t') := by ring
    _ = _ := by rw [h₁, h₂]; ring

end TiltedIsing.Impl.RG
