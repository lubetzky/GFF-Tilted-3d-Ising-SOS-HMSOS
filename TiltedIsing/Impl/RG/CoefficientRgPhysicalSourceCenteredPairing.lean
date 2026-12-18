-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredTest
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalization
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCancellation

/-! # The localized marked pair in a fixed Wick test -/

public section

namespace TiltedIsing.Impl.RG

/-- Vary the two sites of the source bilinear, leaving its jet labels
and the complementary occurrence data fixed. -/
@[expose] def sourceRGMarkedOccurrenceAssignment {N : ℕ}
    (z : Fin N → JetLeg × (ℤ × ℤ)) (i l : Fin N) (x : Fin 2 → ℤ × ℤ) :
    Fin N → JetLeg × (ℤ × ℤ) :=
  sourceShellHistoryMoveSite (sourceShellHistoryMoveSite z (some i) (x 0)) (some l) (x 1)

/-- The signed pairing of the zero-jet remainder at a fixed complementary
assignment uses the centered cumulant. Ordinary child sites and the
jet multipliers of the retained test may be fixed during this sum
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMarkedBilinear_pairing_eq_centered_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (hi : (z i).1.1.val % 2 = 0) (hl : (z l).1.1.val % 2 ≠ 0)
    (hbi : ∀ j, sourceWhiteBlock q n j ≠ i) (hwi : ∀ j, sourceBlackBlock q n j ≠ l)
    (k : Fin n → ℂ) (K : (Fin 2 → ℤ × ℤ) → ℂ) (hK : Summable K) :
    let w := sourceRGMarkedOccurrenceAssignment z i l
    let T (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I * (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock q n) k : ℂ))
    let V (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a
        (fun f j => g.value (v (sourceBlackBlock q n f)) (v (sourceWhiteBlock q n j)))
    let f (x : Fin 2 → ℤ × ℤ) := T (w x) * V (w x)
    (Summable fun x => K x * f x) →
    (∑' x, (K x - sourceBilinearLocal K x) * f x) =
      ∑' x, K x * (T (w 0) * sourceRGCenteredVertexCumulant g a (w x) i l 0 k) := by
  classical
  intro w T V f hf
  have hp := sourceBilinearRemainder_pairing_eq_of_summable hK f
    (by simpa only [smul_eq_mul] using hf)
  simp only [smul_eq_mul] at hp
  rw [hp]
  apply tsum_congr
  intro x
  apply congrArg (K x * ·)
  have hlabel (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
      (v : Fin 2 → ℤ × ℤ) (j : Fin (q + q + n)) :
      (sourceRGMarkedOccurrenceAssignment y i l v j).1 = (y j).1 := by
    unfold sourceRGMarkedOccurrenceAssignment
    rw [sourceShellHistoryMoveSite_fst, sourceShellHistoryMoveSite_fst]
  have hfst (j : Fin (q + q + n)) : (w x j).1 = (z j).1 := hlabel z x j
  have hc : sourceRGMarkedOccurrenceAssignment (w x) i l 0 = w 0 := by
    funext j
    apply Prod.ext
    · exact (hlabel (w x) 0 j).trans ((hfst j).trans (hlabel z 0 j).symm)
    · by_cases hjl : j = l
      · subst j
        simp [w, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite]
      · by_cases hji : j = i
        · subst j
          simp [w, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, hjl]
        · simp [w, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, hjl, hji]
  have h := sourceRGCenteredVertexCumulant_test_difference g a (w x) i l
    (by rw [hfst]; exact hi) (by rw [hfst]; exact hl) hbi hwi 0 k
  dsimp only at h
  change T (w x) * V (w x) - T (sourceRGMarkedOccurrenceAssignment (w x) i l 0) *
    V (sourceRGMarkedOccurrenceAssignment (w x) i l 0) =
    T (sourceRGMarkedOccurrenceAssignment (w x) i l 0) *
      sourceRGCenteredVertexCumulant g a (w x) i l 0 k at h
  rw [hc] at h
  exact h

end TiltedIsing.Impl.RG
