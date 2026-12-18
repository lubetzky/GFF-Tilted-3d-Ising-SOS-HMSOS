-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredPairing
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCancellation

/-! # Summing the localized marked pair over complementary occurrences -/

public section

namespace TiltedIsing.Impl.RG

/-- In a joint sum over the marked pair and complementary data, localization
can be moved from the marked kernel to the Wick test. The absolute sums
with the original and centered tests are the only convergence inputs
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceBilinearRemainder_jointPairing_eq_of_summable
    {Y : Type*} {K : (Fin 2 → ℤ × ℤ) → ℂ} (hK : Summable K)
    (F : Y → (Fin 2 → ℤ × ℤ) → ℂ)
    (hF : Summable fun u : Y × (Fin 2 → ℤ × ℤ) => ‖K u.2 * F u.1 u.2‖)
    (h₀ : Summable fun y => ‖F y 0‖) :
    let L (u : Y × (Fin 2 → ℤ × ℤ)) := (K u.2 - sourceBilinearLocal K u.2) * F u.1 u.2
    let R (u : Y × (Fin 2 → ℤ × ℤ)) := K u.2 * (F u.1 u.2 - F u.1 0)
    (Summable fun u => ‖L u‖) ∧ (Summable fun u => ‖R u‖) ∧
      (∑' u, L u) = ∑' u, R u := by
  classical
  intro L R
  let P (u : Y × (Fin 2 → ℤ × ℤ)) := K u.2 * F u.1 u.2
  let P₀ (u : Y × (Fin 2 → ℤ × ℤ)) := K u.2 * F u.1 0
  let Q (u : Y × (Fin 2 → ℤ × ℤ)) := sourceBilinearLocal K u.2 * F u.1 u.2
  have hloc : Summable fun x => ‖sourceBilinearLocal K x‖ := by
    apply summable_of_ne_finset_zero (s := {0})
    intro x hx
    have hx' : x ≠ 0 := by simpa using hx
    simp [sourceBilinearLocal, hx']
  have hP₀ : Summable fun u => ‖P₀ u‖ := by
    refine (h₀.mul_of_nonneg hK.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr ?_
    intro u
    simp [P₀, mul_comm]
  have hQ : Summable fun u => ‖Q u‖ := by
    refine (h₀.mul_of_nonneg hloc (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr ?_
    rintro ⟨y, x⟩
    by_cases hx : x = 0
    · subst x
      simp [Q, mul_comm]
    · simp [Q, sourceBilinearLocal, hx]
  have hL : Summable fun u => ‖L u‖ := by
    refine (hF.add hQ).of_nonneg_of_le (fun u => norm_nonneg _) ?_
    intro u
    simpa only [L, Q, sub_mul] using norm_sub_le (P u) (Q u)
  have hR : Summable fun u => ‖R u‖ := by
    refine (hF.add hP₀).of_nonneg_of_le (fun u => norm_nonneg _) ?_
    intro u
    simpa only [R, P, P₀, mul_sub] using norm_sub_le (P u) (P₀ u)
  refine ⟨hL, hR, ?_⟩
  rw [hL.of_norm.tsum_prod, hR.of_norm.tsum_prod]
  apply tsum_congr
  intro y
  have hf : Summable fun x => K x * F y x := (hF.prod_factor y).of_norm
  simpa only [L, R, smul_eq_mul] using
    sourceBilinearRemainder_pairing_eq_of_summable hK (F y) (by simpa only [smul_eq_mul] using hf)

/-- The full localized pairing for a signed Wick datum. The multiplier
may depend on the complementary assignments and contains the ordinary
children and the fixed jet factors. The localized result retains the
phase at the centered sites (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMarkedBilinear_jointPairing_eq_centered_of_summable
    {Y : Type*} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (z : Y → Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (hi : ∀ y, (z y i).1.1.val % 2 = 0) (hl : ∀ y, (z y l).1.1.val % 2 ≠ 0)
    (hbi : ∀ j, sourceWhiteBlock q n j ≠ i) (hwi : ∀ j, sourceBlackBlock q n j ≠ l)
    (k : Fin n → ℂ) (M : Y → ℂ) (K : (Fin 2 → ℤ × ℤ) → ℂ) (hK : Summable K) :
    let w (y : Y) := sourceRGMarkedOccurrenceAssignment (z y) i l
    let T (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I * (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock q n) k : ℂ))
    let V (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a
        (fun f j => g.value (v (sourceBlackBlock q n f)) (v (sourceWhiteBlock q n j)))
    let F (y : Y) (x : Fin 2 → ℤ × ℤ) := M y * (T (w y x) * V (w y x))
    (Summable fun u : Y × (Fin 2 → ℤ × ℤ) => ‖K u.2 * F u.1 u.2‖) →
    (Summable fun y => ‖F y 0‖) →
    (∑' u : Y × (Fin 2 → ℤ × ℤ), (K u.2 - sourceBilinearLocal K u.2) * F u.1 u.2) =
      ∑' u : Y × (Fin 2 → ℤ × ℤ), K u.2 *
        (M u.1 * (T (w u.1 0) * sourceRGCenteredVertexCumulant g a (w u.1 u.2) i l 0 k)) := by
  classical
  intro w T V F hF h₀
  obtain ⟨-, -, h⟩ := sourceBilinearRemainder_jointPairing_eq_of_summable hK F hF h₀
  rw [h]
  apply tsum_congr
  rintro ⟨y, x⟩
  have hlabel (v : Fin 2 → ℤ × ℤ) (j : Fin (q + q + n)) : (w y v j).1 = (z y j).1 := by
    unfold w sourceRGMarkedOccurrenceAssignment
    rw [sourceShellHistoryMoveSite_fst, sourceShellHistoryMoveSite_fst]
  have hc : sourceRGMarkedOccurrenceAssignment (w y x) i l 0 = w y 0 := by
    funext j
    apply Prod.ext
    · have he :
          (sourceRGMarkedOccurrenceAssignment (w y x) i l 0 j).1 = (w y x j).1 := by
        unfold sourceRGMarkedOccurrenceAssignment
        rw [sourceShellHistoryMoveSite_fst, sourceShellHistoryMoveSite_fst]
      exact he.trans ((hlabel x j).trans (hlabel 0 j).symm)
    · by_cases hjl : j = l
      · subst j
        simp [w, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite]
      · by_cases hji : j = i
        · subst j
          simp [w, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, hjl]
        · simp [w, sourceRGMarkedOccurrenceAssignment, sourceShellHistoryMoveSite, hjl, hji]
  have ht := sourceRGCenteredVertexCumulant_test_difference g a (w y x) i l
    (by rw [hlabel]; exact hi y) (by rw [hlabel]; exact hl y) hbi hwi 0 k
  change T (w y x) * V (w y x) - T (sourceRGMarkedOccurrenceAssignment (w y x) i l 0) *
    V (sourceRGMarkedOccurrenceAssignment (w y x) i l 0) =
    T (sourceRGMarkedOccurrenceAssignment (w y x) i l 0) *
      sourceRGCenteredVertexCumulant g a (w y x) i l 0 k at ht
  rw [hc] at ht
  change K x * (M y * (T (w y x) * V (w y x)) - M y * (T (w y 0) * V (w y 0))) = _
  rw [← mul_sub, ht]

end TiltedIsing.Impl.RG
