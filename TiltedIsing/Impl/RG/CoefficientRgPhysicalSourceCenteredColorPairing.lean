-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedCoordinates

/-! # Localized pairing on the complete color datum -/

public section

namespace TiltedIsing.Impl.RG

/-- Reindex the joint pairing as a single sum over the complete Wick
position assignment. The test multiplier is evaluated with the two marked
positions centered, so it can carry the ordinary masked words and the
fixed datum normalization (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMarkedBilinear_fullPairing_eq_centered_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (i l : Fin (q + q + n)) (α : Fin (q + q + n) → JetLeg)
    (hi : (α i).1.val % 2 = 0) (hl : (α l).1.val % 2 ≠ 0)
    (hbi : ∀ j, sourceWhiteBlock q n j ≠ i) (hwi : ∀ j, sourceBlackBlock q n j ≠ l)
    (k : Fin n → ℂ) (J : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (Fin 2 → ℤ × ℤ) → ℂ) (hK : Summable K) :
    let X := Fin (q + q + n) → ℤ × ℤ
    let z (x : X) := fun j => (α j, x j)
    let w (x : X) := sourceRGMarkedOccurrenceAssignment (z x) i l 0
    let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
    let T (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Complex.exp (Complex.I * (sourceRGRetainedTestAngle (v ∘ sourceRetainedBlock q n) k : ℂ))
    let V (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      renormalizedVertexCumulant a
        (fun f j => g.value (v (sourceBlackBlock q n f)) (v (sourceWhiteBlock q n j)))
    (Summable fun x => ‖K (P x) * (J (w x) * (T (z x) * V (z x)))‖) →
    (Summable fun x : {x : X // P x = 0} => ‖J (w x) * (T (z x) * V (z x))‖) →
    (∑' x, (K (P x) - sourceBilinearLocal K (P x)) * (J (w x) * (T (z x) * V (z x)))) =
      ∑' x, K (P x) * (J (w x) * (T (w x) *
        sourceRGCenteredVertexCumulant g a (z x) i l 0 k)) := by
  classical
  intro X z w P T V hF h₀
  have hil : i ≠ l := fun h => hl (h ▸ hi)
  let Y := {j : Fin (q + q + n) // j ≠ i ∧ j ≠ l} → ℤ × ℤ
  let e : (Y × (Fin 2 → ℤ × ℤ)) ≃ X := sourceRGMarkedPositionEquiv i l hil
  have hP (y : Y) (x : Fin 2 → ℤ × ℤ) : P (e (y, x)) = x :=
    congrArg Prod.snd (e.symm_apply_apply (y, x))
  have hw (y : Y) (x : Fin 2 → ℤ × ℤ) :
      z (e (y, x)) = sourceRGMarkedOccurrenceAssignment (z (e (y, 0))) i l x :=
    sourceRGMarkedPositionEquiv_eq_assignment i l hil α (y, x)
  have hc (y : Y) (x : Fin 2 → ℤ × ℤ) : w (e (y, x)) = z (e (y, 0)) :=
    (congrArg (fun v => sourceRGMarkedOccurrenceAssignment v i l 0) (hw y x)).trans
      ((sourceRGMarkedOccurrenceAssignment_overwrite _ i l x 0).trans (hw y 0).symm)
  let F (y : Y) (x : Fin 2 → ℤ × ℤ) :=
    J (z (e (y, 0))) * (T (z (e (y, x))) * V (z (e (y, x))))
  have hprod : Summable fun u : Y × (Fin 2 → ℤ × ℤ) => ‖K u.2 * F u.1 u.2‖ := by
    apply (e.summable_iff.mpr hF).congr
    rintro ⟨y, x⟩
    change ‖K (P (e (y, x))) * (J (w (e (y, x))) * (T (z (e (y, x))) * V (z (e (y, x)))))‖ =
      ‖K x * F y x‖
    rw [hP, hc]
  have hb : Summable fun y : Y => ‖F y 0‖ := by
    let f (y : Y) : {x : X // P x = 0} := ⟨e (y, 0), hP y 0⟩
    have hf : Function.Injective f := by
      intro y y' he
      have he' : e (y, 0) = e (y', 0) := congrArg Subtype.val he
      exact congrArg Prod.fst (e.injective he')
    refine (h₀.comp_injective hf).congr ?_
    intro y
    change ‖J (w (e (y, 0))) * (T (z (e (y, 0))) * V (z (e (y, 0))))‖ = ‖F y 0‖
    rw [hc]
  obtain ⟨-, -, heq⟩ := sourceBilinearRemainder_jointPairing_eq_of_summable hK F hprod hb
  rw [← e.tsum_eq, ← e.tsum_eq]
  refine Eq.trans ?_ (heq.trans ?_)
  · apply tsum_congr
    rintro ⟨y, x⟩
    change (K (P (e (y, x))) - sourceBilinearLocal K (P (e (y, x)))) *
        (J (w (e (y, x))) * (T (z (e (y, x))) * V (z (e (y, x))))) =
      (K x - sourceBilinearLocal K x) * F y x
    rw [hP, hc]
  · apply tsum_congr
    rintro ⟨y, x⟩
    change K x * (F y x - F y 0) = K (P (e (y, x))) * (J (w (e (y, x))) *
      (T (w (e (y, x))) * sourceRGCenteredVertexCumulant g a (z (e (y, x))) i l 0 k))
    have ht := sourceRGCenteredVertexCumulant_test_difference (q := q) (n := n)
      g a (z (e (y, x))) i l hi hl hbi hwi 0 k
    change T (z (e (y, x))) * V (z (e (y, x))) -
        T (w (e (y, x))) * V (w (e (y, x))) =
      T (w (e (y, x))) * sourceRGCenteredVertexCumulant g a (z (e (y, x))) i l 0 k at ht
    rw [hP, hc]
    rw [hc] at ht
    unfold F
    rw [← mul_sub, ht]

end TiltedIsing.Impl.RG
