-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DegreePayment

/-! # Positive-shell ordinary contraction envelopes on one degree reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- A uniform total mass at a child bounds the one degree used in a
literal Wick datum. -/
theorem item4_joinedDegreeMass_le_joinedNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    item4JoinedDegreeMass K κ b s n ≤ wickJoinedNormAt K κ b s := by
  rw [← wickJoinedReweight_normAt K κ b s hs]
  exact ENNReal.le_tsum n

/-- Apply the Wick count on the whole ordinary child family. The original
complete colour weights partition the child mass and the strict counting
reserve pays the summation over degrees. -/
theorem item4_contractedEnvelope_of_joinedEnvelope
    {p : Fin 2 → ℝ × ℝ} {I Y : Type} (U : Set Y)
    (K : I → Y → JetKernel p) (g : Y → JetKernelOneStepPairingData p)
    (ζ : Y → ℂ) {κ b s c₁ cΓ a q : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (ha : 0 ≤ a) (hq : 0 < q) (hq₁ : q < 1)
    (hSelf : a + Real.sqrt cΓ / b / q ≤ 4 / 5)
    (hBranch : a + 4 * (Real.sqrt cΓ / b / q) ≤ 1)
    (hG : ∀ y ∈ U, Nonempty (JetKernelTreeShellControl (g y)
      (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ))
    (hζ : ∀ y ∈ U, ζ y ≠ 0 ∧ 1 / Real.sqrt (2 * ‖ζ y‖) ≤ q * a)
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (x : ℝ) (hx : 0 ≤ x)
    (hMass : (∑' i, ENNReal.ofReal (m i)) ≤ ENNReal.ofReal x)
    (hK : ∀ y ∈ U, ∀ i, wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) :
    let G := ∑' n : ℕ, q ^ (n + 2)
    let τ := Real.sqrt cΓ / b / q
    (c₁ / cΓ) * (G * x) ≤ 1 →
    ∃ (wS : JetKernelOneStepCanonicalSelfIndex × I → ℝ)
      (wB : ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) → ℝ),
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wB i) ∧ Summable wS ∧ Summable wB ∧
      (∑' i, wS i) ≤ 4 * jetKernelOneStepSelfConstant * τ ^ 2 * (G * x) ∧
      (∑' i, wB i) ≤ 2 * (c₁ / cΓ) * (G * x) ^ 2 ∧
      (∀ y ∈ U, ∀ i,
        (wickJoinedReweight ((JetKernel.oneStepCanonicalSelf (g y) i.1 (K i.2 y)).normalize (ζ y))
          κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wS i)) ∧
      ∀ y ∈ U, ∀ i,
        (wickJoinedReweight (((JetKernel.oneStepColorContraction (g y) (i.1 + 2) i.2.1
          (fun l => K (i.2.2 l) y)).smul ((i.1 + 2).factorial : ℂ)⁻¹).normalize (ζ y))
          κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wB i) := by
  intro G τ hSmall
  let lam := c₁ / cΓ
  let A (i : I) (n : ℕ) := q ^ (n + 2) * m i
  obtain ⟨hG₀, hA, hAs, hAMass⟩ := item4_geometricChildEnvelope_mass q hq.le hq₁ m hm x hx hMass
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  let wS (i : JetKernelOneStepCanonicalSelfIndex × I) :=
    item4CountedEnvelope i.1.datum (fun _ => A i.2) a τ lam
  let wB (i : (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) :=
    item4CountedEnvelope i.2.1 (fun l => A (i.2.2 l)) a τ lam
  obtain ⟨hwS, hwB, hsS, hsB, hMs, hMb⟩ :=
    item4_countedEnvelope_summable_of_degreeEnvelope ha hτ (div_nonneg hc₁ hcΓ.le)
      hSelf hBranch A hA hAs (G * x) (mul_nonneg hG₀ hx) hSmall hAMass
  have hpay {r : ℕ} (d : JetKernelOneStepColorDatum r) (ch : Fin r → I) :
      item4CountedEnvelope d (fun i _ => m (ch i)) (q * a) (Real.sqrt cΓ / b) lam =
        item4CountedEnvelope d (fun i => A (ch i)) a τ lam := by
    have hτeq : Real.sqrt cΓ / b = q * τ := by dsimp only [τ]; field_simp
    rw [hτeq, item4_countedEnvelope_degree_payment]
  refine ⟨wS, wB, hwS, hwB, hsS, hsB, hMs, hMb, ?_, ?_⟩
  · intro y hy i
    let S := (hG y hy).some
    have h := item4_pretrim_le_countedEnvelope_of_finiteJoined i.1.datum S
      hb hκ (ζ y) (hζ y hy).1 (fun _ => K i.2 y) (fun _ _ => m i.2)
      (fun _ _ => hm i.2) (fun _ => (hK y hy i.2).trans_lt ENNReal.ofReal_lt_top)
      (fun _ n => (item4_joinedDegreeMass_le_joinedNorm (K i.2 y) κ b s S.scale_pos.le n).trans
        (hK y hy i.2)) (q * a) (hζ y hy).2
    rw [hpay i.1.datum (fun _ => i.2)] at h
    simpa only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, JetKernel.oneStep_smul_one,
      JetKernel.oneStepCanonicalSelf, wS] using h
  · intro y hy i
    let S := (hG y hy).some
    have h := item4_pretrim_le_countedEnvelope_of_finiteJoined i.2.1 S hb hκ
      (ζ y) (hζ y hy).1 (fun l => K (i.2.2 l) y) (fun l _ => m (i.2.2 l))
      (fun l _ => hm (i.2.2 l)) (fun l => (hK y hy (i.2.2 l)).trans_lt ENNReal.ofReal_lt_top)
      (fun l n => (item4_joinedDegreeMass_le_joinedNorm (K (i.2.2 l) y) κ b s S.scale_pos.le n).trans
        (hK y hy (i.2.2 l))) (q * a) (hζ y hy).2
    rw [hpay i.2.1 i.2.2] at h
    exact h

end TiltedIsing.Impl.RG.Packet3
