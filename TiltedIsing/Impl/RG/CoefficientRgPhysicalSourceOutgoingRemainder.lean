-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelfHalfScale
import Mathlib.Tactic

/-! # Outgoing source remainder with spatial reserve -/

public section

namespace TiltedIsing.Impl.RG

/-- At fixed even output degree, the anchored remainder norm at the next
scale is controlled by the outgoing jet mass with the incoming spatial
exponential. The same comparison holds after subtracting the local jet,
since its support is annihilated by the first-moment factor
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGOutgoingRemainder_le_of_spatialReserve
    {κ κa : ℝ} (hκ : 0 ≤ κ) (hpos : 0 < κ + κa) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ s : ℝ}, 0 ≤ ρ → 0 < s → ∀ k : ℕ,
      let n := 2 * k + 2
      let X := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
      ∀ (F L : X → ℂ),
      (∀ u, L u ≠ 0 → k + jetWordOrder u.1 = 0 ∧ u.2 = 0) →
      let t := s / 2
      let M (u : X) := (ρ * Real.sqrt t) ^ n *
        (4 * sourceAnchoredAreaWeight (κ + κa) s 0 u.2) *
        t ^ jetWordOrder u.1 * ‖F u‖ / (n.factorial : ℝ)
      let R (u : X) := sourceRGRawAnchoredRemainderWeight κ κa ρ t ⟨k, u⟩ *
        ‖F u - L u‖
      Summable M → Summable R ∧ (∑' u, R u) ≤ C * t * ∑' u, M u := by
  obtain ⟨C, hC, hspace⟩ := sourceRGRemainderSpatial_half_le hκ hpos
  refine ⟨C, hC, ?_⟩
  intro ρ s hρ hs k n X F L hL t M R hM
  have ht : 0 < t := by dsimp only [t]; positivity
  have hareaf : 4 * (s ^ 2)⁻¹ = (t ^ 2)⁻¹ := by
    dsimp only [t]
    field_simp
    ring
  have hfactor : (ρ * Real.sqrt t) ^ n = ρ ^ n * t ^ (k + 1) := by
    rw [mul_pow, show n = 2 * (k + 1) by dsimp only [n]; omega,
      pow_mul (Real.sqrt t), Real.sq_sqrt ht.le]
  have hle (u : X) : R u ≤ (C * t) * M u := by
    let W := sourceRGRawAnchoredRemainderWeight κ κa ρ t ⟨k, u⟩
    have hR : R u = W * ‖F u‖ := by
      by_cases h : L u = 0
      · simp [R, W, h]
      · obtain ⟨he, hx⟩ := hL u h
        have hw : W = 0 := by
          dsimp only [W, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight]
          rw [ite_eq_left he, hx]
          simp [rgIntegerDisplacement]
        change W * ‖F u - L u‖ = W * ‖F u‖
        rw [hw, zero_mul, zero_mul]
    rw [hR]
    let H := jetPositionWeight κ t u.2 *
      jetPositionWeight κa t (Fin.cons 0 u.2) *
      (if k + jetWordOrder u.1 = 0 then t * ∑ l, ‖rgIntegerDisplacement (u.2 l)‖ else 1)
    let Q := ρ ^ n / (n.factorial : ℝ) * t ^ (k + jetWordOrder u.1) * ‖F u‖
    have hH : H ≤ C * jetPositionWeight (κ + κa) s (Fin.cons 0 u.2) :=
      hspace s hs ⟨k, u⟩
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    calc
      W * ‖F u‖ = Q * H := by
        dsimp only [W, Q, H, sourceRGRawAnchoredRemainderWeight,
          sourceRGRawRemainderWeight, sourceRGRawSourceWeight]
        ring
      _ ≤ Q * (C * jetPositionWeight (κ + κa) s (Fin.cons 0 u.2)) :=
        mul_le_mul_of_nonneg_left hH hQ
      _ = _ := by
        dsimp only [Q, M, sourceAnchoredAreaWeight]
        rw [hfactor, ← mul_assoc (4 : ℝ), hareaf, pow_add t, pow_succ t k]
        field_simp
  have hmajor := hM.mul_left (C * t)
  have hR := hmajor.of_nonneg_of_le (fun u => by
    dsimp only [R, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
      sourceRGRawSourceWeight, jetPositionWeight]
    split <;> positivity) hle
  exact ⟨hR, (hR.tsum_le_tsum hle hmajor).trans_eq tsum_mul_left⟩

end TiltedIsing.Impl.RG
