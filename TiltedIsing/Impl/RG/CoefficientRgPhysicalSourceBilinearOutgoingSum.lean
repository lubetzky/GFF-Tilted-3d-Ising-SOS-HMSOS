-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingSeries
import Mathlib.Tactic

/-! # Norm of the coefficient sum of the physical bilinear representatives -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The retained datum has exactly the positive even degree used in
the outgoing remainder weight. -/
theorem SourceRGBilinearOutgoingSector.external_eq {r : ℕ} {f : Fin (r + 1) → ℕ}
    (z : SourceRGBilinearOutgoingSector f) :
    z.datum.external = 2 * z.orderExcess + 2 := by
  have he := z.1.property
  obtain ⟨_, hn, hmin, _⟩ := Finset.mem_filter.mp he
  have h := Nat.two_mul_div_two_of_even hn
  rw [show z.datum.external = ∑ i, z.1.val i from z.datum.external_eq]
  dsimp only [SourceRGBilinearOutgoingSector.orderExcess]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- Absolute mass of the representative series bounds its coefficient
sum in the outgoing weighted space. Every coefficient of positive
weight is absolutely convergent before weighting. The zero-weight
coefficients are handled by the local bilinear readout
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGBilinearOutgoingSum_le_of_representativeMass
    {A : Type*} (n k : A → ℕ) (hn : ∀ a, n a = 2 * k a + 2)
    (raw : (a : A) → (Fin (n a) → JetLeg) → (Fin (n a) → ℤ × ℤ) → ℂ)
    (ζ : ℂ) {κ ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    let X (l : ℕ) := (Fin (2 * l + 2) → JetLeg) × (Fin (2 * l + 2) → ℤ × ℤ)
    let F (u : Σ a, X (k a)) := sourceRGBilinearOutgoingTerm (raw u.1) ζ κ ρ s (k u.1) u.2
    let w (i : SourceRGRawSourceIndex) := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i
    let T (i : SourceRGRawSourceIndex) (a : A) :=
      sourceRGRawNormalize ζ (sourceRGRawSector (raw a)) (2 * i.1 + 2) i.2.1 i.2.2
    let B (i : SourceRGRawSourceIndex) := w i * ‖∑' a, T i a‖
    Summable F →
      Summable (fun v : SourceRGRawSourceIndex × A => w v.1 * ‖T v.1 v.2‖) ∧
      (∀ i, 0 < w i → Summable (fun a => ‖T i a‖)) ∧
      Summable B ∧ (∑' i, B i) ≤ ∑' u, F u := by
  intro X F w T B hF
  have hw (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  let E (v : Σ a, X (k a)) : SourceRGRawSourceIndex × A := (⟨k v.1, v.2⟩, v.1)
  have hinj : Function.Injective E := by
    rintro ⟨a, u⟩ ⟨a', u'⟩ h
    have ha : a = a' := congrArg Prod.snd h
    subst a'
    have hu : u = u' := (Sigma.mk.inj (congrArg Prod.fst h)).2.eq
    subst u'
    rfl
  let S (v : SourceRGRawSourceIndex × A) := w v.1 * ‖T v.1 v.2‖
  have hS : Function.extend E F 0 = S := by
    funext ⟨⟨l, u⟩, a⟩
    by_cases hl : k a = l
    · subst l
      exact hinj.extend_apply _ _ ⟨a, u⟩
    · have hout : ¬∃ v, E v = (⟨l, u⟩, a) := by
        rintro ⟨⟨a', x⟩, h⟩
        have he : a' = a := congrArg Prod.snd h
        subst a'
        exact hl (congrArg (fun v : SourceRGRawSourceIndex × A => v.1.1) h)
      rw [Function.extend_apply' _ _ _ hout]
      have hn' : 2 * l + 2 ≠ n a := by rw [hn a]; omega
      simp only [S, T, sourceRGRawNormalize, sourceRGRawSector, dite_eq_right hn',
        mul_zero, norm_zero, Pi.zero_apply]
  have hsum := hF.hasSum
  rw [← hasSum_extend_zero hinj, hS] at hsum
  have hnonneg (v : SourceRGRawSourceIndex × A) : 0 ≤ S v :=
    mul_nonneg (hw v.1) (norm_nonneg _)
  obtain ⟨hrows, htotal⟩ := (summable_prod_of_nonneg hnonneg).mp hsum.summable
  have habs (i : SourceRGRawSourceIndex) (hi : 0 < w i) : Summable (fun a => ‖T i a‖) :=
    ((hrows i).mul_left (w i)⁻¹).congr (fun a => by
      dsimp only [S]
      rw [← mul_assoc, inv_mul_cancel₀ hi.ne', one_mul])
  refine ⟨hsum.summable, habs, ?_⟩
  have htri (i : SourceRGRawSourceIndex) : B i ≤ ∑' a, S (i, a) := by
    rcases (hw i).eq_or_lt with h | hi
    · simp only [B, S, ← h, zero_mul, tsum_zero, le_refl]
    · change w i * ‖∑' a, T i a‖ ≤ ∑' a, w i * ‖T i a‖
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (habs i hi)) hi.le
  have hB : Summable B := htotal.of_nonneg_of_le
    (fun i => mul_nonneg (hw i) (norm_nonneg _)) htri
  refine ⟨hB, (hB.tsum_le_tsum htri htotal).trans_eq ?_⟩
  rw [← hsum.summable.tsum_prod]
  exact hsum.tsum_eq

end TiltedIsing.Impl.RG
