-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceFiniteRepresentatives

/-! # Finite approximation of the reduced source endpoint -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem positiveWords_sub (U V : PosWord → Raw) :
    Item5Expansion.positiveWords (fun e n a x => U e n a x - V e n a x) =
      item5Difference (Item5Expansion.positiveWords U) (Item5Expansion.positiveWords V) := by
  funext e n a x
  cases e <;> simp [Item5Expansion.positiveWords, item5Difference]

/-- At a common source-order, field-degree and spatial-range cutoff, the
marked endpoint mass gives a finite cover by members of the original
family. Every repeated ordered word in the cutoff is included. -/
theorem exists_finite_sourceEndpoint_cover_of_finite_head
    {X : Type*} (S : Set X) (U : X → PosWord → Raw) (p : Fin 2 → ℝ × ℝ) (mMax N : ℕ)
    (κ : ℝ) {b s ρ C d : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) (hd : 0 < d)
    (hTrans : ∀ X ∈ S, SourceTranslation p (U X))
    (hMass : ∀ X ∈ S, item5EndpointMass (Item5Expansion.positiveWords (U X)) κ b s ρ ≤
      ENNReal.ofReal C)
    (hHead : ∀ X ∈ S, ∀ (m : ℕ) (i : SourceJointIndex m 0),
      ¬ (m < mMax ∧ i.1 ≤ N ∧ conditionalRGPositionTreeLength s
        (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) ≤ (N : ℝ)) →
      sourceJointCoefficient κ b s (Item5Expansion.positiveWords (U X)) i = 0) :
    ∃ T ⊆ S, T.Finite ∧ ∀ X ∈ S, ∃ Y ∈ T,
      item5EndpointMass
        (item5Difference (Item5Expansion.positiveWords (U X)) (Item5Expansion.positiveWords (U Y)))
        κ b s ρ ≤ ENNReal.ofReal d := by
  classical
  let I := Σ m : ℕ, SourceJointIndex m 0
  let F (V : PosWord → Raw) (i : I) :=
    (↑(ρ ^ (i.1 + 1)) : ℂ) * sourceJointCoefficient κ b s (Item5Expansion.positiveWords V) i.2
  have hRead (V : PosWord → Raw) (hV : SourceTranslation p V) :
      (∑' i, ENNReal.ofReal ‖F V i‖) =
        item5EndpointMass (Item5Expansion.positiveWords V) κ b s ρ := by
    rw [sourceEndpointMass_eq_origin_of_translation hV κ hb hs, ENNReal.tsum_sigma']
    apply tsum_congr
    intro m
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    change ENNReal.ofReal ‖(↑(ρ ^ (m + 1)) : ℂ) *
      sourceJointCoefficient κ b s (Item5Expansion.positiveWords V) i‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ _),
      ENNReal.ofReal_mul (pow_nonneg hρ _)]
  let H : Finset I := (Finset.range mMax).sigma fun m =>
    (sourceJointIndex_finite_head m 0 hs N).toFinset
  have hBound (X : X) (hX : X ∈ S) (i : I) : ‖F (U X) i‖ ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    exact (ENNReal.le_tsum i).trans ((hRead (U X) (hTrans X hX)).trans_le (hMass X hX))
  have hTail (e : ℝ) (he : 0 < e) : ∃ A : Finset I, ∀ X ∈ S,
      (∑' i : {i // i ∉ A}, ENNReal.ofReal ‖F (U X) i.val‖) ≤ ENNReal.ofReal e := by
    refine ⟨H, fun X hX => ?_⟩
    have hz (i : {i // i ∉ H}) : F (U X) i.val = 0 := by
      have h := hHead X hX i.val.1 i.val.2 (fun hi => i.property
        (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi.1, by
          simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi.2⟩))
      change (↑(ρ ^ (i.val.1 + 1)) : ℂ) *
        sourceJointCoefficient κ b s (Item5Expansion.positiveWords (U X)) i.val.2 = 0
      rw [h, mul_zero]
    simp only [hz, norm_zero, ENNReal.ofReal_zero, tsum_zero, zero_le]
  obtain ⟨T, hT, hFinite, hClose⟩ :=
    exists_finite_representatives_of_uniform_coefficient_tails S (F ∘ U) C hBound hTail d hd
  refine ⟨T, hT, hFinite, ?_⟩
  intro X hX
  obtain ⟨Y, hY, hXY⟩ := hClose X hX
  let V (e : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :=
    U X e n a x - U Y e n a x
  have hV : SourceTranslation p V := by
    intro m e f y h n a x
    dsimp only [V]
    rw [hTrans X hX m e f y h n a x, hTrans Y (hT hY) m e f y h n a x, sub_mul]
  refine ⟨Y, hY, ?_⟩
  rw [← positiveWords_sub, ← hRead V hV]
  refine le_trans (le_of_eq (tsum_congr fun i => ?_)) hXY.le
  have h : F V i = F (U X) i - F (U Y) i := by
    simp only [F, V, positiveWords_sub, sourceJointCoefficient, item5Difference, mul_sub]
  rw [h]
  rfl

end TiltedIsing.Impl.RG.Packet3
