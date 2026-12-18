-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawUnaryInput
public import TiltedIsing.Impl.RG.WardFixedPlaneRawNonlinearInput
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellIncrement

/-! # The change of pinned children in the Ward ultraviolet increment -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

/-- The full native increment acts on the signed incoming defect with
cost at most five in the lower-scale selected norm. -/
theorem unitShellIncrementInput_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∃ R₀ > 0, ∀ κ R : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ R → R ≤ R₀ →
    ∀ (a : ℝ) (hak : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ L → 1 ≤ a*L →
    ∀ (n h : ℕ), h < n →
    ∀ (d : ℕ → ℕ → ℕ) (U : ∀ r q, Finset (Finset (Fin (2*d r q)))),
      (∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ) ↑(U r q)) →
    ∀ (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q),
      let T := a*L
      let ht := mul_pos (ha hak) hL
      letI : Fact (0 < T) := ⟨ht⟩
      let C := nativeUVC3PinnedTorusInputs T a ht (ha hak) unitTop (h+1) n
      let P := nativeUVC3PinnedWrappedPlaneInputs T a unitTop (h+1) n

      let W r q := referenceUV_torusSelectedSteinerMass T κ (referenceUV_fermionFugacity ε h) (U r q)
        (fun u χ β =>
          nativeUVC3PinnedInputShellIncrement (r := r) T ht n h C χ u.val β (j r q u) -
          nativeUVC3PinnedInputShellIncrement (r := r) T ht n h P χ u.val β (j r q u))
      referenceUV_uvNormScale h * (∑' r, ∑' q, (ENNReal.ofReal R)^r * (0 : ℝ≥0∞)^q * W r q) ≤
        5 * D T a ht (ha hak) κ ε R unitTop n (h+1) := by
  obtain ⟨δU, hδU, HU⟩ := unitUnaryInput_le_on_compact K hK ha ε he hsmall
  obtain ⟨δN, hδN, R₀, hR₀, HN⟩ := unitNonlinearInput_le_on_compact K hK ha ε he hsmall
  refine ⟨min δU δN, lt_min hδU hδN, R₀, hR₀, ?_⟩
  intro κ R hκ hκδ hR hRR a hak L hL hL₁ hT n h hn d U hU j T ht C P W
  letI : Fact (0 < T) := ⟨ht⟩
  let F := referenceUV_fermionFugacity ε h
  let γ := ENNReal.ofReal R
  let τ := referenceUV_uvNormScale h
  let E := D T a ht (ha hak) κ ε R unitTop n (h+1)
  let V (X : NativeUVC3PinnedCoefficients) (r q : ℕ)
      (u : U r q) (χ : Fin q → Bool) (β : Fin u.val.card → Bool × Bool) :=
    nativeUVC3PinnedInputShellArity (r := r) T ht n
      (((h+1 : ℕ) : ℤ)-1) (h+1 : ℕ) 1 X χ u.val β (j r q u) -
    nativeUVC3PinnedInputShellArity (r := r) T ht n
      (h+1 : ℕ) (h+1 : ℕ) 1 X χ u.val β (j r q u)
  let N (X : NativeUVC3PinnedCoefficients) (r q : ℕ)
      (u : U r q) (χ : Fin q → Bool) (β : Fin u.val.card → Bool × Bool) :=
    nativeUVC3PinnedInputNonlinearShell (r := r) T ht n (h+1) X χ u.val β (j r q u)
  let MU r q := referenceUV_torusSelectedSteinerMass T κ F (U r q)
    (fun u χ β => V C r q u χ β - V P r q u χ β)
  let MN r q := referenceUV_torusSelectedSteinerMass T κ F (U r q)
    (fun u χ β => N C r q u χ β - N P r q u χ β)
  let mass (B : ℕ → ℕ → ℝ≥0∞) := ∑' r, ∑' q, γ^r * (0 : ℝ≥0∞)^q * B r q
  have hU₀ : τ * mass MU ≤ (1/8 : ℝ≥0∞) * E :=
    HU κ R hκ (hκδ.trans (min_le_left _ _)) hR a hak L hL hL₁ hT n h hn d U hU j
  have hN₀ : τ * mass MN ≤ 4 * E :=
    HN κ R hκ (hκδ.trans (min_le_right _ _)) hR hRR a hak L hL hL₁ hT n h hn d U hU j
  have hv (r q : ℕ) (u : U r q) (χ : Fin q → Bool) (β : Fin u.val.card → Bool × Bool)
      (X : NativeUVC3PinnedCoefficients) :
      nativeUVC3PinnedInputShellIncrement (r := r) T ht n h X χ u.val β (j r q u) =
        V X r q u χ β + N X r q u χ β := by
    simp only [nativeUVC3PinnedInputShellIncrement, V, N, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right]
  have hpoint (r q : ℕ) : W r q ≤ MU r q + MN r q := by
    have he (u : U r q) (χ : Fin q → Bool) (β : Fin u.val.card → Bool × Bool) :
        (V C r q u χ β + N C r q u χ β) - (V P r q u χ β + N P r q u χ β) =
          (V C r q u χ β - V P r q u χ β) + (N C r q u χ β - N P r q u χ β) := by abel
    unfold W
    simp_rw [hv, he]
    exact referenceUV_torusSelectedSteinerMass_add_le T κ F (U r q) _ _
  have hsum : mass W ≤ mass MU + mass MN := by
    unfold mass
    simp_rw [← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
      mul_le_mul' le_rfl (hpoint r q)
  change τ * mass W ≤ 5 * E
  calc
    _ ≤ τ * (mass MU + mass MN) := mul_le_mul' le_rfl hsum
    _ = τ * mass MU + τ * mass MN := mul_add ..
    _ ≤ 1 * E + 4 * E := by
      refine add_le_add (hU₀.trans (mul_le_mul' ?_ le_rfl)) hN₀
      exact ENNReal.div_le_of_le_mul (by norm_num)
    _ = _ := by rw [← add_mul]; norm_num

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
