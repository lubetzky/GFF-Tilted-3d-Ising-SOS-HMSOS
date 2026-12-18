-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawIncrementInput
public import TiltedIsing.Impl.RG.WardFixedPlaneRawSelectedMass
public import TiltedIsing.Impl.RG.WardFixedPlaneRawShellCarry

/-! # The one-step raw defect from the same-input shell comparison -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

private theorem selectedSourceFree_sum_le (γ : ℝ≥0∞) (V : ℕ → ℕ → ℝ≥0∞) :
    (∑' r, γ^(r+2) * V (r+2) 0) ≤ ∑' r, ∑' q, γ^r * (0 : ℝ≥0∞)^q * V r q := by
  have hz (r : ℕ) : (∑' q, γ^r * (0 : ℝ≥0∞)^q * V r q) = γ^r * V r 0 := by
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one]
    · intro q hq
      simp only [zero_pow hq, mul_zero, zero_mul]
  simp_rw [hz]
  exact ENNReal.tsum_comp_le_tsum_of_injective (fun a b hab => Nat.add_right_cancel hab : Function.Injective (fun r : ℕ => r + 2))
    (fun r => γ^r * V r 0)

set_option backward.isDefEq.respectTransparency false in
/-- On the common native carrier, the arity sum with torus children
recovers the entire signed torus increment. The error budget here is the
selected norm of the same-input shell comparison on the actual plane children. -/
theorem unitStep_le_of_sameInputShell
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∃ R₀ > 0, ∀ κ R : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ R → R ≤ R₀ →
    ∀ (a : ℝ) (hak : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ L → 1 ≤ a*L →
    ∀ (n h : ℕ), h < n → ∀ error : ℝ≥0∞,
      let T := a*L
      let ht := mul_pos (ha hak) hL
      letI : Fact (0 < T) := ⟨ht⟩
      let P := nativeUVC3PinnedWrappedPlaneInputs T a unitTop (h+1) n
      let F := referenceUV_fermionFugacity ε h
      let Y := wrap T (diff (pl a unitTop h n) (pl a unitTop (h+1) n))
      (∀ d : ℕ,
        let S := (Finset.range (d+1)).filter (fun f => 2 ≤ f)
        let U := S.image (referenceUV_exteriorPrefix d)
        ∀ hf : ∀ u : U, 2 ≤ u.val.card,
          referenceUV_uvNormScale h * (∑' r, (ENNReal.ofReal R)^(r+2) *
            referenceUV_torusSelectedSteinerMass T κ F U (q := 0)
              (fun u χ β => nativeUVC3PinnedInputShellIncrement (r := r+2) T ht n h P χ u.val β
                (.inl ⟨0, by have hh := hf u; omega⟩) - Y u.val.card (hf u) β r)) ≤ error) →
      D T a ht (ha hak) κ ε R unitTop n h ≤ 9 * D T a ht (ha hak) κ ε R unitTop n (h+1) + error := by
  obtain ⟨δ, hδ, R₀, hR₀, HC⟩ := unitShellIncrementInput_le_on_compact K hK ha ε he hsmall
  refine ⟨δ, hδ, R₀, hR₀, ?_⟩
  intro κ R hκ hκδ hR hRR a hak L hL hL₁ hT n h hn error T ht P F Y H
  letI : Fact (0 < T) := ⟨ht⟩
  let C := nativeUVC3PinnedTorusInputs T a ht (ha hak) unitTop (h+1) n
  let X := diff (tor T a ht (ha hak) unitTop h n) (tor T a ht (ha hak) unitTop (h+1) n)
  let τ := referenceUV_uvNormScale h
  let E := D T a ht (ha hak) κ ε R unitTop n (h+1)
  let γ := ENNReal.ofReal R
  have hv : Continuous (nativeUVTorusPotential T a ht (ha hak)) := by
    obtain ⟨_, _, _, _, _, _, J⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK ha 0 le_rfl
    exact (J a hak T ht hT).continuous
  have hm : τ * mass T κ F R (diff X Y) ≤ 5 * E + error := by
    apply mass_le_of_exteriorSelections T κ F R hR
    intro d S U hf
    let j (q : ℕ) (u : U) : Fin u.val.card ⊕ Fin q := .inl ⟨0, by have hh := hf u; omega⟩
    have hU : Set.InjOn Finset.card (↑U : Set (Finset (Fin (2*d)))) := by
      intro x hx y hy hxy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
      have hc (k : ℕ) (hk : k ∈ S) : (referenceUV_exteriorPrefix d k).card = k :=
        referenceUV_exteriorPrefix_card (by have hh := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)
      rw [hc f hf, hc g hg] at hxy
      rw [hxy]
    let V (M : NativeUVC3PinnedCoefficients) (r q : ℕ) (u : U)
        (χ : Fin q → Bool) (β : Fin u.val.card → Bool × Bool) :=
      nativeUVC3PinnedInputShellIncrement (r := r) T ht n h M χ u.val β (j q u)
    let MU (r q : ℕ) := referenceUV_torusSelectedSteinerMass T κ F U
      (fun u χ β => V C r q u χ β - V P r q u χ β)
    let MR (r : ℕ) := referenceUV_torusSelectedSteinerMass T κ F U (q := 0)
      (fun u χ β => V P (r+2) 0 u χ β - Y u.val.card (hf u) β r)
    have hc : τ * (∑' r, γ^(r+2) * MU (r+2) 0) ≤ 5 * E :=
      (mul_le_mul' le_rfl (selectedSourceFree_sum_le γ MU)).trans
        (HC κ R hκ hκδ hR hRR a hak L hL hL₁ hT n h hn
          (fun _ _ => d) (fun _ _ => U) (fun _ _ => hU) (fun _ q => j q))
    have hr : τ * (∑' r, γ^(r+2) * MR r) ≤ error := H d hf
    have hrows (r : ℕ) (u : U) (χ : Fin 0 → Bool) (β : Fin u.val.card → Bool × Bool) :
        diff X Y u.val.card (hf u) β r =
          (V C (r+2) 0 u χ β - V P (r+2) 0 u χ β) +
            (V P (r+2) 0 u χ β - Y u.val.card (hf u) β r) := by
      rw [sub_add_sub_cancel]
      have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
      rw [hχ]
      unfold diff X tor
      congr 1
      letI : Nonempty (Fin ((r+2)+0)) := ⟨⟨0, by omega⟩⟩
      exact nativeUVC3TopCoefficient_sub_eq_pinnedInputShellIncrement (r := r+2)
        T a ht (ha hak) hT hv unitTop n h hn Fin.elim0 u.val β (j 0 u)
    have hpoint (r : ℕ) : referenceUV_torusSelectedSteinerMass T κ F U (q := 0)
        (fun u _ β => diff X Y u.val.card (hf u) β r) ≤ MU (r+2) 0 + MR r := by
      let XU (u : U) (χ : Fin 0 → Bool) β := V C (r+2) 0 u χ β - V P (r+2) 0 u χ β
      let XR (u : U) (χ : Fin 0 → Bool) β := V P (r+2) 0 u χ β - Y u.val.card (hf u) β r
      have he : (fun (u : U) (_ : Fin 0 → Bool) β => diff X Y u.val.card (hf u) β r) =
          (fun u χ β => XU u χ β + XR u χ β) := funext fun u => funext fun χ =>
        funext fun β => hrows r u χ β
      rw [he]
      exact referenceUV_torusSelectedSteinerMass_add_le T κ F U XU XR
    let M := fun r => referenceUV_torusSelectedSteinerMass T κ F U (q := 0)
      (fun u _ β => diff X Y u.val.card (hf u) β r)
    change τ * (∑' r, γ^(r+2) * M r) ≤ 5 * E + error
    calc
      _ ≤ τ * (∑' r, γ^(r+2) * (MU (r+2) 0 + MR r)) :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hpoint r))
      _ = τ * (∑' r, γ^(r+2) * MU (r+2) 0) + τ * (∑' r, γ^(r+2) * MR r) := by
        simp only [mul_add, ENNReal.tsum_add]
      _ ≤ _ := add_le_add hc hr
  refine (unitStep_le_carry_add_increment T a ht (ha hak) κ ε R he n h).trans ?_
  change 4 * E + τ * mass T κ F R (diff X Y) ≤ 9 * E + error
  refine (add_le_add le_rfl hm).trans_eq ?_
  rw [← add_assoc, ← add_mul]
  norm_num

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
