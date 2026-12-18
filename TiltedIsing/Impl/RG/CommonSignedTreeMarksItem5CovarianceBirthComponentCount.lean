-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthMassSlices

/-! # Sum covariance births over the finite component choices -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Sum all component tuples while allowing the label array to depend
on the complete tuple. The number of choices is charged once per child.
The smallness condition therefore uses a fixed multiplier, independent
of the source order and the arity. -/
theorem item5_covarianceBirth_countedSeries_of_componentSlices
    {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : SourceWord) (s c₁ δ : ℝ) (G Q d : ENNReal),
      0 < s → 0 ≤ c₁ → 0 ≤ δ → δ ≤ 1 → c₁ / cΓ * δ ≤ 1 → G < ⊤ → Q < ⊤ →
      ∀ (B : (r : ℕ) → (Fin e.length → Fin (r + 2)) → Fin (r + 2) →
          (Fin (r + 2) → Item5InputComponent) →
          (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal),
      (∀ r owner p c i,
        (Item5InputComponent.all.card : ENNReal) * (∑' n, ∑ l, B r owner p c i n l) ≤
          (if i = p then Q else if (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
            G ^ (subword e owner i).length) →
      let a := 1 / Real.sqrt (2 * (95 / 96 : ℝ))
      let θ := Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)
      let lam := c₁ / cΓ
      let alloc {r : ℕ} (owner : Fin e.length → Fin (r + 2)) :=
        ENNReal.ofReal (((2 : ℝ) ^ e.length)⁻¹ *
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)))
      (∑' r : ℕ, ∑ p : Fin (r + 2), ∑ owner : Fin e.length → Fin (r + 2),
        ∑' c : Fin (r + 2) → Item5InputComponent,
          ∑' W : JetKernelOneStepColorDatum (r + 2), if r + 1 ≤ W.pairs then
            d * (alloc owner * (ENNReal.ofReal
              (((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight W a θ lam) *
                ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
                  B r owner p c i (W.degree i) l else 0))
            else 0) ≤
        Q * d * (G ^ e.length *
          (ENNReal.ofReal (C * (max 1 lam) ^ e.length) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 1) * (1 / 2 : ℝ) ^ r))) := by
  obtain ⟨C, hC, hcount⟩ := item5_covarianceBirth_countedSeries_of_massSlices hb hΓ hdegree
  refine ⟨C, hC, ?_⟩
  intro e s c₁ δ G Q d hs h₁ hδ hδ₁ hsmall hG hQ B hB a θ lam alloc
  let componentFintype : Fintype Item5InputComponent :=
    ⟨Item5InputComponent.all, fun c => by cases c <;> simp [Item5InputComponent.all]⟩
  let K : ENNReal := Item5InputComponent.all.card
  let term (r : ℕ) (owner : Fin e.length → Fin (r + 2))
      (S : (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
      (W : JetKernelOneStepColorDatum (r + 2)) :=
    if r + 1 ≤ W.pairs then d * (alloc owner * (ENNReal.ofReal
      (((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight W a θ lam) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then S i (W.degree i) l else 0))
    else 0
  have hmax (r : ℕ) (owner : Fin e.length → Fin (r + 2)) (p : Fin (r + 2)) :
      ∃ c₀, ∀ c, (∑' W, term r owner (B r owner p c) W) ≤
        (∑' W, term r owner (B r owner p c₀) W) := by
    let f c := ∑' W, term r owner (B r owner p c) W
    have hn : (Finset.univ : Finset (Fin (r + 2) → Item5InputComponent)).Nonempty :=
      ⟨fun _ => .regular, Finset.mem_univ _⟩
    obtain ⟨c₀, _, hc⟩ := Finset.exists_max_image Finset.univ f hn
    exact ⟨c₀, fun c => hc c (Finset.mem_univ c)⟩
  choose C₀ hC₀ using hmax
  let E r owner p i n l := K * B r owner p (C₀ r owner p) i n l
  have hE r owner p i :
      (∑' n, ∑ l, E r owner p i n l) ≤
        (if i = p then Q else if (subword e owner i).length = 0 then ENNReal.ofReal δ else 1) *
          G ^ (subword e owner i).length := by
    simp only [E, ← Finset.mul_sum, ENNReal.tsum_mul_left]
    exact hB r owner p (C₀ r owner p) i
  refine le_trans ?_ (hcount e s c₁ δ G Q d hs h₁ hδ hδ₁ hsmall hG hQ E hE)
  apply ENNReal.tsum_le_tsum
  intro r
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro owner _
  change (∑' c, ∑' W, term r owner (B r owner p c) W) ≤ ∑' W, term r owner (E r owner p) W
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin (r + 2) → Item5InputComponent, ∑' W, term r owner (B r owner p (C₀ r owner p)) W :=
      Finset.sum_le_sum fun c _ => hC₀ r owner p c
    _ = K ^ (r + 2) * ∑' W, term r owner (B r owner p (C₀ r owner p)) W := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow]
      rfl
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro W
      by_cases hp : r + 1 ≤ W.pairs
      · have hmask (i : Fin (r + 2)) (l : Fin (W.degree i + 2) → JetLeg) :
            (if jetKernelOneStepWordColorMask (W.color i) l then E r owner p i (W.degree i) l else 0) =
            K * (if jetKernelOneStepWordColorMask (W.color i) l then
              B r owner p (C₀ r owner p) i (W.degree i) l else 0) := by
          rw [mul_ite, mul_zero]
        simp only [term, hp, ite_true, hmask, ← Finset.mul_sum,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ac_rfl
      · simp only [term, hp, ite_false, mul_zero]

end TiltedIsing.Impl.RG.Packet3
