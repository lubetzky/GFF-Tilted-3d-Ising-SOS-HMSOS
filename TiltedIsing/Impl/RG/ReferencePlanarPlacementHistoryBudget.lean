-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActivePlacementBudget
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockCount
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Putting the finite-size placement error in the shell history budget -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- One marked edge among the (b-1) tree edges can be charged to
the common edge mass with one additional finite-size multiplier. -/
private theorem markedEdge_sum_le {b : ℕ} (root : Fin b)
    (a a' e D η : ℝ≥0∞) (ha : a ≤ η) (ha' : a' ≤ η) (he : e ≤ D) :
    (∑ l : {i : Fin b // i ≠ root}, ∏ i : {i : Fin b // i ≠ root},
      if i = l then a' * e else a) ≤ (↑(b-1) : ℝ≥0∞) * (η^(b-1) * D) := by
  classical
  have hcard : Fintype.card {i : Fin b // i ≠ root} = b-1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  calc
    _ ≤ ∑ l : {i : Fin b // i ≠ root}, ∏ i : {i : Fin b // i ≠ root},
        η * (if i = l then D else 1) := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.prod_le_prod
      intro i _
      split_ifs
      · exact mul_le_mul' ha' he
      · simpa only [mul_one] using ha
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul]

/-- The inverse placement reserve is absorbed in the Gram constant.
The three history errors share the same edge and determinant powers
as the mixed defect. The marked input is the actual difference of
the two incoming measures on the quotient. -/
theorem referencePlanar_p115_activePlacementBudget_le_history
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {b d f : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (N : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ)
    (σw : ℝ) [Fact (0 < σw * L)] (δ : ℝ)
    (R F Q : Fin b → ℕ) [∀ i, Nonempty (Fin (R i + Q i))]
    (χ' : ∀ i, Fin (Q i) → Bool) (j₀ : ∀ i, Fin (F i) ⊕ Fin (Q i))
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin f))
    (u : Finset (Fin (2*d))) (E : Fin f → GeneratorSpace d)
    (hE : ∃ g : Fin f → Fin (2*d), E = (Pi.basisFun ℂ (Fin (2*d))) ∘ g)
    (hk : referenceUV_hasUniquePlacementLabels κ)
    (α : Fin f → Bool × Bool)
    (ha : ∀ i, α i = β (referenceUV_placedSlotEquiv κ hk i).1
      (referenceUV_placedSlotEquiv κ hk i).2.val)
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (root : Fin b) (G J : ℝ) (D : ℝ≥0∞)
    (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hD₁ : ENNReal.ofReal (Real.exp (-c₁ * √((2 : ℝ)^h * L))) ≤ D)
    (hD₂ : ENNReal.ofReal (Real.exp (-c₂ * √(σw * (L/4)))) ≤ D)
    (hD₃ : ENNReal.ofReal (Real.exp (-c₃ * √((2 : ℝ)^h * (L/2)))) ≤ D) :
    let μ (i : Fin b) := referencePlanar_widthCoefficient (r := R i) w (χ' i) (β i) h N (j₀ i)
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let T (i : Fin b) := referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h N (j₀ i)
    let mix (i k : Fin b) := if k = i then T k - W k else if k < i then T k else W k
    let mass := ∏ i, ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun j => σw • x j) ∂(μ i).variation
    let mixMass := ∑ i : Fin b, ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ
      (fun l => σw • x l) ∂(mix i k).variation
    referencePlanar_p115_activePlacementBudget
      C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL N v M h σw δ
      R F Q χ' j₀ β κ E u hc root ≤
      referenceUV_torusPlacementHistoryBudget F ((G * (2 : ℝ)^h)/(4/5))
        (ENNReal.ofReal (J * (2 : ℝ)^(-h)))
        (mixMass + (2 * (↑(b-1) : ℝ≥0∞) + ENNReal.ofReal K₂) * D * mass) α β κ := by
  classical
  intro μ W T mix mass mixMass
  obtain ⟨g, rfl⟩ := hE
  let role := referenceUV_torusPlacedRole β κ
  let m := firstTreeRoleCount role .fastBlack
  let n := firstTreeRoleCount role .external
  let σ := firstTreeBalancedRoleEnum role hc
  let pick := σ.trans (jetKernelOneStepInputEnum F).symm
  let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F) σ
  let e := referenceUV_placedSlotEquiv κ hk
  obtain ⟨p, hp⟩ := referencePlanar_placedHistory_externalOrder β κ hc e
  let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i)
    (κ z.1 z.2).elim 0 ((Pi.basisFun ℂ (Fin (2*d))) ∘ g)
  have hE' : E' = (Pi.basisFun ℂ (Fin (2*d))) ∘ (g ∘ p) := by
    funext i
    have hi : pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩ := hp i
    dsimp only [E']
    rw [hi, referenceUV_placedSlotEquiv_apply κ hk]
    rfl
  let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖
  have hA : A ≤ 1 := by
    dsimp only [A]
    rw [hE']
    exact (firstTreeExternalBasisWord_coord_norm (g ∘ p) u).trans (by split_ifs <;> norm_num)
  let : Nonempty (Fin b) := ⟨root⟩
  let s := (2 : ℝ)^h
  let η := ENNReal.ofReal (J * (2 : ℝ)^(-h))
  let I := {i : Fin b // i ≠ root}
  let k := b-1
  let m₀ := m-k
  let H := ENNReal.ofReal ((G*s)^m₀)
  let ρ := ENNReal.ofReal ((4/5 : ℝ)^m₀)
  have hρ : ρ ≠ 0 := by dsimp [ρ]; positivity
  have hρ' : ρ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpow : ENNReal.ofReal (((G*s)/(4/5))^m₀) * ρ = H := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_cancel₀ _ (by norm_num)]
  have hprod : (∏ _ : I, η) = η^k := by
    simp only [Finset.prod_const, Finset.card_univ]
    congr 1
    dsimp [I,k]
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  have hs : 0 < s := by dsimp [s]; positivity
  have gram (x : ℝ) (hx : 0 ≤ x ∧ x ≤ G) :
      ENNReal.ofReal ((x*s)^m₀ * A) ≤ H := by
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (x*s)^m₀ * 1 := mul_le_mul_of_nonneg_left hA (pow_nonneg (mul_nonneg hx.1 hs.le) _)
      _ ≤ _ := by
        rw [mul_one]
        exact pow_le_pow_left₀ (mul_nonneg hx.1 hs.le)
          (mul_le_mul_of_nonneg_right hx.2 hs.le) _
  have edge (x : ℝ) (hx : x ≤ J) : ENNReal.ofReal (x * (2 : ℝ)^(-h)) ≤ η :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (by positivity))
  let exp₁ := Real.exp (-c₁ * √(s*L))
  let exp₂ := Real.exp (-c₂ * √(σw*(L/4)))
  let exp₃ := Real.exp (-c₃ * √(s*(L/2)))
  let E₁ := ENNReal.ofReal (A * (B*s)^m₀) *
    (∑ l : I, ∏ i : I, if i = l then ENNReal.ofReal (C₁ * (2 : ℝ)^(-h) * exp₁)
      else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h)))
  let E₂ := ENNReal.ofReal A *
    (ENNReal.ofReal ((C₂*s)^m₀ * (K₂ * exp₂)) *
      ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)))
  let E₃ := ENNReal.ofReal ((B₃*s)^m₀ * A) *
    (∑ l : I, ∏ i : I, if i = l then ENNReal.ofReal (C₃ * (2 : ℝ)^(-h) * exp₃)
      else ENNReal.ofReal (C₃ * (2 : ℝ)^(-h)))
  let P := H * η^k
  have hmarked (c d exp : ℝ) (hc : c ≤ J) (hd : d ≤ J) (hexp : 0 ≤ exp)
      (he : ENNReal.ofReal exp ≤ D) :
      (∑ l : I, ∏ i : I, if i = l then ENNReal.ofReal (c * (2 : ℝ)^(-h) * exp)
        else ENNReal.ofReal (d * (2 : ℝ)^(-h))) ≤ (↑k : ℝ≥0∞) * (η^k * D) := by
    simpa only [ENNReal.ofReal_mul' hexp] using
      markedEdge_sum_le root (ENNReal.ofReal (d * (2 : ℝ)^(-h)))
        (ENNReal.ofReal (c * (2 : ℝ)^(-h))) (ENNReal.ofReal exp) D η
        (edge d hd) (edge c hc) he
  have h₁ : E₁ ≤ P * ((↑k : ℝ≥0∞) * D) := by
    unfold E₁ P
    rw [mul_comm A]
    exact (mul_le_mul' (gram B hB) (hmarked C₁ B₁ exp₁ hC₁ hB₁ (Real.exp_nonneg _) hD₁)).trans_eq
      (by ac_rfl)
  have h₂ : E₂ ≤ P * (ENNReal.ofReal K₂ * D) := by
    unfold E₂ P
    rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hC₂.1 hs.le) _),
      ENNReal.ofReal_mul hK₂]
    calc
      _ = ENNReal.ofReal ((C₂*s)^m₀ * A) *
          (ENNReal.ofReal K₂ * ENNReal.ofReal exp₂) *
          ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)) := by
        rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hC₂.1 hs.le) _)]
        ac_rfl
      _ ≤ H * (ENNReal.ofReal K₂ * D) * (∏ _ : I, η) :=
        mul_le_mul' (mul_le_mul' (gram C₂ hC₂) (mul_le_mul' le_rfl hD₂))
          (Finset.prod_le_prod fun _ _ => edge B₂ hB₂)
      _ = _ := by rw [hprod]; ac_rfl
  have h₃ : E₃ ≤ P * ((↑k : ℝ≥0∞) * D) := by
    unfold E₃ P
    exact (mul_le_mul' (gram B₃ hB₃) (hmarked C₃ C₃ exp₃ hC₃ hC₃ (Real.exp_nonneg _) hD₃)).trans_eq
      (by ac_rfl)
  have herr : (E₁ + E₂ + E₃) * mass ≤
      P * ((2 * (↑k : ℝ≥0∞) + ENNReal.ofReal K₂) * D * mass) := by
    refine (mul_le_mul' (add_le_add (add_le_add h₁ h₂) h₃) le_rfl).trans_eq ?_
    rw [two_mul]
    simp only [add_mul, mul_add]
    ac_rfl
  let U (i : Fin b) := ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ
      (fun l => σw • x l) ∂(mix i k).variation
  let C (S : Finset (ForestPair (Fin b))) :=
    compatibleContractionHistories S.toList a.blackVertex a.whiteVertex
  have hmix : (∑ i : Fin b, ∑ S ∈ wickSpanningTrees,
        ∑ _ ∈ C S, (ENNReal.ofReal ((Cmix*s)^(m-S.toList.length) * A) *
          ∏ _ : I, ENNReal.ofReal (Bmix * (2 : ℝ)^(-h))) * U i) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ C S, P * mixMass := by
    calc
      _ ≤ ∑ i : Fin b, ∑ S ∈ wickSpanningTrees, ∑ _ ∈ C S, P * U i := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro S hS
        have hlen : S.toList.length = k := by
          rw [Finset.length_toList]
          have ht := wickSpanningTrees_card hS
          rw [Fintype.card_fin] at ht
          dsimp [k]
          omega
        apply Finset.sum_le_sum
        intro _ _
        rw [hlen]
        exact mul_le_mul' (mul_le_mul' (gram Cmix hCmix) (hprod ▸
          Finset.prod_le_prod fun _ _ => edge Bmix hBmix)) le_rfl
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro _ _
        rw [← Finset.mul_sum]
  unfold referenceUV_torusPlacementHistoryBudget
  simp only [dite_eq_left hk, ite_eq_left ha, dite_eq_left hc]
  apply (ENNReal.div_le_iff_le_mul (Or.inl hρ) (Or.inl hρ')).2
  calc
    _ ≤ (∑ S ∈ wickSpanningTrees, ∑ _ ∈ C S, P * mixMass) +
        ∑ S ∈ wickSpanningTrees, ∑ _ ∈ C S,
          P * ((2 * (↑k : ℝ≥0∞) + ENNReal.ofReal K₂) * D * mass) :=
      add_le_add hmix (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => herr)
    _ = _ := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← mul_add]
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro _ _
      change P * _ = (_ * η^k * ENNReal.ofReal (((G*s)/(4/5))^m₀)) * ρ
      rw [mul_assoc (_ * η^k), hpow]
      unfold P
      ac_rfl

end TiltedIsing.Impl.RG
