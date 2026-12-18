-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputResidualBlock
public import TiltedIsing.Impl.RG.WardFixedPlaneRawUnwrappedInputMass
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedEndpointAssembly
import TiltedIsing.Impl.RG.ReferencePlanarSinglePlacementCount
import TiltedIsing.Impl.RG.ReferencePlanarWeightedSingleBlock
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights

/-! # Retained degree and color count for the source-free residual -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

private theorem residualPlacement_sum_colors
    {b l : ℕ} (root : Fin b) (G : Fin b → ℕ) (Γ : ℝ) (hΓ : 0 ≤ Γ) (η : ℝ≥0∞)
    (W : (∀ i, Fin (G i) → Bool × Bool) → ℝ≥0∞) :
    (∑ α : Fin l → Bool × Bool, ∑ β, ∑ κ,
      if ¬ ∀ i j, (κ i j).isSome then referenceUV_torusPlacementHistoryBudget G Γ η (W β) α β κ else 0) ≤
      (l.factorial : ℝ≥0∞) * (∑ β, W β) *
      (if b = 1 then
        (G root).choose l * (if 2 ≤ G root-l then ENNReal.ofReal ((Real.sqrt Γ)^(G root-l)) else 0)
      else referenceUV_torusRetainedSubsetBudget G l Γ η) := by
  classical
  by_cases hb : b = 1
  · rw [ite_eq_left hb]
    exact referencePlanar_p115_singlePlacementBudget_sum_colors_of_card_eq_one hb G root Γ hΓ η W
  rw [ite_eq_right hb]
  refine le_trans ?_ (referenceUV_torusPlacementHistoryBudget_sum_colors G Γ η W)
  exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun κ _ => by
    split <;> simp

/-- With no source slots the first-slot projection gives precisely the
positive even degree term of the source-free plane mass. -/
theorem unwrappedPlaneInputMass_eq_of_noSources
    (a : ℝ) (top : NativeUVC3TopDilation) (M h : ℕ) (δ A : ℝ)
    {r q l : ℕ} (hr : 0 < r) (hq : q = 0) (hl : 2 ≤ l ∧ Even l)
    (χ : Fin q → Bool) (hp : 0 < l+q) :
    unwrappedPlaneInputMass a top M h δ A r l =
      ENNReal.ofReal (A^l) * ∑ β : Fin l → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight δ x ∂
          (nativeUVC3TopPlaneCoefficient (r := r) top a h M χ β (finSumFinEquiv.symm ⟨0,hp⟩)).variation := by
  subst q
  have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
  simp only [hχ, unwrappedPlaneInputMass, dite_eq_left hl, ite_eq_left hr, referencePlanar_firstSlot_eq l hl.1]

set_option backward.isDefEq.respectTransparency false in
/-- Sum the colors and retained degrees of a residual block against its
two fugacities. The unary coefficient keeps the two-contraction reserve. -/
theorem nativeUVC3PlanarResidualBlockBudget_weighted_le
    {r k d : ℕ} (a : ℝ) (top : NativeUVC3TopDilation) (M h : ℕ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+0)) k))
    (layout : ReferenceUVIncomingBlockEnumeration (r := r) (q := 0) S) (hS : S.Nonempty)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn Finset.card (↑U : Set (Finset (Fin (2*d)))))
    (δ Γ μ f A : ℝ) (E : ℝ≥0∞) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) (hf : 0 ≤ f) (hA : 0 < A)
    (hres : f + 4 * Real.sqrt Γ ≤ A) (hres₁ : f/A + Real.sqrt Γ/A ≤ 4/5) :
    let b := S.card
    let c := if b = 1 then 25 * (Real.sqrt Γ/A)^2
      else ((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)
    (∑ u ∈ U, ENNReal.ofReal (f^u.card) * ∑ α,
      nativeUVC3PlanarResidualBlockBudget a top M h S layout u α δ Γ (ENNReal.ofReal μ) E) ≤
      ENNReal.ofReal c * (E *
        (ENNReal.ofReal ((∏ i : S, ((layout.couplingOrder i).factorial : ℝ) *
          ((layout.sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ) * ((0 : ℕ).factorial : ℝ))) *
          ∏ i : S, unwrappedPlaneInputMass a top M (h+1) δ A (layout.couplingOrder i) i.val.2.val)) := by
  classical
  intro b c
  let t := Fintype.card S
  have htb : t = b := Fintype.card_coe S
  let ι : Fin t ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin t) := layout.couplingOrder (ι i)
  let Q (i : Fin t) := layout.sourceOrder (ι i)
  let G (i : Fin t) := (ι i).val.2.val
  let root : Fin t := ι.symm ⟨hS.choose, hS.choose_spec⟩
  let P₀ := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * ((0 : ℕ).factorial : ℝ))
  have hP₀ : 0 ≤ P₀ := by unfold P₀; positivity
  have hQ (i : Fin t) : Q i = 0 := by
    by_contra h
    exact Fin.elim0 (layout.sourceLabels (ι i) ⟨0, Nat.pos_of_ne_zero h⟩)
  by_cases hocc : ∀ i, 0 < G i + Q i ∧ Even (G i)
  swap
  · dsimp only [G, Q, ι, t] at hocc
    simp only [nativeUVC3PlanarResidualBlockBudget, dite_eq_right hocc,
      Finset.sum_const_zero, mul_zero, zero_le]
  have hG (i : Fin t) : 2 ≤ G i ∧ Even (G i) := by
    have ⟨hp, he⟩ := hocc i
    rw [hQ i, Nat.add_zero] at hp
    exact ⟨by obtain ⟨v,hv⟩ := he; omega, he⟩
  let j₀ (i : Fin t) : Fin (G i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
  let βMass (i : Fin t) (β : Fin (G i) → Bool × Bool) :=
    ∫⁻ x, referencePlanar_steinerWeight δ x ∂
      (nativeUVC3TopPlaneCoefficient (r := R i) top a (h+1) M
        (Fin.elim0 ∘ layout.sourceLabels (ι i)) β (j₀ i)).variation
  let W (β : ∀ i, Fin (G i) → Bool × Bool) := E * ∏ i, βMass i (β i)
  let D (l : ℕ) := if t = 1 then
      (G root).choose l * (if 2 ≤ G root-l then ENNReal.ofReal ((Real.sqrt Γ)^(G root-l)) else 0)
    else referenceUV_torusRetainedSubsetBudget G l Γ (ENNReal.ofReal μ)
  let Z := ENNReal.ofReal P₀ * ∑ β, W β
  have hcolor (u : Finset (Fin (2*d))) :
      (∑ α, nativeUVC3PlanarResidualBlockBudget a top M h S layout u α δ Γ (ENNReal.ofReal μ) E) ≤
        Z * D u.card := by
    have hform (α : Fin u.card → Bool × Bool) :
        nativeUVC3PlanarResidualBlockBudget a top M h S layout u α δ Γ (ENNReal.ofReal μ) E =
          ENNReal.ofReal (P₀ / u.card.factorial) * ∑ β, ∑ κ,
            if ¬ ∀ i l, (κ i l).isSome then
              referenceUV_torusPlacementHistoryBudget G Γ (ENNReal.ofReal μ) (W β) α β κ else 0 := by
      unfold nativeUVC3PlanarResidualBlockBudget
      dsimp only
      have ho := hocc
      dsimp only [G, Q, ι, t] at ho
      rw [dite_eq_left ho]
      unfold P₀
      rw [div_div]
    simp_rw [hform, ← Finset.mul_sum]
    refine (mul_le_mul' le_rfl (residualPlacement_sum_colors root G Γ (zero_le_one.trans hΓ)
      (ENNReal.ofReal μ) W)).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ P₀ (by positivity)]
  have hdegree :
      (∑ u ∈ U, ENNReal.ofReal (f^u.card) * (Z * D u.card)) ≤
        ENNReal.ofReal c * (Z * ENNReal.ofReal (A^(∑ i, G i))) := by
    by_cases ht : t = 1
    · have hb : b = 1 := htb.symm.trans ht
      have hs : (∑ i, G i) = G root := by
        have hsub : ∀ i : Fin t, i = root := fun i => Fin.ext (by have := i.isLt; have := root.isLt; omega)
        exact Finset.sum_eq_single_of_mem root (Finset.mem_univ _) (fun i _ hi => (hi (hsub i)).elim)
      let H (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :=
        if α = (fun _ => (false,false)) then Z * D u.card else 0
      have hH (u : Finset (Fin (2*d))) : (∑ α, H u α) = Z * D u.card := by
        unfold H
        rw [Finset.sum_eq_single_of_mem (fun _ => (false,false)) (Finset.mem_univ _)]
        · rw [ite_eq_left rfl]
        · intro i _ hi
          rw [ite_eq_right hi]
      have Hbound := referencePlanar_p115_weightedSingleBlockBudget_le_of_colorBound (G root) U hU f Γ A hf hA hres₁
        Z H (fun u => by rw [hH]; simp only [D, ite_eq_left ht, le_refl])
      simp only [hH] at Hbound
      rw [hs, show c = 25 * (Real.sqrt Γ/A)^2 by simp only [c, ite_eq_left hb], mul_comm Z]
      exact Hbound
    · have hsize : 2 ≤ t := by
        have := root.isLt
        omega
      have hb : b ≠ 1 := fun h => ht (htb.trans h)
      have hR := referenceUV_torusRetainedSubsetBudget_sum_degree_le_sharp hsize G
        (U.image Finset.card) Γ μ f A hΓ hμ hf hres
      rw [Finset.sum_image hU] at hR
      let c₀ := ((t-2).factorial : ℝ) / (4 : ℝ)^t * (μ/Γ)^(t-1)
      have hc : c = c₀ := by simp only [c, c₀, hb, ite_false, htb]
      calc
        _ = Z * ∑ u ∈ U, ENNReal.ofReal (f^u.card) *
            referenceUV_torusRetainedSubsetBudget G u.card Γ (ENNReal.ofReal μ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          simp only [D, ite_eq_right ht]
          ac_rfl
        _ ≤ Z * ENNReal.ofReal (c₀ * A^(∑ i, G i)) := mul_le_mul' le_rfl hR
        _ = _ := by
          rw [hc, ENNReal.ofReal_mul (by unfold c₀; positivity)]
          ac_rfl
  refine ((Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hcolor u)).trans hdegree).trans_eq ?_
  have hpoint (i : Fin t) :
      ENNReal.ofReal (A^(G i)) * ∑ β, βMass i β =
        unwrappedPlaneInputMass a top M (h+1) δ A (R i) (G i) := by
    have hi := layout.occupied (ι i)
    change 0 < R i + Q i at hi
    rw [hQ i, Nat.add_zero] at hi
    exact (unwrappedPlaneInputMass_eq_of_noSources a top M (h+1) δ A hi (hQ i) (hG i) _ _).symm
  have hP : P₀ = (∏ i : S, ((layout.couplingOrder i).factorial : ℝ) *
      ((layout.sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ) * ((0 : ℕ).factorial : ℝ)) := by
    unfold P₀
    rw [Equiv.prod_comp ι (fun i => ((layout.couplingOrder i).factorial : ℝ) *
      ((layout.sourceOrder i).factorial : ℝ))]
  congr 1
  unfold Z W
  rw [← Finset.mul_sum, ← Fintype.prod_sum βMass, hP]
  rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  rw [show (ENNReal.ofReal _ * (E * _) * _) = E * (ENNReal.ofReal ((∏ i : S,
    ((layout.couplingOrder i).factorial : ℝ) * ((layout.sourceOrder i).factorial : ℝ)) /
      ((r.factorial : ℝ) * ((0 : ℕ).factorial : ℝ))) *
      ((∏ i : Fin t, ENNReal.ofReal (A^(G i))) * ∏ i : Fin t, ∑ β, βMass i β)) by ac_rfl]
  rw [← Finset.prod_mul_distrib]
  simp_rw [hpoint]
  rw [Equiv.prod_comp ι (fun i => unwrappedPlaneInputMass a top M (h+1) δ A
    (layout.couplingOrder i) i.val.2.val)]

end TiltedIsing.Impl.Reference
