-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedModeGraphs

/-! # Grouping the ordered Wick sum by shapes

The incoming mode assignments are summed inside the complete
vertex shapes and their Wick occurrence choices. This permits a
fixed set of graph indices as the volume and mode sets vary.
The regrouping preserves the ordered exterior word of each term.
See GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The shape and retained-slot indices of the mixed log can be
placed outside the incoming mode assignments. The slots and their
colours only depend on the shapes. Each momentum assignment retains
its signed covariance and exterior coefficients. -/
theorem siteMixedLogCoefficient_diagonal_eq_shapeSum_of_orderedModes {d r : ℕ}
    (covariance : Fin d → ℂ)
    {A : Fin (r+1) → Type*} [∀ i, Fintype (A i)]
    {M : (i : Fin (r+1)) → A i → Type*} [∀ i a, Fintype (M i a)]
    (valence : (i : Fin (r+1)) → A i → ℕ)
    (colour : (i : Fin (r+1)) → (a : A i) → Fin (valence i a) → Bool)
    (weight : (i : Fin (r+1)) → (a : A i) → M i a → ℂ)
    (label : (i : Fin (r+1)) → (a : A i) → M i a → Fin (valence i a) → Fin (2*d))
    (heven : ∀ i a, Even (valence i a))
    (hcolour : ∀ i a m j, genBlack (label i a m j) = colour i a j) :
    siteMixedLogCoefficient (Matrix.diagonal covariance) (fun i =>
      ∑ a, ∑ m, weight i a m • ExteriorAlgebra.ιMulti ℂ (valence i a) (fun j =>
        Pi.single (label i a m j) 1)) =
      ∑ a : (i : Fin (r+1)) → A i,
        let n := ∑ i, valence i (a i)
        let f := orderedModeOccurrenceFamily (fun i => valence i (a i))
        let owner := (finSigmaFinEquiv (n := fun i => valence i (a i))).symm
        let c (j : Fin n) := colour (owner j).1 (a (owner j).1) (owner j).2
        ∑ E : BalancedWickChoice c, ∑ m : (i : Fin (r+1)) → M i (a i),
          let g (j : Fin n) := label (owner j).1 (a (owner j).1) (m (owner j).1) (owner j).2
          (((r+1).factorial : ℂ)⁻¹ * ∏ i, weight i (a i) (m i)) •
            balancedWickGraphPolynomial (Matrix.diagonal covariance) f E
              (genSite ∘ g) (genSite ∘ g) (fun j => Pi.single (g j) 1) := by
  classical
  let I (i : Fin (r+1)) := Σ a : A i, M i a
  let J := Σ a : (i : Fin (r+1)) → A i, (i : Fin (r+1)) → M i (a i)
  let e : ((i : Fin (r+1)) → I i) ≃ J :=
    { toFun := fun u => ⟨fun i => (u i).1,fun i => (u i).2⟩
      invFun := fun u i => ⟨u.1 i,u.2 i⟩
      left_inv := fun u => funext fun i => by
        change (⟨(u i).1,(u i).2⟩ : I i) = u i
        cases u i
        rfl
      right_inv := fun u => by cases u; rfl }
  conv_lhs => simp only [← Fintype.sum_sigma']
  rw [siteMixedLogCoefficient_diagonal_eq_of_orderedModeWords covariance
    (I := I) (fun i p => valence i p.1) (fun i p => weight i p.1 p.2)
    (fun i p => label i p.1 p.2) (fun i p => heven i p.1)]
  let term (s : J) : Algebra d :=
    let a := s.1
    let m := s.2
    let f := orderedModeOccurrenceFamily (fun i => valence i (a i))
    let owner := (finSigmaFinEquiv (n := fun i => valence i (a i))).symm
    let c (j : Fin (∑ i, valence i (a i))) := colour (owner j).1 (a (owner j).1) (owner j).2
    let g (j : Fin (∑ i, valence i (a i))) :=
      label (owner j).1 (a (owner j).1) (m (owner j).1) (owner j).2
    (((r+1).factorial : ℂ)⁻¹ * ∏ i, weight i (a i) (m i)) •
      ∑ E : BalancedWickChoice c, balancedWickGraphPolynomial (Matrix.diagonal covariance) f E
        (genSite ∘ g) (genSite ∘ g) (fun j => Pi.single (g j) 1)
  trans ∑ s : J, term s
  · apply Fintype.sum_equiv e
    intro u
    let owner := (finSigmaFinEquiv (n := fun i => valence i (u i).1)).symm
    let g (j : Fin (∑ i, valence i (u i).1)) :=
      label (owner j).1 (u (owner j).1).1 (u (owner j).1).2 (owner j).2
    let c (j : Fin (∑ i, valence i (u i).1)) :=
      colour (owner j).1 (u (owner j).1).1 (owner j).2
    have hgc : genBlack ∘ g = c := funext fun j => hcolour _ _ _ _
    change (((r+1).factorial : ℂ)⁻¹ * ∏ i, weight i (u i).1 (u i).2) •
        (∑ E : BalancedWickChoice (genBlack ∘ g), balancedWickGraphPolynomial _ _ E
          (genSite ∘ g) (genSite ∘ g) (fun j => Pi.single (g j) 1)) =
      (((r+1).factorial : ℂ)⁻¹ * ∏ i, weight i (u i).1 (u i).2) •
        (∑ E : BalancedWickChoice c, balancedWickGraphPolynomial _ _ E
          (genSite ∘ g) (genSite ∘ g) (fun j => Pi.single (g j) 1))
    rw [hgc]
    rfl
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [term]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]

open Classical in
/-- For a fixed shape and retained-slot choice, the connected pairing
index can itself be moved outside the momentum sum. Each pairing
then carries only one product of diagonal line factors and its
original signs. -/
theorem sum_weighted_balancedWickGraphPolynomial_diagonal_eq_pairingShapes
    {d m r n : ℕ} {A : Type*} [Fintype A]
    {colour : Fin n → Bool} (g : Fin m → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour)
    (b w : A → Fin n → Fin m) (v : A → Fin n → GeneratorSpace d) (weight : A → ℂ) :
    let role := firstTreeChoiceRole colour E.val
    let f := balancedWickFamily a E
    let B x := b x ∘ firstTreeRoleBlackSlot role E.property
    let W x := w x ∘ firstTreeRoleWhiteSlot role E.property
    (∑ x, weight x • balancedWickGraphPolynomial (Matrix.diagonal g) a E (b x) (w x) (v x)) =
      ∑ σ : Equiv.Perm (Fin (firstTreeRoleCount role .fastBlack)),
        if (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤ then
          ∑ x, if ∀ i, B x (σ i) = W x i then
            (weight x * f.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, g (W x i)) •
              ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
                (v x ∘ firstTreeRoleExternalSlot role E.property)
          else 0
        else 0 := by
  intro role f B W
  let Perm := Equiv.Perm (Fin (firstTreeRoleCount role .fastBlack))
  let conn (σ : Perm) :=
    (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤
  let diagonal (x : A) (σ : Perm) :=
    if ∀ i, B x (σ i) = W x i then ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, g (W x i) else 0
  let external (x : A) := ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
    (v x ∘ firstTreeRoleExternalSlot role E.property)
  let term (x : A) (σ : Perm) :=
    (weight x * f.wickSign * (if conn σ then diagonal x σ else 0)) • external x
  calc
    _ = ∑ x, ∑ σ, term x σ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [GMT20Parameters.balancedWickGraphPolynomial_diagonal_lines,
        smul_smul, ← mul_assoc, Finset.mul_sum, Finset.sum_smul]
    _ = ∑ σ, ∑ x, term x σ := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      change (∑ x, term x σ) = if conn σ then _ else 0
      by_cases h : conn σ
      · rw [ite_eq_left h]
        apply Finset.sum_congr rfl
        intro x _
        unfold term diagonal
        rw [ite_eq_left h]
        split_ifs
        · rw [← mul_assoc]
        · rw [mul_zero, zero_smul]
      · simp only [term, h, ite_false, mul_zero, zero_smul, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference.SiteCluster
