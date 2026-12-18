-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartFourierSymbol
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import Mathlib.Tactic

/-! # Exterior projection leaves the shifted-grid polynomial unchanged -/

public section
namespace TiltedIsing.Impl.Transfer
open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem exterior_sum_alternating {M : Type*} [Fintype M] {d n : ℕ}
    (ψ : M → GeneratorSpace d) (f : (Fin n → M) → ℂ) :
    (∑ a : Fin n → M, (((n.factorial : ℂ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * f (a ∘ σ)) •
        ExteriorAlgebra.ιMulti ℂ n (ψ ∘ a)) =
      ∑ a : Fin n → M, f a • ExteriorAlgebra.ιMulti ℂ n (ψ ∘ a) := by
  classical
  let P := Equiv.Perm (Fin n)
  let W (a : Fin n → M) := ExteriorAlgebra.ιMulti ℂ n (ψ ∘ a)
  let c := (n.factorial : ℂ)⁻¹
  change (∑ a : Fin n → M, (c * ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * f (a ∘ σ)) • W a) = _
  simp only [mul_smul, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hσ (σ : P) :
      (∑ a : Fin n → M, (Equiv.Perm.sign σ : ℂ) • f (a ∘ σ) • W a) =
        ∑ a : Fin n → M, f a • W a := by
    let E : (Fin n → M) ≃ (Fin n → M) :=
      ⟨fun a => a ∘ σ, fun a => a ∘ σ.symm,
        fun a => funext (fun i => congrArg a (σ.apply_symm_apply i)),
        fun a => funext (fun i => congrArg a (σ.symm_apply_apply i))⟩
    have hE (a : Fin n → M) : E a = a ∘ σ := rfl
    conv_rhs => rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    rw [hE, smul_comm (Equiv.Perm.sign σ : ℂ)]
    apply congrArg (f (a ∘ σ) • ·)
    have h := (ExteriorAlgebra.ιMulti ℂ n (M := GeneratorSpace d)).map_perm (ψ ∘ a) σ
    simpa only [W, Function.comp_assoc, Units.smul_def, Int.cast_smul_eq_zsmul] using h.symm
  have hsum (σ : P) :
      (∑ a : Fin n → M, c • (Equiv.Perm.sign σ : ℂ) • f (a ∘ σ) • W a) =
        c • ∑ a : Fin n → M, f a • W a := by
    rw [← Finset.smul_sum, hσ]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  change ((n.factorial : ℂ) * (n.factorial : ℂ)⁻¹) • _ = _
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_inv_cancel₀ hn, one_smul]

private theorem balanced_perm {n : ℕ} (α : Fin n → Fin 4) (σ : Equiv.Perm (Fin n)) :
    InfraredBalancedLabels (α ∘ σ) ↔ InfraredBalancedLabels α := by
  classical
  have h (i : ℕ) :
      (Finset.univ.filter fun j => ((α ∘ σ) j).val % 2 = i).card =
        (Finset.univ.filter fun j => (α j).val % 2 = i).card := by
    apply Finset.card_bij' (fun j _ => σ j) (fun j _ => σ.symm j)
    · intro j hj
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hj
    · intro j hj
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply] using hj
    · exact fun j _ => σ.symm_apply_apply j
    · exact fun j _ => σ.apply_symm_apply j
  unfold InfraredBalancedLabels
  rw [h, h]

private theorem alternatingSymbol_zero_of_unbalanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (K : FiniteVolumeJetRows Γ) (n : ℕ)
    (hK : ∀ a : Fin (n + 2) → JetLeg, ¬InfraredBalancedLabels (fun i => (a i).1) →
      ∀ x, K n a x = 0)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hα : ¬InfraredBalancedLabels α) :
    finiteVolumeJetRowSymbol Γ (fun k => finiteVolumeBBFAlternatingRow Γ τ (K k)) n α q = 0 := by
  have h (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
      finiteVolumeBBFAlternatingRow Γ τ (K n) (fun i => (α i, m i)) x = 0 := by
    unfold finiteVolumeBBFAlternatingRow
    have hz (σ : Equiv.Perm (Fin (n + 2))) (y : Fin (n + 1) → Q[Γ]) :
        K n ((fun i => (α i, m i)) ∘ σ) y = 0 :=
      hK _ (fun hb => hα ((balanced_perm α σ).mp hb)) y
    simp only [hz, mul_zero, Finset.sum_const_zero]
  simp only [finiteVolumeJetRowSymbol, h, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- A balanced grid chart and its exterior projection represent the
same finite polynomial on the actual shifted modes. -/
theorem witnessGridChartAlternating_polynomial_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ)
    (hU : ∀ n (a : Fin (n + 2) → JetLeg), ¬InfraredBalancedLabels (fun i => (a i).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s U n a x = 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w x, ‖τ w x‖ = 1,
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
        (witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs U) =
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U := by
  classical
  intro τ hτ
  unfold finiteVolumeBBFGridChartPolynomial
  rw [witnessGridChartAlternating_decode]
  unfold finiteVolumeJetRowPolynomial
  apply Finset.sum_congr rfl
  intro n _
  let M := Fin 4 × AddChar Q[Γ] ℂ
  let ψ (b : M) := finiteVolumeBBFGridField Γ grid b.1 b.2
  let K := finiteVolumeJetChartDecode Γ κ ρ s U
  let w := (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ)
  let f (a : Fin (n + 2) → M) :=
    let α := Prod.fst ∘ a
    let q := fun j => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α j), (a j).2)
    if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i) then
      w * finiteVolumeJetRowSymbol Γ K n α q else 0
  have hf (a : Fin (n + 2) → M) :
      let α := Prod.fst ∘ a
      let q := fun j => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α j), (a j).2)
      (if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i) then
        w * finiteVolumeJetRowSymbol Γ (fun k => finiteVolumeBBFAlternatingRow Γ τ (K k))
          n α q else 0) =
      ((n + 2).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℂ) * f (a ∘ σ) := by
    intro α q
    have hm (σ : Equiv.Perm (Fin (n + 2))) :
        (∑ i, infraredPhysicalMomenta p (α ∘ σ) (q ∘ σ) i) =
          ∑ i, infraredPhysicalMomenta p α q i :=
      Equiv.sum_comp σ (infraredPhysicalMomenta p α q)
    have hf (σ : Equiv.Perm (Fin (n + 2))) : f (a ∘ σ) =
        if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i) then
          w * finiteVolumeJetRowSymbol Γ K n (α ∘ σ) (q ∘ σ) else 0 := by
      dsimp only [f, Function.comp_apply]
      exact congrArg (fun t => if InfraredReciprocalMomentum t then
        w * finiteVolumeJetRowSymbol Γ K n (α ∘ σ) (q ∘ σ) else 0) (hm σ)
    simp_rw [hf]
    split_ifs with hp
    · by_cases hb : InfraredBalancedLabels α
      · have hc : (∏ i, finiteVolumeBBFCharge (α i) (a i).2) = 1 :=
          (finiteVolumeBBFGrid_product_eq_one_iff Γ p θ hθ α (fun j => (a j).2) hb).mpr hp
        rw [witnessGridFourier_alternatingSymbol Γ τ hτ K n α (fun j => (a j).2) hc,
          mul_left_comm w, Finset.mul_sum]
        apply congrArg (((n + 2).factorial : ℂ)⁻¹ * ·)
        apply Finset.sum_congr rfl
        intro σ _
        ring
      · rw [alternatingSymbol_zero_of_unbalanced Γ τ K n (hU n) α q hb, mul_zero]
        have hz (σ : Equiv.Perm (Fin (n + 2))) :
            finiteVolumeJetRowSymbol Γ K n (α ∘ σ) (q ∘ σ) = 0 := by
          unfold finiteVolumeJetRowSymbol
          have hv (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
              K n (fun i => ((α ∘ σ) i, m i)) x = 0 :=
            hU _ _ (fun h => hb ((balanced_perm α σ).mp h)) x
          simp only [hv, zero_mul, tsum_zero, Finset.sum_const_zero]
        simp only [hz, mul_zero, Finset.sum_const_zero]
    · simp only [mul_zero, Finset.sum_const_zero]
  have hsmul (prop : Prop) [Decidable prop] (v : ℂ) (X : Algebra d) :
      (if prop then v else 0) • X = if prop then v • X else 0 := by
    split_ifs <;> simp only [zero_smul]
  calc
    _ = ∑ a : Fin (n + 2) → M, (((n + 2).factorial : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign σ : ℂ) * f (a ∘ σ)) •
        ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a) := by
      apply Finset.sum_congr rfl
      intro a _
      let α := Prod.fst ∘ a
      let q := fun j => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α j), (a j).2)
      let cond := InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i)
      let X := ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a)
      let v := w * finiteVolumeJetRowSymbol Γ
        (fun k => finiteVolumeBBFAlternatingRow Γ τ (K k)) n α q
      change (if cond then v • X else 0) = _ • X
      rw [← hsmul cond v X]
      exact congrArg (fun t : ℂ => t • X) (hf a)
    _ = ∑ a : Fin (n + 2) → M, f a • ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a) :=
      exterior_sum_alternating ψ f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      let α := Prod.fst ∘ a
      let q := fun j => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α j), (a j).2)
      let cond := InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i)
      let X := ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a)
      let v := w * finiteVolumeJetRowSymbol Γ K n α q
      change (if cond then v else 0) • X = if cond then v • X else 0
      exact hsmul cond v X

end TiltedIsing.Impl.Transfer
