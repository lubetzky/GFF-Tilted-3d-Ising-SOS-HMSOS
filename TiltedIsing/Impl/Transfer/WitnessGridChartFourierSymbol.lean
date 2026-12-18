-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartFourierReanchor
import Mathlib.Tactic

/-! # Fourier evaluation of the alternating quotient rows -/

public section
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- On conserving grid words, the exterior average of the position
rows reads as the signed average of the symbols of the permuted words.
The root move is paid by momentum conservation in the quotient gauge. -/
theorem witnessGridFourier_alternatingSymbol
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (K : FiniteVolumeJetRows Γ) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (χ : Fin (n + 2) → AddChar Q[Γ] ℂ)
    (hχ : ∏ i, finiteVolumeBBFCharge (α i) (χ i) = 1) :
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (α i), χ i)
    finiteVolumeJetRowSymbol Γ (fun k => finiteVolumeBBFAlternatingRow Γ τ (K k)) n α q =
      ((n + 2).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign σ : ℂ) * finiteVolumeJetRowSymbol Γ K n (α ∘ σ) (q ∘ σ) := by
  classical
  intro q
  let P := Equiv.Perm (Fin (n + 2))
  let M := Fin (n + 2) → JetMultiIndex
  let X := Fin (n + 1) → Q[Γ]
  let c i := finiteVolumeBBFCharge (α i) (χ i)
  let a (m : M) : Fin (n + 2) → JetLeg := fun i => (α i, m i)
  let G (β : Fin (n + 2) → Fin 4) (x : X) :=
    ∏ j, finiteVolumeBBFLegGauge Γ τ (β j.succ) (x j)
  let C (x : X) := ∏ j, c j.succ (x j)
  let W (m : M) := jetWordMultiplier α m q
  let R (σ : P) := finiteVolumeBBFReanchorPermutation (X := Q[Γ]) σ
  let D (σ : P) (m : M) (x : X) :=
    K n (a m ∘ σ) (R σ x) * G (α ∘ σ) (R σ x) * C x * W m
  let f : ℂ := ((n + 2).factorial : ℂ)⁻¹
  have hG (x : X) : G α x ≠ 0 := by
    have hn : ‖G α x‖ = 1 := by
      simp only [G, norm_prod, finiteVolumeBBFLegGauge_norm Γ τ hτ, Finset.prod_const_one]
    exact fun he => by rw [he, norm_zero] at hn; exact zero_ne_one hn
  have hproj (m : M) (x : X) :
      finiteVolumeBBFAlternatingRow Γ τ (K n) (a m) x * G α x * C x * W m =
        ∑ σ : P, f * ((Equiv.Perm.sign σ : ℂ) * D σ m x) := by
    change (f * ∑ σ : P, (Equiv.Perm.sign σ : ℂ) * (G α x)⁻¹ *
      (G (α ∘ σ) (R σ x) * K n (a m ∘ σ) (R σ x))) * G α x * C x * W m = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [D]
    calc
      _ = f * ((Equiv.Perm.sign σ : ℂ) * (((G α x)⁻¹ * G α x) *
          (K n (a m ∘ σ) (R σ x) * G (α ∘ σ) (R σ x) * C x * W m))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (hG x), one_mul]
  have hperm (σ : P) :
      (∑ m : M, ∑ x : X, D σ m x) = finiteVolumeJetRowSymbol Γ K n (α ∘ σ) (q ∘ σ) := by
    change _ = finiteVolumeJetRowSymbol Γ K n (α ∘ σ)
      (fun i => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor ((α ∘ σ) i), (χ ∘ σ) i))
    rw [finiteVolumeJetRowSymbol_eq_gauged Γ τ hτ K n (α ∘ σ) (χ ∘ σ)]
    simp only [Finset.sum_mul]
    let E : M ≃ M :=
      ⟨fun m => m ∘ σ, fun m => m ∘ σ.symm,
        fun m => funext (fun i => congrArg m (σ.apply_symm_apply i)),
        fun m => funext (fun i => congrArg m (σ.symm_apply_apply i))⟩
    have hE (m : M) : E m = m ∘ σ := rfl
    conv_rhs => rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro m _
    conv_rhs => rw [← (R σ).sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    have hw : jetWordMultiplier (α ∘ σ) (E m) (q ∘ σ) = W m := by
      rw [hE]
      exact Equiv.prod_comp σ (fun i => jetLegMultiplier (α i) (m i) (q i))
    have htest : (∏ j : Fin (n + 1),
        finiteVolumeBBFCharge ((α ∘ σ) j.succ) ((χ ∘ σ) j.succ) (R σ x j)) = C x :=
      witnessGridFourier_reanchor c hχ σ x
    change D σ m x =
      K n (fun i => ((α ∘ σ) i, E m i)) (R σ x) * G (α ∘ σ) (R σ x) *
        (∏ j : Fin (n + 1), finiteVolumeBBFCharge ((α ∘ σ) j.succ) ((χ ∘ σ) j.succ) (R σ x j)) *
        jetWordMultiplier (α ∘ σ) (E m) (q ∘ σ)
    rw [hw, htest, hE] <;> rfl
  rw [finiteVolumeJetRowSymbol_eq_gauged Γ τ hτ _ n α χ]
  simp only [Finset.sum_mul]
  change (∑ m : M, ∑ x : X, finiteVolumeBBFAlternatingRow Γ τ (K n) (a m) x *
      G α x * C x * W m) = _
  simp only [hproj]
  have hx (m : M) : (∑ x : X, ∑ σ : P, f * ((Equiv.Perm.sign σ : ℂ) * D σ m x)) =
      ∑ σ : P, ∑ x : X, f * ((Equiv.Perm.sign σ : ℂ) * D σ m x) := Finset.sum_comm
  simp_rw [hx]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [← Finset.mul_sum, hperm σ]
  rfl

end TiltedIsing.Impl.Transfer
