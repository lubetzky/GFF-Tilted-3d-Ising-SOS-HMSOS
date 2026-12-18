-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceQuotientProjection
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Data.Fintype.Perm

/-! # The shifted-grid polynomial of the projected quotient chart -/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem referenceReanchoredWedge {X : Type*} [AddCommGroup X] [Fintype X]
    {n d : ℕ} (v : Fin (n + 1) → X → GeneratorSpace d)
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → X) :
    let W (u : Fin (n + 1) → X → GeneratorSpace d) (y : Fin n → X) :=
      ∑ t : X, ExteriorAlgebra.ιMulti ℂ (n + 1) (fun i => u i ((Fin.cons (α := fun _ => X) 0 y) i + t))
    W (v ∘ σ) (finiteVolumeBBFReanchorPermutation σ x) = (σ.sign : ℂ) • W v x := by
  intro W
  let y : Fin (n + 1) → X := Fin.cons 0 x
  let E := Equiv.addRight (y (σ 0))
  have hpos (i : Fin (n + 1)) (t : X) :
      (Fin.cons (α := fun _ => X) 0 (finiteVolumeBBFReanchorPermutation σ x)) i + E t = y (σ i) + t := by
    cases i using Fin.cases
    · change 0 + (t + y (σ 0)) = y (σ 0) + t
      rw [zero_add, add_comm]
    · rename_i j
      change y (σ j.succ) - y (σ 0) + (t + y (σ 0)) = y (σ j.succ) + t
      abel
  let F (t : X) := ExteriorAlgebra.ιMulti ℂ (n + 1) (fun i =>
    (v ∘ σ) i ((Fin.cons (α := fun _ => X) 0 (finiteVolumeBBFReanchorPermutation σ x)) i + t))
  change (∑ t, F t) = _
  rw [← Equiv.sum_comp E F, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [F, hpos, Function.comp_apply]
  let a (i : Fin (n + 1)) := v i (y i + t)
  change (ExteriorAlgebra.ιMulti ℂ (n + 1)) (a ∘ σ) =
    (σ.sign : ℂ) • (ExteriorAlgebra.ιMulti ℂ (n + 1)) a
  rw [Int.cast_smul_eq_zsmul]
  exact (ExteriorAlgebra.ιMulti ℂ (n + 1)).map_perm a σ

private theorem referenceBalancedLabels_comp_perm {n : ℕ} (a : Fin n → Fin 4)
    (σ : Equiv.Perm (Fin n)) :
    InfraredBalancedLabels (a ∘ σ) ↔ InfraredBalancedLabels a := by
  unfold InfraredBalancedLabels
  simp only [Finset.card_filter, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => if (a i).val % 2 = 0 then (1 : ℕ) else 0),
    Equiv.sum_comp σ (fun i => if (a i).val % 2 = 1 then (1 : ℕ) else 0)]

private theorem referenceProjectedSiteRows_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) (n : ℕ)
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) :
    let G (a : Fin (n + 2) → Fin 4) (x : Fin (n + 1) → Q[Γ]) :=
      ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ) (x j)
    let w (a : Fin (n + 2) → Fin 4) (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :=
      ∑ t : Q[Γ], ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i =>
        finiteVolumeBBFSiteField Γ τ ψ (a i) (m i) ((Fin.cons (α := fun _ => Q[Γ]) 0 x) i + t))
    (∑ a, ∑ m, ∑ x,
      (finiteVolumeBBFAlternatingRow Γ τ F (fun i => (a i, m i)) x * G a x) • w a m x) =
      ∑ a, ∑ m, ∑ x, (F (fun i => (a i, m i)) x * G a x) • w a m x := by
  intro G w
  let P := Equiv.Perm (Fin (n + 2))
  let R (σ : P) := finiteVolumeBBFReanchorPermutation (X := Q[Γ]) σ
  let L (a : Fin (n + 2) → Fin 4) (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :=
    F (fun i => (a i, m i)) x * G a x
  let Z a m x := L a m x • w a m x
  let c := ((n + 2).factorial : ℂ)⁻¹
  have hw (σ : P) (a : Fin (n + 2) → Fin 4) (m : Fin (n + 2) → JetMultiIndex)
      (x : Fin (n + 1) → Q[Γ]) :
      w (a ∘ σ) (m ∘ σ) (R σ x) = (σ.sign : ℂ) • w a m x :=
    referenceReanchoredWedge
      (fun i t => finiteVolumeBBFSiteField Γ τ ψ (a i) (m i) t) σ x
  have hc (a : Fin (n + 2) → Fin 4) (m : Fin (n + 2) → JetMultiIndex)
      (x : Fin (n + 1) → Q[Γ]) :
      finiteVolumeBBFAlternatingRow Γ τ F (fun i => (a i, m i)) x * G a x =
        c * ∑ σ : P, (σ.sign : ℂ) * L (a ∘ σ) (m ∘ σ) (R σ x) := by
    have hG : G a x ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact fun h => by
        have hh := finiteVolumeBBFLegGauge_norm Γ τ hτ (a j.succ) (x j)
        rw [h, norm_zero] at hh
        exact zero_ne_one hh
    unfold finiteVolumeBBFAlternatingRow
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    change (σ.sign : ℂ) * (G a x)⁻¹ *
      (G (a ∘ σ) (R σ x) * F (fun i => ((a ∘ σ) i, (m ∘ σ) i)) (R σ x)) * G a x =
        (σ.sign : ℂ) * L (a ∘ σ) (m ∘ σ) (R σ x)
    unfold L
    field_simp [hG]
  have hterm (σ : P) (a : Fin (n + 2) → Fin 4) (m : Fin (n + 2) → JetMultiIndex)
      (x : Fin (n + 1) → Q[Γ]) :
      ((σ.sign : ℂ) * L (a ∘ σ) (m ∘ σ) (R σ x)) • w a m x =
        Z (a ∘ σ) (m ∘ σ) (R σ x) := by
    change _ = L (a ∘ σ) (m ∘ σ) (R σ x) • w (a ∘ σ) (m ∘ σ) (R σ x)
    rw [hw, smul_smul, mul_comm (L (a ∘ σ) (m ∘ σ) (R σ x))]
  have hx (σ : P) (a : Fin (n + 2) → Fin 4) (m : Fin (n + 2) → JetMultiIndex) :
      (∑ x, Z (a ∘ σ) (m ∘ σ) (R σ x)) = ∑ x, Z (a ∘ σ) (m ∘ σ) x :=
    (R σ).sum_comp _
  have hm (σ : P) (a : Fin (n + 2) → Fin 4) :
      (∑ m, ∑ x, Z (a ∘ σ) (m ∘ σ) x) = ∑ m, ∑ x, Z (a ∘ σ) m x :=
    (Equiv.arrowCongr σ.symm (Equiv.refl JetMultiIndex)).sum_comp
      (fun m => ∑ x, Z (a ∘ σ) m x)
  have ha (σ : P) :
      (∑ a, ∑ m, ∑ x, Z (a ∘ σ) m x) = ∑ a, ∑ m, ∑ x, Z a m x :=
    (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 4))).sum_comp (fun a => ∑ m, ∑ x, Z a m x)
  have hproj : (∑ a, ∑ m, ∑ x,
      (finiteVolumeBBFAlternatingRow Γ τ F (fun i => (a i, m i)) x * G a x) • w a m x) =
      c • (∑ a, ∑ m, ∑ x, ∑ σ : P, Z (a ∘ σ) (m ∘ σ) (R σ x)) := by
    simp_rw [hc, ← smul_smul, Finset.sum_smul, hterm, ← Finset.smul_sum]
  rw [hproj]
  change c • (∑ a, ∑ m, ∑ x, ∑ σ : P, Z (a ∘ σ) (m ∘ σ) (R σ x)) =
    ∑ a, ∑ m, ∑ x, Z a m x
  have hsum : (∑ a, ∑ m, ∑ x, ∑ σ : P, Z (a ∘ σ) (m ∘ σ) (R σ x)) =
      ∑ σ : P, ∑ a, ∑ m, ∑ x, Z a m x := by
    calc
      _ = ∑ a, ∑ m, ∑ σ : P, ∑ x, Z (a ∘ σ) (m ∘ σ) (R σ x) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m _ => Finset.sum_comm))
      _ = ∑ a, ∑ σ : P, ∑ m, ∑ x, Z (a ∘ σ) (m ∘ σ) (R σ x) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ σ : P, ∑ a, ∑ m, ∑ x, Z (a ∘ σ) (m ∘ σ) (R σ x) := Finset.sum_comm
      _ = _ := by simp_rw [hx, hm, ha]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hfac : ((n + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (((n + 2).factorial : ℂ)⁻¹ * ((n + 2).factorial : ℂ)) • _ = _
  rw [inv_mul_cancel₀ hfac, one_smul]

/-- Exterior projection preserves the actual shifted-grid polynomial
of a balanced quotient chart. The reanchored site wedge contributes
the same permutation sign as the projected coefficient. All labels,
positions, and original factorials are retained (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceQuotientProjection_gridPolynomial_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ z, ‖θ z‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (u : FiniteVolumeJetChart Γ)
    (hu : ∀ n (a : Fin (n + 2) → Fin 4), ¬ InfraredBalancedLabels a →
      ∀ (m : Fin (n + 2) → JetMultiIndex) x,
        finiteVolumeJetChartDecode Γ κ ρ s u n (fun i => (a i, m i)) x = 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
          (coefficientRgReferenceQuotientProjection Γ τ hτ κ ρ s hρ hs u) =
        finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u := by
  intro τ hτ
  let T := coefficientRgReferenceQuotientProjection Γ τ hτ κ ρ s hρ hs
  let ψ (a : Fin 4) χ := finiteVolumeBBFGridField Γ grid a χ
  let w (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
  have hdecode := coefficientRgReferenceQuotientProjection_decode Γ τ hτ κ ρ s hρ hs u
  change finiteVolumeJetChartDecode Γ κ ρ s (T u) = _ at hdecode
  have hbal : ∀ n (a : Fin (n + 2) → Fin 4), ¬ InfraredBalancedLabels a →
      ∀ (m : Fin (n + 2) → JetMultiIndex) x,
        finiteVolumeJetChartDecode Γ κ ρ s (T u) n (fun i => (a i, m i)) x = 0 := by
    intro n a ha m x
    rw [hdecode]
    change finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n)
      (fun i => (a i, m i)) x = 0
    unfold finiteVolumeBBFAlternatingRow
    have hzero (σ : Equiv.Perm (Fin (n + 2))) :=
      hu n (a ∘ σ) (fun h => ha ((referenceBalancedLabels_comp_perm a σ).mp h)) (m ∘ σ)
        (finiteVolumeBBFReanchorPermutation σ x)
    simp only [show ∀ σ : Equiv.Perm (Fin (n + 2)),
      ((fun i => (a i, m i)) ∘ σ) = (fun i => ((a ∘ σ) i, (m ∘ σ) i)) from fun _ => rfl,
      hzero, mul_zero, Finset.sum_const_zero]
  change finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (T u) = _
  unfold finiteVolumeBBFGridChartPolynomial
  rw [finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ ψ w _ hbal,
    finiteVolumeJetRowPolynomial_eq_siteWords Γ p θ hθ ψ w _ hu, hdecode]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  congr 1
  exact referenceProjectedSiteRows_eq Γ τ hτ ψ n (finiteVolumeJetChartDecode Γ κ ρ s u n)

end TiltedIsing.Impl.RG
