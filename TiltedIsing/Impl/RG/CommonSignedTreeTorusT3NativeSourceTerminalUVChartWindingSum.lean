-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartDiscSum
import Mathlib.Tactic

/-! # Sum the seed winding estimate on the two original history carriers -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

universe u

/-- The two absolute history sums can use different carriers. Pair their
signed coefficients after summing each ordered word, then apply the common
source-disc budget and the half-scale carry. -/
theorem physicalT3_uvChartSeed_sub_norm_of_wordSums
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} {I J : (l : ℕ) → (Fin (l+1) → E) → Type u}
    {N κ ρ s c R B C BT BP : ℝ} (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hc : 0 ≤ c) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hRadius : (E.card : ℝ) * R * C ≤ 1/2)
    (torus : PhysicalT3RootedSourceIndex E I → SourcedJetChart Γ)
    (plane : PhysicalT3RootedSourceIndex E J → SourcedJetChart Γ)
    (hT : PhysicalT3RootedSourceBudget R BT torus) (hP : PhysicalT3RootedSourceBudget R BP plane)
    (hWord : ∀ l w, ‖(∑' i : I l w, torus ⟨l,w,i⟩) - (∑' j : J l w, plane ⟨l,w,j⟩)‖ ≤
      B * Real.exp (-c * Real.sqrt (N * s)) * C^(l+1))
    {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) :
    let carry := sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs
    ‖carry (∑' i, physicalT3RootedSourceTerm torus X i) -
      carry (∑' j, physicalT3RootedSourceTerm plane X j)‖ ≤
      2 * B * Real.exp (-c * Real.sqrt (N * (s / 2))) := by
  classical
  intro carry
  let UnitRows := PhysicalT3RootedSourceIndex E (fun _ _ => Unit)
  let fold {K : (l : ℕ) → (Fin (l+1) → E) → Type u}
      (row : PhysicalT3RootedSourceIndex E K → SourcedJetChart Γ) (i : UnitRows) :=
    ∑' j : K i.1 i.2.1, row ⟨i.1,i.2.1,j⟩
  have hFold {K : (l : ℕ) → (Fin (l+1) → E) → Type u}
      (row : PhysicalT3RootedSourceIndex E K → SourcedJetChart Γ) {D : ℝ}
      (hRow : PhysicalT3RootedSourceBudget R D row) :
      Summable (physicalT3RootedSourceTerm (fold row) X) ∧
        (∑' i, physicalT3RootedSourceTerm row X i) =
          ∑' j, physicalT3RootedSourceTerm (fold row) X j := by
    let A := Σ l : ℕ, Fin (l+1) → E
    let F (i : A) := K i.1 i.2
    let E₁ : (Σ i : A, F i) ≃ PhysicalT3RootedSourceIndex E K := Equiv.sigmaAssoc K
    let E₂ : A ≃ UnitRows :=
      { toFun := fun i => ⟨i.1,i.2,()⟩
        invFun := fun i => ⟨i.1,i.2.1⟩
        left_inv := fun ⟨l,w⟩ => rfl
        right_inv := fun ⟨l,w,()⟩ => rfl }
    let test := physicalT3RootedSourceTerm row X
    have hAbs : Summable (fun u => ‖test (E₁ u)‖) :=
      (physicalT3_rootedSourceTerm_summable_norm_of_budget row hRow hX).comp_injective E₁.injective
    have hGroup (i : A) :
        (∑' j : F i, test (E₁ ⟨i,j⟩)) =
          physicalT3RootedSourceTerm (fold row) X (E₂ i) := by
      change (∑' j : F i, (∏ p, X (i.2 p)) • row ⟨i.1,i.2,j⟩) =
        (∏ p, X (i.2 p)) • ∑' j : F i, row ⟨i.1,i.2,j⟩
      exact tsum_const_smul'' _
    have hSummable : Summable (fun i : A => ∑' j : F i, test (E₁ ⟨i,j⟩)) := hAbs.of_norm.sigma
    refine ⟨E₂.summable_iff.mp (hSummable.congr hGroup), ?_⟩
    rw [← E₁.tsum_eq test, hAbs.of_norm.tsum_sigma, tsum_congr hGroup]
    exact E₂.tsum_eq (physicalT3RootedSourceTerm (fold row) X)
  obtain ⟨hFt, ht⟩ := hFold torus hT
  obtain ⟨hFp, hp⟩ := hFold plane hP
  let Δ : UnitRows → SourcedJetChart Γ := fun i => fold torus i - fold plane i
  let W := B * Real.exp (-c * Real.sqrt (N * s))
  have hW : 0 ≤ W := mul_nonneg hB (Real.exp_nonneg _)
  have hΔ : PhysicalT3RootedSourceBudget R W Δ :=
    physicalT3_rootedSourceBudget_of_wordwise hR hW hC hRadius Δ (by
      intro l w U
      calc
        (∑ i ∈ U, ‖Δ ⟨l,w,i⟩‖) ≤ ∑ i : Unit, ‖Δ ⟨l,w,i⟩‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
        _ ≤ W * C^(l+1) := by simpa only [Fintype.sum_unique, default] using hWord l w)
  have hd := (physicalT3_rootedSourceTerm_summable_norm_of_budget Δ hΔ hX).of_norm
  have hdiff : ‖(∑' i, physicalT3RootedSourceTerm torus X i) -
        (∑' j, physicalT3RootedSourceTerm plane X j)‖ ≤ W := by
    rw [ht, hp, ← hFt.tsum_sub hFp]
    have hpoint (i : UnitRows) :
        physicalT3RootedSourceTerm Δ X i =
          physicalT3RootedSourceTerm (fold torus) X i - physicalT3RootedSourceTerm (fold plane) X i := by
      simp only [physicalT3RootedSourceTerm, Δ, smul_sub]
    rw [← tsum_congr hpoint]
    exact physicalT3_rootedSourceTerm_norm_le Δ hΔ hX hd.hasSum
  refine (sourcedJetHalfCarry_sub_norm_le Γ e κ ρ s hκ hρ hs _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left hdiff (by norm_num : 0 ≤ (2 : ℝ))).trans ?_
  rw [show 2 * W = 2 * B * Real.exp (-c * Real.sqrt (N * s)) by simp only [W, mul_assoc]]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (by linarith) hN)) (neg_nonpos.mpr hc)

end TiltedIsing.Impl.RG.Packet3
