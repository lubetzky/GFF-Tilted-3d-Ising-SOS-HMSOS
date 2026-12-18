-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArity
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderedNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation
import Mathlib.Tactic

/-! # The nonlinear shell bound at a fixed joint order and arity -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The weighted input mass of a coefficient in an interacting
fermion sector, with its colors included. These are the coefficient
masses in the norm. -/
@[expose] noncomputable def referenceUV_torusSteinerInputMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (n : ℕ) (δ A : ℝ)
    (r q f : ℕ) : ℝ≥0∞ := by
  classical
  exact if hf : 2 ≤ f ∧ Even f then
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    ENNReal.ofReal (A^f) *
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (referenceUV_torusCoefficient (r := r) L hL v χ β M h n j).variation
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- At fixed joint order the actual nonlinear arity contribution pays
the bound after summing the output colors and degrees. Summing the
positive coefficients in the bare coupling and source fugacities then
uses the Cauchy product of the incoming masses. -/
theorem referenceUV_torusShellArity_steinerNorm_le
    {r q d b : ℕ} [Nonempty (Fin (r+q))] (hb : 2 ≤ b)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q) :
    let Γ := 1000 * (2 : ℝ)^h
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    let B := 2*(r+q)
    (b.factorial : ℝ≥0∞) *
      (∑ u : U, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n b v χ u.val α
              (j u)).variation)) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1)) *
        (∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1),
          ∏ i, referenceUV_torusSteinerInputMass L hL v M h n δ A (e i) (s i) (f i).val) := by
  classical
  intro Γ R Q B
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let P := Z.attach.filter (fun S => S.val.card = b)
  let Γ₁ := ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1))
  let mass (r q : ℕ) (f : Fin (2*B+1)) := referenceUV_torusSteinerInputMass L hL v M h n δ A r q f.val
  let weight (S : Z) :=
    let l := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
    ENNReal.ofReal ((∏ i : S.val, ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ)) /
      ((r.factorial : ℝ)*(q.factorial : ℝ))) *
      ∏ i : S.val, mass (l.couplingOrder i) (l.sourceOrder i) i.val.2
  let H (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    referenceUV_torusShellBlockBudget L hL M h n v S.val
      (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
      χ u.val α δ (ENNReal.ofReal μ)
  have hΓ : 1 ≤ Γ := by
    have hp : (1 : ℝ) ≤ (2 : ℝ)^h := one_le_zpow₀ (by norm_num) hh
    unfold Γ
    linarith
  have hBlock (S : Z) (hS : S ∈ P) :
      (∑ u : U, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool, H S u χ α)) ≤ Γ₁ * weight S := by
    let l := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
    let k := Fintype.card S.val
    have hk : k = b := (Fintype.card_coe S.val).trans (Finset.mem_filter.mp hS).2
    let ι : Fin k ≃ S.val := (Fintype.equivFin S.val).symm
    let R' (i : Fin k) := l.couplingOrder (ι i)
    let Q' (i : Fin k) := l.sourceOrder (ι i)
    let F (i : Fin k) := (ι i).val.2.val
    let T : Fin q ≃ Σ i : Fin k, Fin (Q' i) := l.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
    have hT (i : Fin k) (j : Fin (Q' i)) : T.symm ⟨i,j⟩ = l.sourceLabels (ι i) j := by
      change l.sourceSlots.symm ⟨ι i,j⟩ = _
      let z : Σ i : S.val, Fin (l.sourceOrder i) := ⟨ι i,j⟩
      exact (l.sourceSlots_label (l.sourceSlots.symm z)).symm.trans
        (congrArg (fun v : Σ i : S.val, Fin (l.sourceOrder i) => l.sourceLabels v.1 v.2)
          (l.sourceSlots.apply_symm_apply z))
    have hH (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
        H S u χ α = referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R' Q' F
          (fun i j => χ (T.symm ⟨i,j⟩)) u.val α δ (ENNReal.ofReal μ) := by
      let g (i : Fin k) : Fin (Q' i) → Bool := χ ∘ l.sourceLabels (ι i)
      change referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R' Q' F g
        u.val α δ (ENNReal.ofReal μ) = _
      have hg : g = fun i j => χ (T.symm ⟨i,j⟩) := by
        funext i j
        exact congrArg χ (hT i j).symm
      rw [hg]
    simp only [hH]
    have hB : 2 ≤ k := by omega
    by_cases ho : ∀ i, 0 < F i + Q' i ∧ Even (F i)
    swap
    · simp only [referenceUV_torusOrderedBlockBudget, dite_eq_right ho, Finset.sum_const_zero, mul_zero, zero_le]
    by_cases hn : ∀ i, 2 ≤ F i
    swap
    · push Not at hn
      obtain ⟨i, hi⟩ := hn
      have hz : F i = 0 := by
        obtain ⟨m,hm⟩ := (ho i).2
        omega
      have hp (u : U) (χ : Fin q → Bool) :
          (∑ α : Fin u.val.card → Bool × Bool,
            referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R' Q' F
              (fun i j => χ (T.symm ⟨i,j⟩)) u.val α δ (ENNReal.ofReal μ)) = 0 := by
        apply le_antisymm _ zero_le
        have h := referenceUV_torusOrderedBlockBudget_sum_colors_le_of_occupied (r := r) (q := q) L hL M h n v R' Q' F
          ho (fun i j => χ (T.symm ⟨i,j⟩)) u.val δ (ENNReal.ofReal μ)
        dsimp only at h
        rw [referenceUV_torusRetainedSubsetBudget_zero_of_zero_degree hB F i hz, mul_zero] at h
        exact h
      simp_rw [hp, Finset.sum_const_zero, mul_zero]
      simp only [Finset.sum_const_zero, zero_le]
    let Wt (u : Finset (Fin (2*d))) := ENNReal.ofReal (a^u.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
        referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R' Q' F
          (fun i j => χ (T.symm ⟨i,j⟩)) u α δ (ENNReal.ofReal μ))
    change (∑ u : U, Wt u.val) ≤ _
    rw [Finset.sum_coe_sort]
    have hp := referenceUV_torusOrderedShell_steinerBudget_le (r := r) (q := q) hB L hL M h n v δ R' Q' F
      ho T U hU μ a A hΓ hμ ha hreserve
    refine hp.trans_eq ?_
    unfold Γ₁ weight mass
    rw [show k-2 = b-2 by omega, show (2 : ℝ)^k = 2^b by rw [hk],
      show k-1 = b-1 by omega]
    have hfact : (∏ i, ((R' i).factorial : ℝ)*((Q' i).factorial : ℝ)) =
        ∏ i : S.val, ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ) :=
      Equiv.prod_comp ι (fun i => ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ))
    rw [hfact]
    let K (i : Fin k) (χ : Fin (Q' i) → Bool) (β : Fin (F i) → Bool × Bool) :=
      referenceUV_torusCoefficient (r := R' i) L hL v χ β M h n (finSumFinEquiv.symm ⟨0,(ho i).1⟩)
    have hmass : (∏ i, ENNReal.ofReal (A^(F i)) *
        ∑ χ : Fin (Q' i) → Bool, ∑ β : Fin (F i) → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i χ β).variation) =
        ∏ i : S.val, referenceUV_torusSteinerInputMass L hL v M h n δ A
          (l.couplingOrder i) (l.sourceOrder i) i.val.2 := by
      have he (i : Fin k) : 2 ≤ F i ∧ Even (F i) := ⟨hn i,(ho i).2⟩
      refine (Finset.prod_congr rfl (fun i _ => ?_)).trans
        (Equiv.prod_comp ι (fun i =>
          referenceUV_torusSteinerInputMass L hL v M h n δ A (l.couplingOrder i) (l.sourceOrder i) i.val.2))
      have hi : 2 ≤ (ι i).val.2.val ∧ Even ((ι i).val.2.val) := he i
      unfold referenceUV_torusSteinerInputMass
      simpa only [dite_eq_left hi, K, F, Q', R']
    exact congrArg (fun p =>
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1)) *
        (ENNReal.ofReal ((∏ i : S.val, ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ)) /
          ((r.factorial : ℝ)*(q.factorial : ℝ))) * p)) hmass
  have hAlloc : (b.factorial : ℝ≥0∞) * (∑ S ∈ P, weight S) ≤
      ∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1), ∏ i, mass (e i) (s i) (f i) := by
    let V := {S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B) // referenceUV_fullIncomingFamily S}
    let E : Z ≃ V := (Equiv.refl _).subtypeEquiv (fun S => by
      change S ∈ Z ↔ referenceUV_fullIncomingFamily S
      unfold Z referenceUV_incomingFamilies referenceUV_fullIncomingFamily
      simp)
    have he : (∑ S ∈ P, weight S) = ∑ T : V,
        if T.val.card = b then weight (E.symm T) else 0 := by
      unfold P
      rw [Finset.sum_filter, Finset.attach_eq_univ]
      exact Fintype.sum_equiv E _ _ fun S => by
        have hs : (E S).val = S.val := rfl
        rw [hs, E.symm_apply_apply]
    rw [he]
    exact referenceUV_torusBlockAllocations_le b mass
  refine le_trans (b := (b.factorial : ℝ≥0∞) * ∑ S ∈ P, Γ₁ * weight S)
    (mul_le_mul' le_rfl ?_) ?_
  · calc
      _ ≤ ∑ u : U, ENNReal.ofReal (a^u.val.card) *
          ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool, ∑ S ∈ P, H S u χ α := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl
          (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_)
        exact referenceUV_torusShellArity_steinerVariation_le L hL hL₁ M h hh hM n b v hv χ
          u.val α (j u) δ hδ (ENNReal.ofReal μ) hμbound
      _ = ∑ S ∈ P, ∑ u : U, ENNReal.ofReal (a^u.val.card) *
          ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool, H S u χ α := by
        have hs (u : U) :
            (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool, ∑ S ∈ P, H S u χ α) =
              ∑ S ∈ P, ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool, H S u χ α := by
          calc
            _ = ∑ χ : Fin q → Bool, ∑ S ∈ P, ∑ α : Fin u.val.card → Bool × Bool, H S u χ α :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        simp_rw [hs, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ S ∈ P, Γ₁ * weight S := Finset.sum_le_sum fun S hs => hBlock S hs
  · rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul' le_rfl hAlloc

end TiltedIsing.Impl.RG
