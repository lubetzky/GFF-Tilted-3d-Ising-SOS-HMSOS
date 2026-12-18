-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumChartColours
import Mathlib.Tactic

/-! # A mixed quotient chart at fixed complete degree and colour -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The anchored, mixed-input vacuum order. The vertex charts
may differ while the covariance and grid degree box are fixed. -/
@[expose] noncomputable def witnessLastModeVacuumChartOrder
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (d : ℕ) {r : ℕ} (u : Fin (r + 1) → FiniteVolumeJetChart Γ) : ℂ :=
  ∑ f : Fin (r + 1) → Fin (2 * d),
    if ∀ i, Even ((f i).val + 2) then
      ∑ b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
        ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
          (y 0 0).2 = 0},
          witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram u f y.val b
    else 0

/-- Sum the fixed-degree colour bounds before taking the logarithmic
order. Each independent chart contributes its full norm once. -/
theorem witnessLastMode_vacuumChartOrder_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (hτ : ∀ w v, ‖τ w v‖ = 1) (κ ρ s cGram Λ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 ≤ cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hJ : ∀ l m, finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s) l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hline : ∀ l m, (∑' z, ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s) (l, z) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) {d r : ℕ}
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    ‖witnessLastModeVacuumChartOrder Γ τ g κ ρ s cGram d u‖ ≤
      (s ^ 2 * witnessLastModeVacuumBranching Λ r) * ∏ i, ‖u i‖ := by
  let cost := s ^ 2 * witnessLastModeVacuumBranching Λ r
  have hcost : 0 ≤ cost := by
    unfold cost witnessLastModeVacuumBranching
    split_ifs <;> positivity
  let Degree := Fin (r + 1) → Fin (2 * d)
  let F (f : Degree) : ℂ :=
    if ∀ i, Even ((f i).val + 2) then
      ∑ b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
        ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
          (y 0 0).2 = 0},
          witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram u f y.val b
    else 0
  let M (i : Fin (r + 1)) (j : Fin (2 * d)) :=
    finiteVolumeJetChartDegreeMass Γ (u i) j.val
  have hF (f : Degree) : ‖F f‖ ≤ cost * ∏ i, M i (f i) := by
    by_cases he : ∀ i, Even ((f i).val + 2)
    · simp only [F, ite_eq_left he]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun b _ =>
        witnessLastMode_anchoredVacuumColour_le Γ τ g hτ κ ρ s cGram Λ hκ hρ hs hGram
          hΛ hreserve A B hJ hA hB hline u f he b)).trans ?_)
      simp only [mul_right_comm (s ^ 2), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (finiteVolumeJetChartColorMass_product_le Γ (fun i => (f i).val) u Finset.univ) hcost
    · simp only [F, ite_eq_right he, norm_zero]
      exact mul_nonneg hcost (Finset.prod_nonneg fun i _ =>
        finiteVolumeJetChartDegreeMass_nonneg Γ (u i) _)
  change ‖∑ f, F f‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun f _ => hF f)).trans ?_)
  rw [← Finset.mul_sum, ← Fintype.prod_sum M]
  apply mul_le_mul_of_nonneg_left _ hcost
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.sum_nonneg fun _ _ => finiteVolumeJetChartDegreeMass_nonneg Γ (u i) _
  · intro i _
    obtain ⟨hm, hval⟩ := finiteVolumeJetChartDegreeMass_tsum Γ (u i)
    let e : Fin (2 * d) ↪ ℕ := ⟨Fin.val, fun _ _ h => Fin.ext h⟩
    change (∑ j : Fin (2 * d), finiteVolumeJetChartDegreeMass Γ (u i) (e j)) ≤ ‖u i‖
    rw [← Finset.sum_map Finset.univ e, ← hval]
    exact hm.sum_le_tsum _ (fun j _ => finiteVolumeJetChartDegreeMass_nonneg Γ (u i) j)

/-- The correction to one anchored vacuum order is a sum over
nonempty sets of corrected vertices. -/
theorem witnessLastMode_vacuumChartOrder_add_sub
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (d r : ℕ) (u e : FiniteVolumeJetChart Γ) :
    let F := witnessLastModeVacuumChartOrder Γ τ g κ ρ s cGram d (r := r)
    F (fun _ => u + e) - F (fun _ => u) =
      ∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅,
        F (fun i => if i ∈ S then e else u) := by
  intro F
  simp only [F, witnessLastModeVacuumChartOrder, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases he : ∀ i, Even ((f i).val + 2)
  · simp only [ite_eq_left he, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ =>
      witnessLastMode_vacuumColourHistories_add_sub Γ τ g κ ρ s cGram u e f y.val b
  · simp only [ite_eq_right he, sub_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.Transfer
