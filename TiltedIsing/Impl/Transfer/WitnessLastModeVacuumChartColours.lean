-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumChartDatum
import Mathlib.Tactic

/-! # A mixed quotient chart at fixed complete degree and colour -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem chartVacuumRow_pinned_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ s : ℝ) (hs : 0 < s)
    (u : FiniteVolumeJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool)
    (m : ℕ) (hlen : m = n + 2) (pivot : Fin m) :
    (∑' y : {y : Fin m → JetLeg × Q[Γ] // (y pivot).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖((n + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFRescaledInput Γ τ κ s u n b
          (fun j => (y.val ((finCongr hlen).symm j)).1)
          (fun j => (y.val ((finCongr hlen).symm j)).2)‖) =
      finiteVolumeJetChartColorMass Γ u n b := by
  subst m
  simp only [finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, norm_mul, norm_inv, Complex.norm_natCast]
  simp_rw [mul_left_comm _ ((Nat.factorial (n + 2) : ℝ)⁻¹)]
  rw [tsum_mul_left, finiteVolumeBBFRescaledInput_pinned_mass Γ τ hτ κ s hs u n b pivot,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero (n + 2))), one_mul]

/-- A fixed even degree and colour contribution with a potentially
different quotient chart at each vertex costs the product of the
exact chart masses. This is used on the terms containing at least one
chart correction in the vacuum comparison (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_anchoredVacuumColour_le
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
      finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) {d r : ℕ} (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2*d)) (heven : ∀ i, Even ((f i).val + 2)) (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) :
    let degree := fun i => (f i).val + 2
    let slot := (jetKernelOneStepInputEnum degree).symm
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ‖∑ y : {y : (i : Fin (r + 1)) → Fin (degree i) → JetLeg × Q[Γ] //
        (y 0 0).2 = 0}, witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram u f y.val b‖ ≤
      s ^ 2 * (∏ i, finiteVolumeJetChartColorMass Γ (u i) (f i).val (b i)) *
        witnessLastModeVacuumBranching Λ r := by
  intro degree slot role n q
  have hM (i : Fin (r + 1)) : 0 ≤ finiteVolumeJetChartColorMass Γ (u i) (f i).val (b i) := by
    unfold finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  · let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
    have hlen (i : Fin (r + 1)) : (a.words i).length = degree i := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let pin (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
    let U (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Q[Γ]) :=
      ((degree i).factorial : ℂ)⁻¹ *
        finiteVolumeBBFRescaledInput Γ τ κ s (u i) (f i).val (b i)
          (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    have ht (t : Q[Γ]) (l m : JetLeg × Q[Γ]) :
        J (l.1, l.2 + t) (m.1, m.2 + t) = J l m := by
      simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
    have hU (i : Fin (r + 1)) α x t : U i α (fun j => x j + t) = U i α x := by
      simp only [U, Function.comp_def, finiteVolumeBBFRescaledInput_translate]
    have hmass (i : Fin (r + 1)) :=
      chartVacuumRow_pinned_mass Γ τ hτ κ s hs (u i) (f i).val (b i) _ (hlen i) (pin i)
    have hn : n = 0 := witnessLastMode_vacuumRole_external_eq_zero (fun j => b (slot j).1 (slot j).2)
    rw [witnessLastMode_colourHistories_eq_balancedPinnedSum Γ τ g κ ρ s cGram u f b hb]
    let Z := {z : Fin (q + q + n) → JetLeg × Q[Γ] // (z ((a.words 0).get (pin 0))).2 = 0}
    let C (z : Z) := jetKernelOneStepCovariance J (fun j => z.val (Fin.castAdd n j))
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    change ‖factor * ∑ z : Z, jetKernelOneStepInputProduct a U z.val *
      (∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a (C z) S h)‖ ≤ _
    have hcumulant (z : Z) := renormalizedVertexCumulant_eq_bbf a
      (fun i => (hlen i).symm ▸ heven i) (C z)
    simp_rw [← hcumulant]
    exact witnessLastMode_anchoredVacuumDatum_le Γ hn a (fun i => (hlen i).symm ▸ heven i)
      J ht A B hJ hA hB κ s Λ ρ cGram hκ hs hΛ hρ hGram hreserve hline U hU 0 pin _ hM
      (fun i => (hmass i).le)
  · dsimp only [role, slot, degree, q] at hb
    simp only [witnessLastModeVacuumColourHistories, dite_eq_right hb, Finset.sum_const_zero, norm_zero]
    have hbr : 0 ≤ witnessLastModeVacuumBranching Λ r := by
      unfold witnessLastModeVacuumBranching
      split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg (sq_nonneg s) (Finset.prod_nonneg fun i _ => hM i)) hbr

end TiltedIsing.Impl.Transfer
