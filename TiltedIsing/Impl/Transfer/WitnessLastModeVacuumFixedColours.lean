-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGridNormalization
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # The vacuum shell order at fixed colour words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The connected vacuum term for prescribed colours on every input word. -/
@[expose] noncomputable def witnessLastModeVacuumColourHistories
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram : ℝ) {d r : ℕ} (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) : ℂ :=
    let degree := fun i => (f i).val + 2
    let slot := (jetKernelOneStepInputEnum degree).symm
    let coord := fun j => y (slot j).1 (slot j).2
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    if h : firstTreeRoleCount role .fastWhite = q then
      let σ := firstTreeBalancedRoleEnum role h
      let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
      let J := jetKernelOneStepCovariance
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
        (fun i => coord (σ (Fin.castAdd n i)))
      let K := ∏ i, ((degree i).factorial : ℂ)⁻¹ *
        finiteVolumeBBFRescaledInput Γ τ κ s (u i) (f i).val (b i)
          (fun j => (y i j).1) (fun j => (y i j).2)
      ((r + 1).factorial : ℂ)⁻¹ * (((cGram : ℂ) / (ρ : ℂ)^2)^q *
        (K * ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
          ∑ h' ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
            renormalizedVertexBBFChannel a J S h'))
    else 0

/-- Split a normalized vacuum coefficient by fixed complete colour
words, with the connected cumulant expanded into the actual compatible
Wick histories. The masked row kills every mismatched colour word,
so the subsequent lift sums can use a single occurrence family for each
colour choice (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_normalizedVacuumTerm_eq_sum_colour_histories
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram : ℝ) {d r : ℕ} (u : FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (heven : ∀ i, Even ((f i).val + 2)) :
    witnessLastModeNormalizedVacuumTerm Γ τ g κ ρ s cGram u f y =
      ∑ b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
        witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram (fun _ => u) f y b := by
  let degree := fun i : Fin (r + 1) => (f i).val + 2
  let slot := (jetKernelOneStepInputEnum degree).symm
  let coord (j : Fin (Fintype.card (JetKernelOneStepInputSlots degree))) := y (slot j).1 (slot j).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let b₀ (i : Fin (r + 1)) (j : Fin (degree i)) := black (y i j)
  rw [Finset.sum_eq_single b₀]
  · unfold witnessLastModeNormalizedVacuumTerm witnessLastModeVacuumColourHistories
    dsimp only [b₀, Function.comp_def]
    split
    · rename_i hb
      have hlen (i : Fin (r + 1)) :
          Even ((firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree)
            (firstTreeBalancedRoleEnum
              (firstTreeChoiceRole (black ∘ coord) Finset.univ) hb)).words i).length := by
        simpa only [firstTreeOccurrenceRelabel, List.length_map, jetKernelOneStepInputFamily,
          jetKernelOneStepInputWords, List.length_ofFn] using heven i
      dsimp only [degree, black, coord, slot, Function.comp_def] at hlen
      rw [renormalizedVertexCumulant_eq_bbf _ hlen]
    · rfl
  · intro b _ hb
    have hm (i : Fin (r + 1)) (h : jetKernelOneStepWordColorMask (b i) (fun j => (y i j).1)) :
        b i = b₀ i :=
      (jetKernelOneStepWordColorMask_iff _ _).mp h |>.symm
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ b₀ i := by
      by_contra! h
      exact hb (funext h)
    have hz : finiteVolumeBBFRescaledInput Γ τ κ s u (f i).val (b i)
        (fun j => (y i j).1) (fun j => (y i j).2) = 0 := by
      rw [finiteVolumeBBFRescaledInput, ite_eq_right (fun hm' => hi (hm i hm'))]
    unfold witnessLastModeVacuumColourHistories
    dsimp only
    split
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, mul_zero])]
      simp
    · rfl
  · simp

/-- The scalar shell order is the volume times an anchored sum with
the degrees and colours outside the position sums. Each inner coefficient
is the sum of compatible Wick histories at those fixed colours. -/
theorem witnessLastMode_gridVacuumOrder_eq_colour_histories
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P read (r + 1)) =
      (Fintype.card Q[Γ] : ℂ) *
        ∑ f : Fin (r + 1) → Fin (2*d),
          if ∀ i, Even ((f i).val + 2) then
            ∑ b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
              ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
                (y 0 0).2 = 0}, witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram (fun _ => u) f y.val b
          else 0 := by
  intro τ read C
  rw [witnessLastMode_gridVacuumOrder_eq_rescaledAnchor Γ p θ hθ g grid site κ ρ s cGram
    hρ hs hc P u hu r]
  apply congrArg ((Fintype.card Q[Γ] : ℂ) * ·)
  apply Finset.sum_congr rfl
  intro f _
  by_cases he : ∀ i, Even ((f i).val + 2)
  · simp only [ite_eq_left he]
    let Y := {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] // (y 0 0).2 = 0}
    let B := (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool
    calc
      _ = ∑ y : Y, ∑ b : B, witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram
          (fun _ => u) f y.val b := by
        exact Finset.sum_congr rfl (fun y _ =>
          witnessLastMode_normalizedVacuumTerm_eq_sum_colour_histories Γ τ g κ ρ s cGram u f y.val he)
      _ = _ := Finset.sum_comm
  · simp [he]

private theorem vacuum_prod_add_sub {I : Type*} [Fintype I] [DecidableEq I] (F G : I → ℂ) :
    (∏ i, (F i + G i)) - (∏ i, F i) =
      ∑ S ∈ (Finset.univ : Finset I).powerset.erase ∅,
        ∏ i, if i ∈ S then G i else F i := by
  let A := (Finset.univ : Finset I).powerset
  let B (S : Finset I) := ∏ i, if i ∈ S then G i else F i
  have hb (S : Finset I) : B S = (∏ i ∈ S, G i) * ∏ i ∈ Finset.univ \ S, F i := by
    unfold B
    rw [Finset.prod_ite, show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp,
      show Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S by ext i; simp]
  have h : (∏ i, (F i + G i)) = ∑ S ∈ A, B S := by
    simp_rw [add_comm (F _) (G _)]
    exact (Finset.prod_add G F _).trans (Finset.sum_congr rfl (fun S _ => (hb S).symm))
  rw [h, ← Finset.sum_erase_add A B (by simp [A] : ∅ ∈ A)]
  change (∑ S ∈ A.erase ∅, B S) + B ∅ - (∏ i, F i) = _
  rw [show B ∅ = ∏ i, F i by simp [B], add_sub_cancel_right]

/-- At fixed degrees, colours and positions, adding the finite-size correction
to the periodized bulk input costs a
sum of terms with a nonempty set of corrected vertices. The covariance,
Wick histories and normalization are the same in all terms. -/
theorem witnessLastMode_vacuumColourHistories_add_sub
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram : ℝ) {d r : ℕ} (u e : FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) :
    let V := fun a => witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram a f y b
    V (fun _ => u + e) - V (fun _ => u) =
      ∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅,
        V (fun i => if i ∈ S then e else u) := by
  intro V
  let degree := fun i : Fin (r + 1) => (f i).val + 2
  let slot := (jetKernelOneStepInputEnum degree).symm
  let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
  let q := firstTreeRoleCount role .fastBlack
  let R (i : Fin (r + 1)) (v : FiniteVolumeJetChart Γ) :=
    ((degree i).factorial : ℂ)⁻¹ * finiteVolumeBBFRescaledInput Γ τ κ s v (f i).val (b i)
      (fun j => (y i j).1) (fun j => (y i j).2)
  have hR (i : Fin (r + 1)) : R i (u + e) = R i u + R i e := by
    unfold R finiteVolumeBBFRescaledInput
    dsimp only
    split
    · rw [lp.coeFn_add, Pi.add_apply]
      ring
    · simp
  by_cases he : firstTreeRoleCount role .fastWhite = q
  · let σ := firstTreeBalancedRoleEnum role he
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
    let J := jetKernelOneStepCovariance
      (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => let j := slot (σ (Fin.castAdd (firstTreeRoleCount role .external) i))
        y j.1 j.2)
    let H := ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
      ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        renormalizedVertexBBFChannel a J S h
    let L (z : ℂ) := ((r + 1).factorial : ℂ)⁻¹ * (((cGram : ℂ) / (ρ : ℂ)^2)^q * (z * H))
    have hV (v : Fin (r + 1) → FiniteVolumeJetChart Γ) : V v = L (∏ i, R i (v i)) := by
      dsimp only [degree, slot, role, q] at he
      simp only [V, witnessLastModeVacuumColourHistories, dite_eq_left he]
      rfl
    simp_rw [hV, hR, apply_ite (R _)]
    simpa only [L, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum] using
      congrArg L (vacuum_prod_add_sub (fun i => R i u) (fun i => R i e))
  · dsimp only [degree, slot, role, q] at he
    simp only [V, witnessLastModeVacuumColourHistories, dite_eq_right he, sub_zero,
      Finset.sum_const_zero]

end TiltedIsing.Impl.Transfer
