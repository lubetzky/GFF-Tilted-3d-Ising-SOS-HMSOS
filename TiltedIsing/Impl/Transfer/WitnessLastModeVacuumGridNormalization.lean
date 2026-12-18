-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumAnchor
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumWordNormalization
import Mathlib.Tactic

/-! # Normalized complete words of the actual grid shell vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed vacuum summand in unit Gram coordinates, with the
exact per-pair rescaling and both factorials. -/
@[expose] noncomputable def witnessLastModeNormalizedVacuumTerm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram : ℝ) {d r : ℕ} (u : FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) : ℂ :=
  let degree := fun i => (f i).val + 2
  let slot := (jetKernelOneStepInputEnum degree).symm
  let coord := fun j => y (slot j).1 (slot j).2
  let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  if h : firstTreeRoleCount role .fastWhite = q then
    let σ := firstTreeBalancedRoleEnum role h
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
    let J := jetKernelOneStepCovariance
      (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => coord (σ (Fin.castAdd n i)))
    let K := ∏ i, ((degree i).factorial : ℂ)⁻¹ *
      finiteVolumeBBFRescaledInput Γ τ κ s u (f i).val
        (fun j => black (y i j)) (fun j => (y i j).1) (fun j => (y i j).2)
    ((r + 1).factorial : ℂ)⁻¹ * (((cGram : ℂ) / (ρ : ℂ)^2)^q *
      (K * renormalizedVertexCumulant a J))
  else 0

/-- An even complete word in the shell vacuum uses the Gram normalization
of the same fixed colour selection. The original Gaussian pairings and the
normalization of both factorials are part of the identity. -/
theorem witnessLastMode_gridVacuumTerm_eq_rescaled_of_even
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < cGram) {m d r : ℕ}
    (u : FiniteVolumeJetChart Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (heven : ∀ i, Even ((f i).val + 2)) :
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let b := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
    witnessLastModeCompleteWordVacuumTerm Γ τ κ ρ s u C b b f y =
      witnessLastModeNormalizedVacuumTerm Γ τ g κ ρ s cGram u f y := by
  intro C b
  unfold witnessLastModeNormalizedVacuumTerm
  let degree := fun i => (f i).val + 2
  let slot := (jetKernelOneStepInputEnum degree).symm
  let coord := fun j => y (slot j).1 (slot j).2
  let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  have hn : n = 0 := by
    have hz : IsEmpty {i // role i = FirstTreeFieldRole.external} := by
      constructor
      rintro ⟨i, hi⟩
      change firstTreeChoiceRole (black ∘ coord) Finset.univ i = .external at hi
      by_cases hh : black (coord i) = true <;> simp [firstTreeChoiceRole, hh] at hi
    exact Fintype.card_eq_zero_iff.mpr hz
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  · let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
    let w := coord ∘ σ
    have hlen (i : Fin (r + 1)) : (a.words i).length = (f i).val + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, List.length_map,
        jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn, degree]
    have hw (i : Fin (r + 1)) (j : Fin ((f i).val + 2)) :
        w ((a.words i).get (Fin.cast (hlen i).symm j)) = y i j := by
      simp only [w, Function.comp_apply, a, firstTreeOccurrenceRelabel,
        jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.get_eq_getElem,
        List.getElem_map, List.getElem_ofFn, σ.apply_symm_apply]
      change y (slot (slot.symm ⟨i, j⟩)).1 (slot (slot.symm ⟨i,j⟩)).2 = _
      rw [slot.apply_symm_apply]
    have hblack (i : Fin q) : (w (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0 := by
      have h := firstTreeBalancedRoleEnum_black role hb i
      change firstTreeChoiceRole (black ∘ coord) Finset.univ (σ (Fin.castAdd n (Fin.castAdd q i))) = _ at h
      simpa [firstTreeChoiceRole, black, w] using h
    have hwhite (i : Fin q) : (w (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1 := by
      have h := firstTreeBalancedRoleEnum_white role hb i
      change firstTreeChoiceRole (black ∘ coord) Finset.univ (σ (Fin.castAdd n (Fin.natAdd q i))) = _ at h
      have hh : ¬ (w (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 0 := by
        simpa [firstTreeChoiceRole, black, w] using h
      omega
    have h := witnessLastMode_vacuumWord_eq_rescaled Γ τ g κ ρ s cGram hρ hs hc
      a hn (fun i => (f i).val) hlen heven (fun _ => u) w hblack hwhite
    dsimp only at h
    simp_rw [hw] at h
    have hC (i j : Fin q) :
        (C.submatrix (fun i => b (coord (σ (Fin.castAdd n (Fin.castAdd q i)))))
          (fun j => b (coord (σ (Fin.castAdd n (Fin.natAdd q j)))))) i j =
        finiteVolumeBBFGridPairing Γ τ g
          (finiteVolumeBBFSiteLeg Γ (w (Fin.castAdd n (Fin.castAdd q i))))
          (finiteVolumeBBFSiteLeg Γ (w (Fin.castAdd n (Fin.natAdd q j)))) := by
      simp only [C, b, Matrix.submatrix_apply, Matrix.of_apply, site.apply_symm_apply, w,
        Function.comp_apply]
    have hC' := Matrix.ext hC
    unfold witnessLastModeCompleteWordVacuumTerm
    change ((r + 1).factorial : ℂ)⁻¹ * (_ * (if h : firstTreeRoleCount role .fastWhite = q then
      renormalizedVertexCumulant (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree)
        (firstTreeBalancedRoleEnum role h)) _ else 0)) = _
    rw [dite_eq_left hb, dite_eq_left hb, hC']
    exact congrArg (((r + 1).factorial : ℂ)⁻¹ * ·) h
  · unfold witnessLastModeCompleteWordVacuumTerm
    change ((r + 1).factorial : ℂ)⁻¹ * (_ * (if h : firstTreeRoleCount role .fastWhite = q then
      renormalizedVertexCumulant (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree)
        (firstTreeBalancedRoleEnum role h)) _ else 0)) = _
    rw [dite_eq_right hb, dite_eq_right hb, mul_zero, mul_zero]

/-- The actual vacuum contribution of any odd input word vanishes by
the colour balance of the incoming chart. -/
theorem witnessLastMode_completeWordVacuumTerm_zero_of_odd
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {m d r : ℕ}
    (u : FiniteVolumeJetChart Γ) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0)
    (i : Fin (r + 1)) (hi : ¬ Even ((f i).val + 2)) :
    witnessLastModeCompleteWordVacuumTerm Γ τ κ ρ s u C b w f y = 0 := by
  have hbal : ¬ InfraredBalancedLabels (fun j => (y i j).1.1) := by
    intro h
    obtain ⟨n, hn⟩ := infraredBalancedLabels_even _ h
    exact hi ⟨n, hn.trans (two_mul n)⟩
  have hx : finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val
      (fun j => decide ((y i j).1.1.val % 2 = 0))
      (fun j => (y i j).1) (fun j => (y i j).2) = 0 := by
    unfold finiteVolumeBBFPhysicalInput
    split
    · dsimp only
      rw [hu (f i).val (fun j => (y i j).1) hbal, zero_mul]
    · rfl
  unfold witnessLastModeCompleteWordVacuumTerm
  dsimp only
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx, mul_zero]), zero_mul, mul_zero]

/-- The actual finite shell logarithm at each order is the volume
times the signed Gram-normalized vacuum sum at one integrated pivot.
Odd input degrees have zero scalar contribution. The remaining
absolute words retain the same Wick sign and engineering factors
as the shell covariance (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_gridVacuumOrder_eq_rescaledAnchor
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d m : ℕ}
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
        ∑ f : Fin (r + 1) → Fin (2*d), ∑ y : {y :
          (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] // (y 0 0).2 = 0},
          if ∀ i, Even ((f i).val + 2) then
            witnessLastModeNormalizedVacuumTerm Γ τ g κ ρ s cGram u f y.val
          else 0 := by
  intro τ read C
  rw [witnessLastMode_gridVacuumOrder_eq_volume_mul_anchor Γ p θ hθ g grid site κ ρ s P u hu r]
  congr 1
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases he : ∀ i, Even ((f i).val + 2)
  · rw [ite_eq_left he]
    exact witnessLastMode_gridVacuumTerm_eq_rescaled_of_even Γ τ g κ ρ s cGram hρ hs hc u site f y.val he
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := not_forall.mp he
    exact witnessLastMode_completeWordVacuumTerm_zero_of_odd Γ τ κ ρ s u _ _ _ f y.val hu i hi

end TiltedIsing.Impl.Transfer
