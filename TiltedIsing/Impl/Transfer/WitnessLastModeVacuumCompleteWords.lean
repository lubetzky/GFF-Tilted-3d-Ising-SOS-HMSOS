-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumOrders
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog

/-! # Complete integrated words of the signed vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Extraction of the vacuum leaves the signed connected cumulant on the
original ordered occurrences, in the balanced fast enumeration. -/
theorem witnessLastMode_choiceVacuum_eq_cumulant
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (ha : ∀ i, Even (a.words i).length)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d)
    (hz : firstTreeRoleCount role .external = 0) :
    let σ := firstTreeBalancedRoleEnum role h
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C a role h b w e) =
      renormalizedVertexCumulant (firstTreeOccurrenceRelabel a σ)
        (C.submatrix (fun i => b (σ (Fin.castAdd n (Fin.castAdd q i))))
          (fun j => w (σ (Fin.castAdd n (Fin.natAdd q j))))) := by
  intro σ n q
  have hι (k : ℕ) (hk : k = 0) (v : Fin k → GeneratorSpace d) :
      ExteriorAlgebra.ιMulti ℂ k v = 1 := by
    subst k
    exact ExteriorAlgebra.ιMulti_zero_apply v
  rw [renormalizedVertexCumulant_eq_forest _
    (firstTreeOccurrenceRelabel_even a σ ha)]
  simp only [finiteVolumeBBFChoicePolynomial, hι _ hz, grassmannScalarPart_eq_augmentation,
    AlgHom.toLinearMap_apply, map_smul, map_one, smul_eq_mul, mul_one]
  rfl

private theorem completeFastSelection_iff {N : ℕ} (black : Fin N → Bool) (S : Finset (Fin N)) :
    firstTreeRoleCount (firstTreeChoiceRole black S) .external = 0 ↔ S = Finset.univ := by
  rw [firstTreeRoleCount, Fintype.card_eq_zero_iff]
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    exact h.false ⟨i, by simp [firstTreeChoiceRole, hi]⟩
  · intro h
    subst S
    refine ⟨?_⟩
    rintro ⟨i, hi⟩
    cases hb : black i <;> simp [firstTreeChoiceRole, hb] at hi

/-- There is exactly one completely integrated selection per ordered word
tuple. In that selection the scalar is the signed cumulant. -/
theorem witnessLastMode_wordVacuum_eq_fullSelection
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (ha : ∀ i, Even (a.words i).length)
    (black : Fin N → Bool) (b w : Fin N → Fin m) (v : Fin N → GeneratorSpace d) :
    let role := firstTreeChoiceRole black Finset.univ
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    grassmannScalarPart d (finiteVolumeBBFWordPolynomial C a black b w v) =
      if h : firstTreeRoleCount role .fastWhite = q then
        let σ := firstTreeBalancedRoleEnum role h
        renormalizedVertexCumulant (firstTreeOccurrenceRelabel a σ)
          (C.submatrix (fun i => b (σ (Fin.castAdd n (Fin.castAdd q i))))
            (fun j => w (σ (Fin.castAdd n (Fin.natAdd q j)))))
      else 0 := by
  intro role n q
  rw [finiteVolumeBBFWordPolynomial_vacuum_eq_sum]
  simp only [completeFastSelection_iff, Finset.filter_eq', Finset.mem_univ, ite_true,
    Finset.sum_singleton]
  by_cases h : firstTreeRoleCount role .fastWhite = q
  · simp only [role, q] at h
    simp only [role, q, dite_eq_left h]
    exact witnessLastMode_choiceVacuum_eq_cumulant C a ha role h b w v
      ((completeFastSelection_iff black Finset.univ).mpr rfl)
  · simp only [role, q, dite_eq_right h]

/-- The signed contribution of a tuple of complete absolute vacuum
words. Both the input and logarithmic factorials are included. -/
@[expose] noncomputable def witnessLastModeCompleteWordVacuumTerm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {m d r : ℕ}
    (u : FiniteVolumeJetChart Γ) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (f : Fin (r + 1) → Fin (2*d))
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) : ℂ :=
  let degree := fun i => (f i).val + 2
  let slot := (jetKernelOneStepInputEnum degree).symm
  let coord := fun j => y (slot j).1 (slot j).2
  let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
  let role := firstTreeChoiceRole (black ∘ coord) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  let term :=
    if h : firstTreeRoleCount role .fastWhite = q then
      let σ := firstTreeBalancedRoleEnum role h
      renormalizedVertexCumulant (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ)
        (C.submatrix (fun i => b (coord (σ (Fin.castAdd n (Fin.castAdd q i)))))
          (fun j => w (coord (σ (Fin.castAdd n (Fin.natAdd q j))))))
    else 0
  ((r + 1).factorial : ℂ)⁻¹ * ((∏ i, ((degree i).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val
        (fun j => black (y i j)) (fun j => (y i j).1) (fun j => (y i j).2)) * term)

/-- The incoming site-word coefficient of the shell vacuum, grouped by
the complete absolute words. The role enumeration keeps the Wick sign. -/
@[expose] noncomputable def witnessLastModeCompleteWordVacuum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {m d r : ℕ}
    (u : FiniteVolumeJetChart Γ) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) : ℂ :=
  ∑ f : Fin (r + 1) → Fin (2*d), ∑ y,
    witnessLastModeCompleteWordVacuumTerm Γ τ κ ρ s u C b w f y

/-- Group the actual scalar shell order by complete absolute words. The
formula uses the physical quotient inputs that have signed lift expansions
at integrated pivots (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_siteVacuumOrder_eq_completeWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {m d r : ℕ}
    (u : FiniteVolumeJetChart Γ) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) :
    let K := finiteVolumeJetChartDecode Γ κ ρ s u
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    grassmannScalarPart d (finiteVolumeBBFOrderPolynomial C (finiteVolumeBBFSiteWord (d := d))
      (finiteVolumeBBFSiteWordCoefficient Γ τ K weight) black b w v r) =
      witnessLastModeCompleteWordVacuum Γ τ κ ρ s (d := d) (r := r) u C b w := by
  intro K weight black
  let E : (Σ f : Fin (r + 1) → Fin (2*d),
      (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) ≃
      (Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d) :=
    { toFun := fun p i => ⟨p.1 i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (p.2 i)⟩
      invFun := fun p => ⟨fun i => (p i).1, fun i =>
        finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2⟩
      left_inv := by rintro ⟨f,y⟩; simp
      right_inv := by intro p; funext i; simp }
  rw [finiteVolumeBBFOrderPolynomial, map_sum, ← E.sum_comp, Fintype.sum_sigma]
  unfold witnessLastModeCompleteWordVacuum
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => ?_
  unfold witnessLastModeCompleteWordVacuumTerm
  let degree := fun i => (f i).val + 2
  let p (i : Fin (r + 1)) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
  let c := finiteVolumeBBFSiteWordCoefficient Γ τ K weight (d := d)
  have hcoord (i : Fin (r + 1)) :
      finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2 = y i :=
    (finiteVolumeBBFSiteWordCoordinates Γ _).apply_symm_apply _
  have hcoef (i : Fin (r + 1)) :
      c (p i) = ((degree i).factorial : ℂ)⁻¹ *
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val
          (fun j => black (y i j)) (fun j => (y i j).1) (fun j => (y i j).2) := by
    have h := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s u (p i)
    change c (p i) = ((degree i).factorial : ℂ)⁻¹ *
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val
          (fun j => black (finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2 j))
          (fun j => (finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2 j).1)
          (fun j => (finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2 j).2) at h
    rwa [hcoord] at h
  change grassmannScalarPart d (((r + 1).factorial : ℂ)⁻¹ •
    (∏ i, c (p i)) • _) = _
  rw [show E ⟨f,y⟩ = p from rfl]
  simp only [map_smul, smul_eq_mul]
  by_cases he : ∀ i, Even (degree i)
  · have hword : finiteVolumeBBFSiteWord ∘ p = fun i => List.ofFn (y i) := by
      funext i
      rw [Function.comp_apply, finiteVolumeBBFSiteWord, ite_eq_left (he i)]
      exact congrArg List.ofFn (hcoord i)
    rw [hword, finiteVolumeBBFWordPolynomial_ofFn C degree he y black b w v,
      witnessLastMode_wordVacuum_eq_fullSelection]
    · simp only [hcoef]
      rfl
    · intro i
      simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using he i
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hnot : ¬ InfraredBalancedLabels (p i).2.1 := by
      intro h
      obtain ⟨n, hn⟩ := infraredBalancedLabels_even _ h
      exact hi ⟨n, hn.trans (two_mul n)⟩
    have hc : c (p i) = 0 := by
      have hzero := hu (p i).1.val (fun j => ((p i).2.1 j, (p i).2.2.1 j))
        hnot (p i).2.2.2.1
      change _ * (finiteVolumeJetChartDecode Γ κ ρ s u _ _ _ * _) = 0
      rw [hzero, zero_mul, mul_zero]
    have hp : (∏ j, c (p j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hc
    have hz := (hcoef i).symm.trans hc
    rw [hp, zero_mul, mul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul, mul_zero]

/-- The signed complete-word formula applies to the actual grid shell
logarithm, including when the projection to the surviving modes varies
with the shell (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_gridVacuumOrder_eq_completeWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d m : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s : ℝ) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let Csite := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
    let ξ := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
    grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P read (r + 1)) =
      witnessLastModeCompleteWordVacuum Γ τ κ ρ s (d := d) (r := r) u Csite ξ ξ := by
  intro τ read C Csite ξ
  rw [witnessLastMode_gridVacuumOrder_eq_siteOrder Γ p θ hθ g grid site κ ρ s P u hu r]
  exact witnessLastMode_siteVacuumOrder_eq_completeWords Γ τ κ ρ s u Csite ξ ξ _ hu

end TiltedIsing.Impl.Transfer
