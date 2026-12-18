-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellVacuumRows
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedMeasuredInputs
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumCompleteWords
import Mathlib.Tactic

/-! # Fully contracted marked words in the physical sampled vacuum row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledVacuum_orderPolynomial_reindex_support
    {X I I' : Type*} [Fintype I] [Fintype I'] {m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (word : I → List X) (c : I → ℂ)
    (black : X → Bool) (b w : X → Fin m) (v : X → GeneratorSpace d)
    (r : ℕ) (e : I' ↪ I) (hzero : ∀ i ∉ Set.range e, c i = 0) :
    finiteVolumeBBFOrderPolynomial C word c black b w v r =
      finiteVolumeBBFOrderPolynomial C (word ∘ e) (c ∘ e) black b w v r := by
  classical
  unfold finiteVolumeBBFOrderPolynomial
  let E : (Fin (r + 1) → I') ↪ (Fin (r + 1) → I) :=
    ⟨fun p => e ∘ p, fun p q h => funext fun i => e.injective (congrFun h i)⟩
  let items := Finset.univ.map E
  refine (Eq.symm (Finset.sum_subset (Finset.subset_univ items) ?_)).trans ?_
  · intro p _ hp
    have hbad : ∃ i, p i ∉ Set.range e := by
      by_contra! h
      choose a ha using h
      exact hp (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, funext ha⟩)
    obtain ⟨i, hi⟩ := hbad
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hzero (p i) hi), zero_smul, smul_zero]
  · rw [Finset.sum_map]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The vacuum uses the same complete-word input coefficients as the
positive-degree orders. Odd ordinary words have zero coefficient.
The empty output is read with the same numbered covariance, with no
field multiplier (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumRow_eq_completeInputs
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ) :
    let cov : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
      ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) * G.eigenvalue j a *
        finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
    let c := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U K r =
      grassmannScalarPart d (finiteVolumeBBFOrderPolynomial cov
        (fun p => List.ofFn p.2.2) c black slot slot (fun _ => 0) r) := by
  classical
  intro cov black slot c
  let W := HmsosSampledShellAbsoluteWord Γ d
  let I := FiniteVolumeBBFSiteWordIndex Γ d
  let I' := {a : I // Even (a.1.val + 2)}
  let F : Bool × W ≃ I' ⊕ W := hmsosSampledShell_mixedInputWordEquiv Γ d
  let toInput : I' ⊕ W → I ⊕ W := Sum.map Subtype.val id
  let e : Bool × W ↪ I ⊕ W :=
    ⟨toInput ∘ F, (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩).comp F.injective⟩
  let word : I ⊕ W → List (JetLeg × Q[Γ]) :=
    Sum.elim finiteVolumeBBFSiteWord (fun i => List.ofFn i.2)
  let ordinary := finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
    (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) (d := d)
  let coef : I ⊕ W → ℂ := Sum.elim ordinary K
  have hzero (x : I ⊕ W) (hx : x ∉ Set.range e) : coef x = 0 := by
    cases x with
    | inl i =>
      have hodd : ¬ Even (i.1.val + 2) := fun h =>
        hx ⟨F.symm (Sum.inl ⟨i, h⟩), by
          change toInput (F (F.symm (Sum.inl ⟨i, h⟩))) = Sum.inl i
          rw [F.apply_symm_apply]; rfl⟩
      have hbal : ¬ InfraredBalancedLabels i.2.1 := by
        intro h
        obtain ⟨m, hm⟩ := infraredBalancedLabels_even i.2.1 h
        exact hodd ⟨m, by omega⟩
      have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
        i.1.val (fun k => (i.2.1 k, i.2.2.1 k)) hbal i.2.2.2.1
      simp [coef, ordinary, finiteVolumeBBFSiteWordCoefficient, hz]
    | inr i =>
      exact (hx ⟨F.symm (Sum.inr i), by
        change toInput (F (F.symm (Sum.inr i))) = Sum.inr i
        rw [F.apply_symm_apply]; rfl⟩).elim
  have hw : word ∘ e = fun (p : Bool × W) => List.ofFn p.2.2 := by
    funext p
    rcases p with ⟨b, q⟩
    cases b
    · exact hmsosSampledShell_evenOrdinaryWordEquiv_word Γ q
    · rfl
  have hc : coef ∘ e = c := by
    funext p
    rcases p with ⟨b, q⟩
    cases b <;> rfl
  change grassmannScalarPart d (finiteVolumeBBFOrderPolynomial cov word coef black slot slot
    (fun _ => 0) r) = _
  rw [sampledVacuum_orderPolynomial_reindex_support cov word coef black slot slot
    (fun _ => 0) r e hzero, hw, hc]

set_option backward.isDefEq.respectTransparency false in
/-- The measured scalar increment is a sum of fully contracted words
with at least one marked child. The unmarked tuples cancel before
taking a norm. The sole remaining selection contracts all slots, so
the two vacuum arity indices match (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumRow_sub_eq_markedCumulants
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ) :
    let cov : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
      ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) * G.eigenvalue j a *
        finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
    let c := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    let row k := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U k r
    row K - row 0 =
      ∑ p : (Fin (r + 1) → Bool × HmsosSampledShellAbsoluteWord Γ d) with ∃ i, (p i).1,
        let words i := List.ofFn (p i).2.2
        let a := firstTreeInputWordFamily words
        let b := slot ∘ firstTreeInputSlotLabel words
        let role := firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) Finset.univ
        let f := firstTreeRoleCount role .external
        let q := firstTreeRoleCount role .fastBlack
        ((r + 1).factorial : ℂ)⁻¹ * (∏ i, c (p i)) *
          if h : firstTreeRoleCount role .fastWhite = q then
            let σ := firstTreeBalancedRoleEnum role h
            renormalizedVertexCumulant (firstTreeOccurrenceRelabel a σ)
              (cov.submatrix (fun i => b (σ (Fin.castAdd f (Fin.castAdd q i))))
                (fun i => b (σ (Fin.castAdd f (Fin.natAdd q i)))))
          else 0 := by
  classical
  intro cov black slot c row
  dsimp only [row]
  rw [hmsosSampledShell_gridVacuumRow_eq_completeInputs Γ τ grid site G j κ ρ s hρ hs U hU K r,
    hmsosSampledShell_gridVacuumRow_eq_completeInputs Γ τ grid site G j κ ρ s hρ hs U hU 0 r]
  simp only [finiteVolumeBBFOrderPolynomial, map_sum, map_smul, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.sum_filter, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro p _
  let words i := List.ofFn (p i).2.2
  let a := firstTreeInputWordFamily words
  let lab := firstTreeInputSlotLabel words
  let b := slot ∘ lab
  let scalar := grassmannScalarPart d
    (finiteVolumeBBFWordPolynomial cov a (black ∘ lab) b b (fun _ => 0))
  let c₀ := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U (0 : HmsosSampledShellAbsoluteWord Γ d → ℂ)
  let weight : ℂ := ((r + 1).factorial : ℂ)⁻¹
  change weight * (∏ i, c (p i)) * scalar - weight * (∏ i, c₀ (p i)) * scalar = _
  have heven : ∀ i, Even (a.words i).length := firstTreeInputWordFamily_even words (fun i => by
    rw [show (words i).length = 2 * ((p i).2.1.val + 1) from List.length_ofFn]
    exact ⟨(p i).2.1.val + 1, by omega⟩)
  have hscalar := witnessLastMode_wordVacuum_eq_fullSelection cov a heven
    (black ∘ lab) b b (fun _ => (0 : GeneratorSpace d))
  by_cases hm : ∃ i, (p i).1
  · obtain ⟨i, hi⟩ := hm
    have hz : (∏ k, c₀ (p k)) = 0 :=
      Finset.prod_eq_zero (f := fun k => c₀ (p k)) (Finset.mem_univ i)
        (by simp [c₀, hmsosSampledShell_completeInputCoefficient, hi])
    rw [hz, mul_zero, zero_mul, sub_zero, ite_eq_left ⟨i, hi⟩]
    dsimp only [scalar]
    rw [hscalar]
  · rw [ite_eq_right hm]
    have hprod : (∏ i, c (p i)) = ∏ i, c₀ (p i) := Finset.prod_congr rfl (fun i _ => by
      have hi : ¬ (p i).1 := fun h => hm ⟨i, h⟩
      simp [c, c₀, hmsosSampledShell_completeInputCoefficient, hi])
    rw [hprod, sub_self]

end TiltedIsing.Impl.Transfer
