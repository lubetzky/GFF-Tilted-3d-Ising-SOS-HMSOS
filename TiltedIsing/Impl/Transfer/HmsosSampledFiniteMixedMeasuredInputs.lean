-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedInputWords
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedWickRows
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Tactic

/-! # Complete-word form of the measured finite grid order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The ordinary and marked coefficients in the common complete-word
index, with the kinetic correction already included in the ordinary
chart. The marked coefficient is in the ordered polynomial convention. -/
@[expose] noncomputable def hmsosSampledShell_completeInputCoefficient
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {d : ℕ} (κ ρ s : ℝ) (U : FiniteVolumeJetChart Γ)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (p : Bool × HmsosSampledShellAbsoluteWord Γ d) : ℂ :=
  if p.1 then K p.2 else
    finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
      (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))
      (hmsosSampledShell_evenOrdinaryWordEquiv Γ d p.2).val

set_option backward.isDefEq.respectTransparency false in
/-- Change the actual measured row to the common complete-word input
chart. Odd ordinary degrees contribute zero by charge balance. The
ordinary and marked children now differ only in their coefficient
and in the Boolean marking the child (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridOrderRow_eq_completeInputs
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i l =>
      ∑ a, finiteVolumeBBFGridBlack Γ τ (site i) (grid a) * G.eigenvalue j a *
        finiteVolumeBBFGridWhite Γ τ (site l) (grid a)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let slot (x : JetLeg × Q[Γ]) := site.symm (finiteVolumeBBFSiteLeg Γ x)
    let coef := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ s U K r q =
      hmsosSampledShell_orderAbsoluteRow Γ C (fun p => List.ofFn p.2.2) coef black slot slot r q := by
  classical
  intro C black slot coef
  let ordinary := finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
    (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) (d := d)
  let W := HmsosSampledShellAbsoluteWord Γ d
  let I := FiniteVolumeBBFSiteWordIndex Γ d
  let I' := {a : I // Even (a.1.val + 2)}
  let F : Bool × W ≃ I' ⊕ W := hmsosSampledShell_mixedInputWordEquiv Γ d
  let toInput : I' ⊕ W → I ⊕ W := Sum.map Subtype.val id
  let word : I ⊕ W → List (JetLeg × Q[Γ]) :=
    Sum.elim finiteVolumeBBFSiteWord (fun i => List.ofFn i.2)
  let c : I ⊕ W → ℂ := Sum.elim ordinary K
  let e : Bool × W ↪ I ⊕ W :=
    ⟨toInput ∘ F, (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩).comp F.injective⟩
  have hzero (p : I ⊕ W) (hp : p ∉ Set.range e) : c p = 0 := by
    cases p with
    | inl i =>
      have hodd : ¬ Even (i.1.val + 2) := fun h =>
        hp ⟨F.symm (Sum.inl ⟨i, h⟩), by
          change toInput (F (F.symm (Sum.inl ⟨i, h⟩))) = Sum.inl i
          rw [F.apply_symm_apply]; rfl⟩
      have hbal : ¬ InfraredBalancedLabels i.2.1 := by
        intro h
        obtain ⟨m, hm⟩ := infraredBalancedLabels_even i.2.1 h
        exact hodd ⟨m, by omega⟩
      have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
        i.1.val (fun k => (i.2.1 k, i.2.2.1 k)) hbal i.2.2.2.1
      simp [c, ordinary, finiteVolumeBBFSiteWordCoefficient, hz]
    | inr i =>
      exact (hp ⟨F.symm (Sum.inr i), by
        change toInput (F (F.symm (Sum.inr i))) = Sum.inr i
        rw [F.apply_symm_apply]; rfl⟩).elim
  have hw : word ∘ e = fun (p : Bool × W) => List.ofFn p.2.2 := by
    funext p
    rcases p with ⟨b, q⟩
    cases b
    · exact hmsosSampledShell_evenOrdinaryWordEquiv_word Γ q
    · rfl
  have hc : c ∘ e = coef := by
    funext p
    rcases p with ⟨b, q⟩
    cases b <;> rfl
  change hmsosSampledShell_orderAbsoluteRow Γ C word c black slot slot r q = _
  rw [hmsosSampledShell_orderAbsoluteRow_reindex_support Γ C word c black slot slot r q e hzero, hw, hc]

/-- The site matrix in the measured grid row is the quotient covariance
of the same multiplier. This equality is usable before taking norms or
summing signed Wick choices (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_measuredCovariance_eq_gridPairing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (j : ℕ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    (a b : Fin n) :
    (∑ i, finiteVolumeBBFGridBlack Γ τ (site a) (grid i) * G.eigenvalue j i *
      finiteVolumeBBFGridWhite Γ τ (site b) (grid i)) =
      finiteVolumeBBFGridPairing Γ τ g (site a) (site b) := by
  rw [finiteVolumeBBFGridPairing_eq_sum Γ τ hτ]
  simp only [hg]
  exact grid.sum_comp (fun i => finiteVolumeBBFGridBlack Γ τ (site a) i *
    g i.1 (finiteVolumeBBFGridMomentum Γ τ i) * finiteVolumeBBFGridWhite Γ τ (site b) i)

end TiltedIsing.Impl.Transfer

end
