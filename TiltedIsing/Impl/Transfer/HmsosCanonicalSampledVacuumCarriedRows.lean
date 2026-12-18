-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCarryProfiles
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCountedOrders
import Mathlib.Tactic

/-! # The carried error of the full measured vacuum order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- One complete incoming degree, colour, and choice of marked input. -/
abbrev HmsosSampledVacuumChildProfile (d : ℕ) :=
  Bool × (Σ k : Fin d, Fin (2 * (k.val + 1)) → Bool)

private theorem vacuumCarry_sum_profiles {d r : ℕ} (F : (Fin (r + 1) → HmsosSampledVacuumChildProfile d) → ℝ) :
    (∑ mark : Fin (r + 1) → Bool with ∃ i, mark i,
      ∑ k : Fin (r + 1) → Fin d,
        ∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
          F (fun i => (mark i, ⟨k i, b i⟩))) =
      ∑ p : Fin (r + 1) → HmsosSampledVacuumChildProfile d with ∃ i, (p i).1, F p := by
  classical
  let e : (Σ _ : Fin (r + 1) → Bool,
      Σ k : Fin (r + 1) → Fin d, (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool) ≃
      (Fin (r + 1) → HmsosSampledVacuumChildProfile d) :=
    { toFun := fun ⟨mark, k, b⟩ i => (mark i, ⟨k i, b i⟩)
      invFun := fun p => ⟨fun i => (p i).1, fun i => (p i).2.1, fun i => (p i).2.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun p => funext fun i => by
        change ((p i).1, ⟨(p i).2.1, (p i).2.2⟩) = p i
        rcases p i with ⟨_, _, _⟩
        rfl }
  rw [Finset.sum_filter, Finset.sum_filter, ← e.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro mark _
  by_cases hm : ∃ i, mark i
  · simp only [Equiv.coe_fn_mk, e, ite_eq_left hm]
    exact (Fintype.sum_sigma (fun x : Σ k : Fin (r + 1) → Fin d,
      (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool =>
        F (fun i => (mark i, ⟨x.1 i, x.2 i⟩)))).symm
  · simp only [Equiv.coe_fn_mk, e, ite_eq_right hm, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Compare the exact two sampled vacuum increments at a common shell
covariance. The ordinary discrepancy has an additional marked mass,
while the marked discrepancy is linear. All complete degrees and
colours are summed, including the contracted unary order
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumCarriedOrder_le_of_childMasses
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d)
    (j : ℕ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {κ ρ s c Λ : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hΛ : 0 ≤ Λ)
    {ω σ : ℝ} (hω : 0 ≤ ω) (hσ : 0 < σ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    (U V : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) (hV : WitnessGridChartBalanced V)
    (K P : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : JetLeg × Q[Γ] → H) :
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    (∀ l m, u l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ ω σ t ≤ Λ) →
    (∀ l m, σ ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ ω σ t) ≤ Λ) →
    let first (p : HmsosSampledVacuumChildProfile d) := hmsosSampledShell_vacuumColourChild Γ ρ s p.2.1 p.2.2 (fun w =>
      hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (p.1, w))
    let second (p : HmsosSampledVacuumChildProfile d) := hmsosSampledShell_vacuumColourChild Γ ρ s p.2.1 p.2.2 (fun w =>
      hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s V P (p.1, w))
    ∀ (mass diff : HmsosSampledVacuumChildProfile d → ℝ),
    (∀ p, 0 ≤ mass p) → (∀ p, 0 ≤ diff p) →
    (∀ p, hmsosSampledShell_vacuumChildMass Γ ω σ p.1 0 (first p) ≤ mass p) →
    (∀ p, hmsosSampledShell_vacuumChildMass Γ ω σ p.1 0 (second p) ≤ mass p) →
    (∀ p, hmsosSampledShell_vacuumChildMass Γ ω σ p.1 0 (first p - second p) ≤ diff p) →
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s
    let M := ∑ p, mass p
    let M₁ := ∑ p, if p.1 then mass p else 0
    let D₁ := ∑ p, if p.1 then diff p else 0
    let D₀ := ∑ p, if p.1 then 0 else diff p
    ∀ r : ℕ, ‖(row U K r - row U 0 r) - (row V P r - row V 0 r)‖ ≤
      (((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r) *
        (((r + 1 : ℕ) : ℝ) * (D₁ * M ^ r + (r : ℝ) * (D₀ * M₁ * M ^ (r - 1)))) := by
  classical
  intro u hGram hA hB hp hm first second mass diff hmass hdiff hfirst hsecond hDiff row M M₁ D₁ D₀ r
  let J := Fin (r + 1)
  let block (F : (p : HmsosSampledVacuumChildProfile d) →
        (Fin (2 * (p.2.1.val + 1)) → JetLeg × Q[Γ]) → ℂ)
      (mark : J → Bool) (k : J → Fin d) (b : (i : J) → Fin (2 * ((k i).val + 1)) → Bool) :=
    ∑ y, hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c
      (fun i => F (mark i, ⟨k i, b i⟩)) y
  let branch := ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r
  have hbranch : 0 ≤ branch := by
    dsimp only [branch, witnessLastModeVacuumBranching]
    split_ifs <;> positivity
  have htrans (l m : JetLeg × Q[Γ]) : u l m = u (l.1, l.2 - m.2) (m.1, 0) := by
    simp only [u, finiteVolumeJetBBFUnitPairing, sub_zero]
  let repl (p : J → HmsosSampledVacuumChildProfile d) :=
    ∑ i, ∏ j, if j = i then diff (p j) else mass (p j)
  have hBlock (mark : J → Bool) (hmark : ∃ i, mark i) (k : J → Fin d)
      (b : (i : J) → Fin (2 * ((k i).val + 1)) → Bool) :
      ‖block first mark k b - block second mark k b‖ ≤ branch * repl (fun i => (mark i, ⟨k i, b i⟩)) := by
    let p (i : J) : HmsosSampledVacuumChildProfile d := (mark i, ⟨k i, b i⟩)
    have hOne {X : FiniteVolumeJetChart Γ} {Y : HmsosSampledShellAbsoluteWord Γ d → ℂ}
        (i : J) (hi : ¬ mark i) y t :
        let F := hmsosSampledShell_vacuumColourChild Γ ρ s (k i) (b i)
          (fun w => hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s X Y (mark i, w))
        F (fun l => ((y l).1, (y l).2 + t)) = F y := by
      have hfalse : mark i = false := Bool.eq_false_iff.mpr hi
      simp only [hfalse]
      exact hmsosSampledShell_vacuumColourChild_ordinary_translate Γ τ κ ρ s X Y (k i) (b i) y t
    refine (hmsosSampledShell_vacuumColourEngineering_carry_le Γ k b mark hmark
      u htrans hω hσ hΛ hρ hc.le hReserve A B hGram hA hB hp hm
      (fun i => first (p i)) (fun i => second (p i)) (fun i hi => hOne i hi) (fun i hi => hOne i hi)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hbranch
    apply Finset.sum_le_sum
    intro i _
    apply Finset.prod_le_prod₀
    · intro j _
      exact hmsosSampledShell_vacuumChildMass_nonneg Γ ω σ _ _ _
    · intro j _
      by_cases hj : j = i
      · subst j
        simp only [ite_eq_right (lt_irrefl i), ite_eq_left rfl, ite_true]
        change hmsosSampledShell_vacuumChildMass Γ ω σ (p i).1 0
          (first (p i) - second (p i)) ≤ diff (p i)
        exact hDiff (p i)
      · by_cases hj' : j < i
        · simpa only [ite_eq_left hj', ite_eq_right hj] using hfirst (p j)
        · simpa only [ite_eq_right hj', ite_eq_right hj] using hsecond (p j)
  have hRow (X : FiniteVolumeJetChart Γ) (Y : HmsosSampledShellAbsoluteWord Γ d → ℂ)
      (hX : WitnessGridChartBalanced X) :
      row X Y r - row X 0 r =
        ∑ mark : J → Bool with ∃ i, mark i,
          ∑ k, ∑ b, block (fun p => hmsosSampledShell_vacuumColourChild Γ ρ s p.2.1 p.2.2
            (fun w => hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s X Y (p.1, w))) mark k b :=
    hmsosSampledShell_gridVacuumRow_sub_eq_colourEngineering Γ τ hτ grid site G j g hg
      κ ρ s c hρ hs hc X hX Y r
  have hRows : (row U K r - row U 0 r) - (row V P r - row V 0 r) =
      ∑ mark : J → Bool with ∃ i, mark i, ∑ k, ∑ b,
        (block first mark k b - block second mark k b) := by
    rw [hRow U K hU, hRow V P hV]
    simp only [first, second, Finset.sum_sub_distrib]
  rw [hRows]
  calc
    _ ≤ ∑ mark : J → Bool with ∃ i, mark i, ∑ k, ∑ b,
        branch * repl (fun i => (mark i, ⟨k i, b i⟩)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun mark hmark =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
            hBlock mark (Finset.mem_filter.mp hmark).2 k b)))
    _ = branch * ∑ p : J → HmsosSampledVacuumChildProfile d with ∃ i, (p i).1, repl p := by
      simp only [← Finset.mul_sum]
      rw [vacuumCarry_sum_profiles repl]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hmsosSampledShell_vacuumCarryProfiles_le Prod.fst mass diff hmass hdiff) hbranch

end TiltedIsing.Impl.Transfer

end
