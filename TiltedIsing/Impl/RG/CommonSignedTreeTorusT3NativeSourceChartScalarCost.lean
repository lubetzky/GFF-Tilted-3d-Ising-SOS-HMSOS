-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumPhysicalChildMass
import Mathlib.Tactic

/-! # Retaining a sourced child in the centered scalar count -/

public section

namespace TiltedIsing.Impl.RG

open Transfer Classical
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem vacuumMarked_products
    {d r : ℕ} (M : Bool → (k : Fin d) → (Fin (2 * (k.val + 1)) → Bool) → ℝ) :
    let X a := ∑ k, ∑ b, M a k b
    (∑ mark : Fin (r + 1) → Bool with ∃ i, mark i,
      ∑ k : Fin (r + 1) → Fin d,
        ∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
          ∏ i, M (mark i) (k i) (b i)) = (X false + X true) ^ (r + 1) - X false ^ (r + 1) := by
  intro X
  have hMark (mark : Fin (r + 1) → Bool) :
      (∑ k : Fin (r + 1) → Fin d,
        ∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
          ∏ i, M (mark i) (k i) (b i)) = ∏ i, X (mark i) := by
    have hColour (k : Fin (r + 1) → Fin d) :
        (∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
          ∏ i, M (mark i) (k i) (b i)) =
          ∏ i, ∑ b, M (mark i) (k i) b :=
      (Fintype.prod_sum (fun i b => M (mark i) (k i) b)).symm
    simp_rw [hColour]
    exact (Fintype.prod_sum (fun i k => ∑ b, M (mark i) k b)).symm
  simp_rw [hMark]
  have hSplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (r + 1) → Bool)))
    (fun mark => ∃ i, mark i) (fun mark => ∏ i, X (mark i))
  have hComplement :
      Finset.univ.filter (fun mark : Fin (r + 1) → Bool => ¬∃ i, mark i) =
        {(fun _ : Fin (r + 1) => false)} := by
    ext mark
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_exists]
    exact ⟨fun h => funext fun i => Bool.eq_false_iff.mpr (h i),
      fun h i => by rw [h]; simp⟩
  rw [hComplement, Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hSplit
  rw [← Fintype.prod_sum (fun _ : Fin (r + 1) => X), Fintype.sum_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hSplit
  rw [add_comm (X true) (X false)] at hSplit
  exact eq_sub_of_add_eq hSplit

private theorem vacuumMarked_branch_le
    {Λ X Y : ℝ} (hΛ : 0 ≤ Λ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hsmall : Λ * (X + Y) ≤ 1) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r *
      ((X + Y) ^ (r + 1) - X ^ (r + 1)) ≤ Y * (1 / 2 : ℝ) ^ r := by
  by_cases hr : r = 0
  · subst r
    simp [witnessLastModeVacuumBranching]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hp : 0 < (r : ℝ) := zero_lt_one.trans_le hr1
  have hdiff := abs_pow_sub_pow_le (a := X + Y) (b := X) (n := r + 1)
  rw [add_sub_cancel_left, abs_of_nonneg hY, abs_of_nonneg (add_nonneg hX hY), abs_of_nonneg hX,
    max_eq_left (le_add_of_nonneg_right hY), Nat.add_sub_cancel] at hdiff
  have hbound := (le_abs_self _).trans hdiff
  have hBr : 0 ≤ witnessLastModeVacuumBranching Λ r := by
    rw [witnessLastModeVacuumBranching, ite_eq_right hr]
    positivity
  have hratio : ((r : ℝ) + 1) / r ≤ 2 :=
    (div_le_iff₀ hp).mpr (by linarith)
  have hpow : (Λ * (X + Y)) ^ r ≤ 1 := pow_le_one₀ (by positivity) hsmall
  calc
    _ ≤ ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r *
        (Y * ((r + 1 : ℕ) : ℝ) * (X + Y) ^ r) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((r : ℝ) + 1) / r * (Λ * (X + Y)) ^ r * (Y * (1 / 2 : ℝ) ^ (r + 1)) := by
      rw [witnessLastModeVacuumBranching, ite_eq_right hr, mul_pow, Nat.cast_succ]
      field_simp
    _ ≤ 2 * 1 * (Y * (1 / 2 : ℝ) ^ (r + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hratio hpow (by positivity) (by norm_num)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- At each vacuum order the centered scalar has the weighted mass of
a sourced child, including its area factor. The relative bulk mass
enters the smallness condition. -/
theorem hmsosSampledShell_gridVacuumRow_sub_norm_le_markedInputMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {κ ρ s c Λ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hΛ : 0 ≤ Λ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : JetLeg × Q[Γ] → H) :
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    (∀ l m, u l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    let Y := ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s q * ‖K q‖
    Λ * (‖U‖ + Y) ≤ 1 →
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    ∀ r, ‖row K r - row 0 r‖ ≤ Y * (1 / 2 : ℝ) ^ r := by
  intro u hGram hA hB hp hm Y hsmall row r
  let C (a : Bool) (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool) :=
    hmsosSampledShell_vacuumColourChild Γ ρ s k b (fun w =>
      hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (a, w))
  let M a (k : Fin d) b := hmsosSampledShell_vacuumChildMass Γ κ s a 0 (C a k b)
  let X a := ∑ k, ∑ b, M a k b
  have hMarked : X true = Y := by
    dsimp only [X, M, C, Y]
    simp only [hmsosSampledShell_completeInputCoefficient, ite_true]
    exact hmsosSampledShell_vacuumMarkedChildMass_sum Γ κ ρ s hρ.le hs.le K
  have hOrd : X false ≤ ‖U‖ :=
    hmsosSampledShell_vacuumOrdinaryChildMass_sum_le Γ τ hτ κ ρ s hρ hs U K
  have hX (a : Bool) : 0 ≤ X a :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ =>
      hmsosSampledShell_vacuumChildMass_nonneg ..
  have hCombined : Λ * (X false + X true) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add hOrd hMarked.le) hΛ).trans hsmall
  have h := hmsosSampledShell_gridVacuumRow_sub_norm_le_colourMass Γ τ hτ grid site G j g hg
    hκ hρ hs hc hΛ hReserve U hU K r A B hGram hA hB hp hm
    (fun k b y t => hmsosSampledShell_vacuumColourChild_ordinary_translate Γ τ κ ρ s U K k b y t)
  refine h.trans ?_
  simp_rw [← Finset.mul_sum]
  rw [vacuumMarked_products M]
  exact (vacuumMarked_branch_le hΛ (hX false) (hX true) hCombined r).trans_eq
    (congrArg (fun x => x * (1 / 2 : ℝ) ^ r) hMarked)

end TiltedIsing.Impl.RG
