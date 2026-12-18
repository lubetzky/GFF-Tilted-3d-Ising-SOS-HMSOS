-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourCount
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedInputWords
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Convergence from counted marked vacuum orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledVacuum_childProducts_le
    {d r : ℕ} (M : Bool → (k : Fin d) → (Fin (2 * (k.val + 1)) → Bool) → ℝ)
    (hM : ∀ b k c, 0 ≤ M b k c) :
    (∑ mark : Fin (r + 1) → Bool with ∃ i, mark i,
      ∑ k : Fin (r + 1) → Fin d,
        ∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
          ∏ i, M (mark i) (k i) (b i)) ≤
    (∑ a : Bool, ∑ k, ∑ b, M a k b) ^ (r + 1) := by
  classical
  let F (mark : Fin (r + 1) → Bool) :=
    ∑ k : Fin (r + 1) → Fin d,
      ∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
        ∏ i, M (mark i) (k i) (b i)
  have hF (mark : Fin (r + 1) → Bool) : 0 ≤ F mark :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ =>
      Finset.prod_nonneg fun i _ => hM (mark i) (k i) (b i)
  calc
    _ ≤ ∑ mark, F mark :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun mark _ _ => hF mark)
    _ = _ := by
      have hcol (mark : Fin (r + 1) → Bool) (k : Fin (r + 1) → Fin d) :
          (∑ b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool,
            ∏ i, M (mark i) (k i) (b i)) =
          ∏ i, ∑ b, M (mark i) (k i) b :=
        (Fintype.prod_sum (fun i b => M (mark i) (k i) b)).symm
      have hdeg (mark : Fin (r + 1) → Bool) :
          (∑ k : Fin (r + 1) → Fin d, ∏ i, ∑ b, M (mark i) (k i) b) =
          ∏ i, ∑ k, ∑ b, M (mark i) k b :=
        (Fintype.prod_sum (fun i k => ∑ b, M (mark i) k b)).symm
      have hmark :
          (∑ mark : Fin (r + 1) → Bool, ∏ i, ∑ k, ∑ b, M (mark i) k b) =
          ∏ _ : Fin (r + 1), ∑ a : Bool, ∑ k, ∑ b, M a k b :=
        (Fintype.prod_sum (fun _ a => ∑ k, ∑ b, M a k b)).symm
      simp only [F, hcol, hdeg, hmark, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sampledVacuum_branching_mul_order_le
    {Λ X : ℝ} (hΛ : 0 ≤ Λ) (hX : 0 ≤ X) (hsmall : Λ * X ≤ 1) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r * X ^ (r + 1) ≤
      X * (1 / 2 : ℝ) ^ r := by
  by_cases hr : r = 0
  · subst r
    simp [witnessLastModeVacuumBranching]
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hrpos : 0 < (r : ℝ) := zero_lt_one.trans_le hr'
  have hrec : ((r : ℝ)⁻¹) ≤ 1 := by
    rw [inv_eq_one_div]
    exact (div_le_one hrpos).mpr hr'
  have hpow : (Λ * X) ^ r ≤ 1 := pow_le_one₀ (mul_nonneg hΛ hX) hsmall
  have hcancel : ((r + 1 : ℕ) : ℝ) * (1 / (((r + 1 : ℕ) : ℝ) * r)) = (r : ℝ)⁻¹ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hrpos.ne', h1]
  rw [witnessLastModeVacuumBranching, ite_eq_right hr]
  calc
    _ = (r : ℝ)⁻¹ * (Λ * X) ^ r * (X * (1 / 2 : ℝ) ^ (r + 1)) := by
      rw [← hcancel, mul_pow, pow_succ X]
      ring
    _ ≤ 1 * (X * (1 / 2 : ℝ) ^ (r + 1)) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hrec (pow_nonneg (mul_nonneg hΛ hX) _)).trans
          (by simpa only [one_mul] using hpow)) (by positivity)
    _ ≤ _ := by
      rw [one_mul, pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (by norm_num)) hX

set_option backward.isDefEq.respectTransparency false in
/-- The measured ordinary child is translation invariant in unit Gram
coordinates. Its site coefficient depends on the original relative
coordinates and the derivative labels (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumColourChild_ordinary_translate
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d : ℕ} (κ ρ s : ℝ)
    (U : FiniteVolumeJetChart Γ) (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool)
    (y : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ]) (t : Q[Γ]) :
    let C := hmsosSampledShell_vacuumColourChild Γ ρ s k b
      (fun w => hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (false, w))
    C (fun j => ((y j).1, (y j).2 + t)) = C y := by
  classical
  intro C
  let a := hmsosSampledShell_evenOrdinaryDegree d k
  let e := finCongr (hmsosSampledShell_evenOrdinaryDegree_length k)
  let Y := Fin (2 * (k.val + 1)) → JetLeg × Q[Γ]
  let index (x : Y) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨a.val, (finiteVolumeBBFSiteWordCoordinates Γ a.val.val).symm (x ∘ e.symm)⟩
  let raw := finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
    (fun l => (Fintype.card Q[Γ] : ℂ) / ((l + 2).factorial : ℂ)) (d := d)
  have hraw (x : Y) : hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K (false, ⟨k, x⟩) =
      raw (index x) := rfl
  let x : Y := fun j => ((y j).1, (y j).2 + t)
  have htrans : raw (index x) = raw (index y) := by
    simp only [raw, index, finiteVolumeBBFSiteWordCoefficient, finiteVolumeBBFSiteWordCoordinates,
      Equiv.symm_mk, Equiv.coe_fn_mk, Function.comp_apply, x, add_sub_add_right_eq_sub]
  have hw : hmsosSampledFiniteMixedWeight Γ s ρ ⟨k, x⟩ =
      hmsosSampledFiniteMixedWeight Γ s ρ ⟨k, y⟩ := rfl
  change C x = C y
  simp only [C, hmsosSampledShell_vacuumColourChild, hraw, htrans, hw]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Normal convergence of the actual sourced vacuum row from the
finite child-mass bound on that shell. Both clauses have the orientation
of `HmsosSampledFinitePhysicalShellSumsAt.vacuumOrders`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridVacuumOrders_of_colourMass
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
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    let coeff := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s U K
    let C (mark : Bool) (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool) :=
      hmsosSampledShell_vacuumColourChild Γ ρ s k b (fun w => coeff (mark, w))
    Λ * (∑ a : Bool, ∑ k, ∑ b, hmsosSampledShell_vacuumChildMass Γ κ s a 0 (C a k b)) ≤ 1 →
    Summable (fun r => ‖row 0 r‖) →
    Summable (fun r => ‖row K r‖) ∧ Summable (fun r => ‖row 0 r‖) := by
  classical
  intro u hGram hA hB hp hm row coeff C hsmall hzero
  have hC k b y t : C false k b (fun j => ((y j).1, (y j).2 + t)) = C false k b y :=
    hmsosSampledShell_vacuumColourChild_ordinary_translate Γ τ κ ρ s U K k b y t
  let M (a : Bool) (k : Fin d) (b : Fin (2 * (k.val + 1)) → Bool) :=
    hmsosSampledShell_vacuumChildMass Γ κ s a 0 (C a k b)
  have hM (a k b) : 0 ≤ M a k b := hmsosSampledShell_vacuumChildMass_nonneg Γ κ s a 0 (C a k b)
  let X := ∑ a : Bool, ∑ k, ∑ b, M a k b
  have hX : 0 ≤ X := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ => hM a k b
  have hpoint (r : ℕ) : ‖row K r - row 0 r‖ ≤ X * (1 / 2 : ℝ) ^ r := by
    have hCount := hmsosSampledShell_gridVacuumRow_sub_norm_le_colourMass Γ τ hτ grid site G j g hg
      hκ hρ hs hc hΛ hReserve U hU K r A B hGram hA hB hp hm hC
    have hreg : 0 ≤ ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r := by
      unfold witnessLastModeVacuumBranching
      split_ifs <;> positivity
    simp only [← Finset.mul_sum] at hCount
    exact hCount.trans ((mul_le_mul_of_nonneg_left (sampledVacuum_childProducts_le M hM) hreg).trans
      (sampledVacuum_branching_mul_order_le hΛ hX hsmall r))
  have hgeom : Summable (fun r : ℕ => X * (1 / 2 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left X
  have hinc := hgeom.of_nonneg_of_le (fun r => norm_nonneg (row K r - row 0 r)) hpoint
  have hbound (r : ℕ) : ‖row K r‖ ≤ ‖row K r - row 0 r‖ + ‖row 0 r‖ := by
    simpa only [sub_add_cancel] using norm_add_le (row K r - row 0 r) (row 0 r)
  exact ⟨(hinc.add hzero).of_nonneg_of_le (fun r => norm_nonneg (row K r)) hbound, hzero⟩

end TiltedIsing.Impl.Transfer
