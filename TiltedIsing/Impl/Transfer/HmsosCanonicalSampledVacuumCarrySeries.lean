-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCarriedRows
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarWord
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumPhysicalChildMass
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Sum of the carried vacuum orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem vacuumCarry_order_majorant
    {Λ M D₁ D₀ M₁ : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hSmall : Λ * M ≤ 1)
    (hD₁ : 0 ≤ D₁) (hD₀ : 0 ≤ D₀) (hM₁ : 0 ≤ M₁) (r : ℕ) :
    (((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r) *
        (((r + 1 : ℕ) : ℝ) * (D₁ * M ^ r + (r : ℝ) * (D₀ * M₁ * M ^ (r - 1)))) ≤
      ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r * (D₁ + Λ * D₀ * M₁) := by
  cases r with
  | zero =>
    simp only [witnessLastModeVacuumBranching, Nat.cast_zero, ite_true, Nat.cast_one,
      pow_zero, mul_one, zero_mul, add_zero, zero_add, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hΛ hD₀) hM₁)
  | succ r =>
    let k := (r + 1 : ℕ)
    have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos r
    have hkPos : 0 < (k : ℝ) := zero_lt_one.trans_le hk
    have hkNext : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hInv : (k : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hkPos).mpr hk
    have hHalfInv : (1 / 2 : ℝ) * (k : ℝ)⁻¹ ≤ 1 :=
      (mul_le_of_le_one_right (by norm_num) hInv).trans (by norm_num)
    have hOne (n : ℕ) : (Λ * M) ^ n ≤ 1 := pow_le_one₀ (mul_nonneg hΛ hM) hSmall
    let B := ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k
    change (((k + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ k) *
      (((k + 1 : ℕ) : ℝ) * (D₁ * M ^ k + (k : ℝ) * (D₀ * M₁ * M ^ (k - 1)))) ≤
      B * (D₁ + Λ * D₀ * M₁)
    have hK : k ≠ 0 := Nat.succ_ne_zero r
    rw [witnessLastModeVacuumBranching, ite_eq_right hK]
    have hKSub : k - 1 = r := rfl
    have hPow : Λ ^ k = Λ ^ r * Λ := pow_succ Λ r
    have hCombine : (Λ * M) ^ k = Λ ^ k * M ^ k := mul_pow Λ M k
    have hOrdCombine : (Λ * M) ^ r = Λ ^ r * M ^ r := mul_pow Λ M r
    calc
      _ = B * (((1 / 2 : ℝ) * (k : ℝ)⁻¹ * (Λ * M) ^ k) * D₁ +
          ((1 / 2 : ℝ) * (Λ * M) ^ r) * (Λ * D₀ * M₁)) := by
        rw [hKSub, hCombine, hOrdCombine, pow_succ (1 / 2 : ℝ) k]
        dsimp only [B]
        push_cast
        have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hkPos.ne', hk']
        rw [hPow]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity [B])
        exact add_le_add (mul_le_of_le_one_left hD₁
          ((mul_le_of_le_one_right (by positivity) (hOne k)).trans hHalfInv))
          (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hΛ hD₀) hM₁)
            ((mul_le_of_le_one_right (by norm_num) (hOne r)).trans (by norm_num)))

/-- A uniform bound for every absolute prefix of the carried scalar
orders. The term containing an ordinary discrepancy keeps the marked
background mass from a separate child (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumCarryPrefix_le
    {Λ M D₁ D₀ M₁ : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hSmall : Λ * M ≤ 1)
    (hD₁ : 0 ≤ D₁) (hD₀ : 0 ≤ D₀) (hM₁ : 0 ≤ M₁) (f : ℕ → ℂ)
    (hf : ∀ r : ℕ, ‖f r‖ ≤
      (((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r) *
        (((r + 1 : ℕ) : ℝ) * (D₁ * M ^ r + (r : ℝ) * (D₀ * M₁ * M ^ (r - 1))))) :
    ∀ R : ℕ, (∑ r ∈ Finset.range R, ‖f r‖) ≤ 4 * (D₁ + Λ * D₀ * M₁) := by
  let A := D₁ + Λ * D₀ * M₁
  have hA : 0 ≤ A := add_nonneg hD₁ (mul_nonneg (mul_nonneg hΛ hD₀) hM₁)
  have hGeom : HasSum (fun r : ℕ => (r : ℝ) * (1 / 2 : ℝ) ^ r) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num) using 1
    norm_num
  have hSum : HasSum (fun r : ℕ => ((r : ℝ) + 1) * (1 / 2 : ℝ) ^ r * A) (4 * A) := by
    simpa only [add_mul, one_mul, show (2 : ℝ) + 2 = 4 by norm_num] using
      (hGeom.add hasSum_geometric_two).mul_right A
  intro R
  exact (Finset.sum_le_sum fun r _ => (hf r).trans (vacuumCarry_order_majorant hΛ hM hSmall
    hD₁ hD₀ hM₁ r)).trans ((hSum.summable.sum_le_tsum (Finset.range R) (fun r _ => by positivity)).trans_eq
      hSum.tsum_eq)

private theorem vacuumCarry_exponent_eq (w s σ t : ℝ) (hs : 0 < s) (hσ : 0 < σ) :
    (w * (Real.sqrt s / Real.sqrt σ)) * Real.sqrt (σ * t) = w * Real.sqrt (s * t) := by
  rw [Real.sqrt_mul hσ.le, Real.sqrt_mul hs.le, mul_assoc w, ← mul_assoc (Real.sqrt s / _),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hσ).ne']

private theorem vacuumCarry_rescale_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {w s σ P I : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hP : 0 < P) (hI : 0 < I)
    (hScale : σ ^ 2 = s ^ 2 * (P / I))
    (mark : Bool) {n : ℕ} (pin : Fin n) (K : (Fin n → JetLeg × Q[Γ]) → ℂ) :
    let w' := w * (Real.sqrt s / Real.sqrt σ)
    hmsosSampledShell_vacuumChildMass Γ w' σ mark pin K =
      (if mark then 1 else I / P) * hmsosSampledShell_vacuumChildMass Γ w s mark pin K := by
  intro w'
  have hW (x : Fin n → Q[Γ]) :
      finiteVolumeJetBBFPositionWeight Γ w' σ x = finiteVolumeJetBBFPositionWeight Γ w s x :=
    congrArg Real.exp (vacuumCarry_exponent_eq w s σ _ hs hσ)
  unfold hmsosSampledShell_vacuumChildMass
  simp_rw [hW]
  cases mark
  · simp only [Bool.false_eq_true, ite_false, hScale]
    have hInv : (s ^ 2 * (P / I))⁻¹ = I / P * (s ^ 2)⁻¹ := by
      field_simp [hs.ne', hP.ne', hI.ne']
    rw [hInv, mul_assoc]
  · simp only [ite_true, one_mul]

private theorem vacuumCarry_mass_mono
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {κ w s : ℝ} (hw : w ≤ κ)
    (mark : Bool) {n : ℕ} (pin : Fin n) (K : (Fin n → JetLeg × Q[Γ]) → ℂ) :
    hmsosSampledShell_vacuumChildMass Γ w s mark pin K ≤
      hmsosSampledShell_vacuumChildMass Γ κ s mark pin K := by
  unfold hmsosSampledShell_vacuumChildMass
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro y _
    let x := fun j => (y.val j).2
    have hW : finiteVolumeJetBBFPositionWeight Γ w s x ≤ finiteVolumeJetBBFPositionWeight Γ κ s x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))
    split_ifs
    · exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right hW (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  · split_ifs <;> positivity

set_option backward.isDefEq.respectTransparency false in
private theorem vacuumCarry_colour_sub
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d : ℕ} {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (U V : FiniteVolumeJetChart Γ) (K P : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (p : HmsosSampledVacuumChildProfile d) :
    let coeff (X : FiniteVolumeJetChart Γ) (Z : HmsosSampledShellAbsoluteWord Γ d → ℂ) :=
      hmsosSampledShell_vacuumColourChild Γ ρ s p.2.1 p.2.2 (fun w =>
        hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s X Z (p.1, w))
    coeff U K - coeff V P = coeff (U - V) (K - P) := by
  classical
  rcases p with ⟨m, k, b⟩
  intro F
  funext y
  cases m
  · simp only [Pi.sub_apply, F, hmsosSampledShell_vacuumColourChild_ordinary_eq_rescaled Γ τ κ ρ s hρ hs]
    unfold finiteVolumeBBFRescaledInput
    dsimp only
    split_ifs <;> simp only [lp.coeFn_sub, Pi.sub_apply, mul_sub, sub_mul, sub_self, mul_zero]
  · simp only [Pi.sub_apply, F, hmsosSampledShell_vacuumColourChild,
      hmsosSampledShell_completeInputCoefficient, ite_true]
    split_ifs <;> simp only [mul_sub, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- Sum the carried scalar orders at their physical scale using separate
point and integrated line costs. The change of spatial units affects
only the estimate. The measured covariance, chart and complete field
weights stay at the same shell (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumCarriedPrefix_le_of_separateLineBudgets
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d)
    (j : ℕ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {w κ ρ s c point integral : ℝ} (hw : 0 ≤ w) (hwκ : w ≤ κ)
    (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hp : 0 < point) (hi : 0 < integral)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    (U V : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) (hV : WitnessGridChartBalanced V)
    (K P : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : JetLeg × Q[Γ] → H) :
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    (∀ l m, u l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w s t ≤ point) →
    (∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w s t) ≤ integral) →
    let marked (F : HmsosSampledShellAbsoluteWord Γ d → ℂ) :=
      ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ w ρ s q * ‖F q‖
    point * (marked K + marked P) + integral * (‖U‖ + ‖V‖) ≤ 1 →
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s
    ∀ R : ℕ, (∑ r ∈ Finset.range R, ‖(row U K r - row U 0 r) - (row V P r - row V 0 r)‖) ≤
      4 * (marked (K - P) + integral * ‖U - V‖ * (marked K + marked P)) := by
  classical
  intro u hGram hA hB hpoint hline marked hSmall row R
  let σ := s * Real.sqrt (point / integral)
  let w' := w * (Real.sqrt s / Real.sqrt σ)
  have hσ : 0 < σ := mul_pos hs (Real.sqrt_pos.mpr (div_pos hp hi))
  have hw' : 0 ≤ w' := mul_nonneg hw (by positivity)
  have hσ₂ : σ ^ 2 = s ^ 2 * (point / integral) := by
    unfold σ
    rw [mul_pow, Real.sq_sqrt (div_nonneg hp.le hi.le)]
  have hLine (q : Q[Γ]) :
      finiteVolumeJetBBFLineWeight Γ w' σ q = finiteVolumeJetBBFLineWeight Γ w s q :=
    congrArg Real.exp (vacuumCarry_exponent_eq w s σ _ hs hσ)
  have hpoint' (l m : JetLeg) (t : Q[Γ]) :
      ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w' σ t ≤ point := by
    rw [hLine]
    exact hpoint l m t
  have hline' (l m : JetLeg) :
      σ ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w' σ t) ≤ point := by
    simp_rw [hLine]
    rw [hσ₂, mul_comm (s ^ 2), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hline l m) (div_nonneg hp.le hi.le)).trans_eq
      (div_mul_cancel₀ point hi.ne')
  let C (X : FiniteVolumeJetChart Γ) (Z : HmsosSampledShellAbsoluteWord Γ d → ℂ)
      (p : HmsosSampledVacuumChildProfile d) :=
    hmsosSampledShell_vacuumColourChild Γ ρ s p.2.1 p.2.2 (fun q =>
      hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s X Z (p.1, q))
  let profile (X : FiniteVolumeJetChart Γ) (Z : HmsosSampledShellAbsoluteWord Γ d → ℂ)
      (p : HmsosSampledVacuumChildProfile d) :=
    hmsosSampledShell_vacuumChildMass Γ w' σ p.1 0 (C X Z p)
  have hn X Z p : 0 ≤ profile X Z p :=
    hmsosSampledShell_vacuumChildMass_nonneg Γ w' σ p.1 0 (C X Z p)
  have hR (mark : Bool) {m : ℕ} (pin : Fin m) (F : (Fin m → JetLeg × Q[Γ]) → ℂ) :
      hmsosSampledShell_vacuumChildMass Γ w' σ mark pin F =
        (if mark then 1 else integral / point) * hmsosSampledShell_vacuumChildMass Γ w s mark pin F :=
    vacuumCarry_rescale_mass Γ hs hσ hp hi hσ₂ mark pin F
  have hMarked (X : FiniteVolumeJetChart Γ) (Z : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
      (∑ p : HmsosSampledVacuumChildProfile d, if p.1 then profile X Z p else 0) = marked Z := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_sigma]
    have hColour (k : Fin d) b : C X Z (true, ⟨k, b⟩) =
        hmsosSampledShell_vacuumColourChild Γ ρ s k b Z := by
      rfl
    simpa only [marked, profile, hColour,
      hR, ite_true, one_mul] using
      hmsosSampledShell_vacuumMarkedChildMass_sum Γ w ρ s hρ.le hs.le Z
  have hOrdinary (X : FiniteVolumeJetChart Γ) (Z : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
      (∑ p : HmsosSampledVacuumChildProfile d, if p.1 then 0 else profile X Z p) ≤
        (integral / point) * ‖X‖ := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_sigma]
    simp only [profile, hR, Bool.false_eq_true, ite_false,
      ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hi.le hp.le)
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ =>
      vacuumCarry_mass_mono Γ hwκ false 0 (C X Z (false, ⟨k, b⟩))).trans ?_
    exact hmsosSampledShell_vacuumOrdinaryChildMass_sum_le Γ τ hτ κ ρ s hρ hs X Z
  let mass (p : HmsosSampledVacuumChildProfile d) := profile U K p + profile V P p
  let diff (p : HmsosSampledVacuumChildProfile d) := profile (U - V) (K - P) p
  have hMass p : 0 ≤ mass p := add_nonneg (hn U K p) (hn V P p)
  let total := ∑ p, mass p
  let M₁ := ∑ p, if p.1 then mass p else 0
  let D₁ := ∑ p, if p.1 then diff p else 0
  let D₀ := ∑ p, if p.1 then 0 else diff p
  have hBkg : M₁ = marked K + marked P := by
    dsimp only [M₁, mass]
    simp only [ite_add_zero, Finset.sum_add_distrib, hMarked]
  have hTotal : point * total ≤ 1 := by
    have hSplit (X : FiniteVolumeJetChart Γ) (Z : HmsosSampledShellAbsoluteWord Γ d → ℂ) :
        (∑ p, profile X Z p) ≤ marked Z + (integral / point) * ‖X‖ := by
      rw [← hMarked X Z]
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl (hOrdinary X Z))
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by cases p.1 <;> simp)
    have hBound : total ≤ marked K + (integral / point) * ‖U‖ +
        (marked P + (integral / point) * ‖V‖) := by
      rw [show total = (∑ p, profile U K p) + ∑ p, profile V P p from Finset.sum_add_distrib]
      exact add_le_add (hSplit U K) (hSplit V P)
    refine (mul_le_mul_of_nonneg_left hBound hp.le).trans ?_
    rw [mul_add, mul_add, mul_add, ← mul_assoc point, ← mul_assoc point,
      mul_comm point (integral / point), div_mul_cancel₀ integral hp.ne']
    convert hSmall using 1; ring
  have hDiff (p) : hmsosSampledShell_vacuumChildMass Γ w' σ p.1 0 (C U K p - C V P p) ≤ diff p := by
    rw [vacuumCarry_colour_sub Γ τ hρ hs U V K P p]
  let f r := (row U K r - row U 0 r) - (row V P r - row V 0 r)
  have hBound := hmsosSampledShell_vacuumCarriedOrder_le_of_childMasses Γ τ hτ grid site G j g hg
    hρ hs hc hp.le hw' hσ hReserve U V hU hV K P A B hGram hA hB hpoint' hline' mass diff hMass
      (hn _ _) (fun p => le_add_of_nonneg_right (hn _ _ p))
        (fun p => le_add_of_nonneg_left (hn _ _ p)) hDiff
  have hNorm := hmsosSampledShell_vacuumCarryPrefix_le hp.le
    (Finset.sum_nonneg fun p _ => hMass p) hTotal
    (Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact hn _ _ p | exact le_rfl)
    (Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact hn _ _ p | exact le_rfl)
    (Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact hMass p | exact le_rfl) f hBound R
  change _ ≤ 4 * (D₁ + point * D₀ * M₁) at hNorm
  refine hNorm.trans ?_
  have hD : point * D₀ ≤ integral * ‖U - V‖ := by
    refine (mul_le_mul_of_nonneg_left (hOrdinary (U - V) (K - P)) hp.le).trans_eq ?_
    rw [← mul_assoc, mul_comm point, div_mul_cancel₀ integral hp.ne']
  rw [hBkg, show D₁ = marked (K - P) from hMarked _ _]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD
    (show 0 ≤ marked K + marked P from hBkg ▸
      Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact hMass p | exact le_rfl))) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- Separate point and integrated smallness implies absolute convergence
of the original measured sourced and ordinary vacuum orders
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledShell_vacuumOrders_of_separateLineBudgets
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d)
    (j : ℕ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {w κ ρ s c point integral : ℝ} (hw : 0 ≤ w) (hwκ : w ≤ κ)
    (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hp : 0 < point) (hi : 0 < integral)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : JetLeg × Q[Γ] → H) :
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    (∀ l m, u l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w s t ≤ point) →
    (∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w s t) ≤ integral) →
    point * (∑ q, hmsosSampledFiniteMixed_spatialWeight Γ w ρ s q * ‖K q‖) + integral * ‖U‖ ≤ 1 →
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    Summable (fun r => ‖row 0 r‖) →
    Summable (fun r => ‖row K r‖) ∧ Summable (fun r => ‖row 0 r‖) := by
  classical
  intro u hGram hA hB hpoint hline hSmall row hZero
  have hBal : WitnessGridChartBalanced (0 : FiniteVolumeJetChart Γ) := fun _ _ _ _ => rfl
  let marked (F : HmsosSampledShellAbsoluteWord Γ d → ℂ) :=
    ∑ q, hmsosSampledFiniteMixed_spatialWeight Γ w ρ s q * ‖F q‖
  have hMarked0 : marked 0 = 0 := by simp only [marked, Pi.zero_apply, norm_zero, mul_zero, Finset.sum_const_zero]
  have hSmall' : point * (marked K + marked 0) + integral * (‖U‖ + ‖(0 : FiniteVolumeJetChart Γ)‖) ≤ 1 := by
    simpa only [hMarked0, norm_zero, add_zero] using hSmall
  have hCarry := hmsosSampledShell_vacuumCarriedPrefix_le_of_separateLineBudgets Γ τ hτ grid site G j g hg
    hw hwκ hρ hs hc hp hi hReserve U 0 hU hBal K 0 A B hGram hA hB hpoint hline hSmall'
  have hPrefix (R : ℕ) : (∑ r ∈ Finset.range R, ‖row K r - row 0 r‖) ≤
      4 * (marked K + integral * ‖U‖ * marked K) := by
    simpa only [row, marked, sub_zero, sub_self, Pi.zero_apply, norm_zero,
      mul_zero, Finset.sum_const_zero, add_zero] using hCarry R
  have hAbs := summable_of_sum_range_le (fun r => norm_nonneg (row K r - row 0 r)) hPrefix
  exact ⟨(hAbs.add hZero).of_nonneg_of_le (fun r => norm_nonneg (row K r))
    (fun r => norm_le_norm_sub_add (row K r) (row 0 r)), hZero⟩

end TiltedIsing.Impl.Transfer

end
