-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedMass

/-! # Engineering conversion of the mixed lift mass on the receiving chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The sourced half-scale output weight applied to a normalized unit BBF
coefficient, with the field rescaling and the arity factorial restored. -/
theorem sourcedBBFOutputFactor_weighted_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (e : Fin m → Q[Γ])
    (σ κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (α : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → Q[Γ]) (J : ℂ) :
    let O := (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
      (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
        (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹
    sourcedJetChartWeight Γ e σ κ ρ (s / 2) ⟨n, α, y⟩ * ‖O * J‖ ≤
      (4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
        (Real.sqrt cΓ / ρ) ^ (2 * q)) *
        ((s / 2) ^ (2 - σ) * (s ^ 2)⁻¹ *
          Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e y)))) *
        (‖J‖ / ((n + 2).factorial : ℝ)) := by
  intro O
  let f := n + 2
  let D := quotientTupleDiameter Γ (Sum.elim e y)
  let W (t : ℝ) := Real.exp (κ * Real.sqrt (t * D))
  let P := (s / 2) ^ (2 - σ)
  let c := (((ρ ^ (2 * q + f) * (Real.sqrt s) ^ (2 * q + f) : ℝ) : ℂ) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)
  have hc : c ≠ 0 := by
    dsimp [c]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hg : (((cΓ * s : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')
    exact mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ (inv_ne_zero hg)))
      (pow_ne_zero _ hsc)
  let z := c⁻¹ * J
  have hz : c * z = J := by dsimp [z]; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hpos : 0 ≤ D := quotientTupleDiameter_nonneg Γ _
  have hspatial : W (s / 2) ≤ W s := by
    unfold W
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith) hpos)) hκ
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨k, hk⟩ := heven
  have hf : f = 2 * k := by dsimp [f]; omega
  have hhalf : f / 2 = k := by omega
  have hbound := jetKernelOneStep_engineering_jet_le (r + 1) q k (jetWordOrder α)
    ρ s cΓ ζ z hρ hs hcΓ hζ
  rw [← hf] at hbound
  change _ ≤ _ * (s ^ 2)⁻¹ * ‖c * z‖ at hbound
  rw [hz, ← hhalf] at hbound
  have hn : ‖O * J‖ =
      ‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖ := by
    simp only [O, norm_mul, z, c, f, mul_assoc]
  let C := 4 / ((r + 1).factorial : ℝ) *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ f * (Real.sqrt cΓ / ρ) ^ (2 * q)
  rw [hn]
  simp only [sourcedJetChartWeight]
  change (ρ ^ f * (s / 2) ^ (((n : ℝ) + 2) / 2 - σ) / (f.factorial : ℝ) *
    ((s / 2) ^ jetWordOrder α * W (s / 2))) *
      (‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖) ≤
    C * (P * (s ^ 2)⁻¹ * W s) * (‖J‖ / (f.factorial : ℝ))
  have hcast : (f : ℝ) = (n : ℝ) + 2 := by simp [f]
  rw [← hcast]
  have hsplit : (s / 2) ^ ((f : ℝ) / 2 - σ) = (s / 2) ^ ((f : ℝ) / 2 - 2) * P := by
    dsimp [P]
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [hsplit]
  calc
    _ = (W (s / 2) / (f.factorial : ℝ)) * P *
        ((ρ ^ f * (s / 2) ^ ((f : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (f / 2)‖ *
          ‖((r + 1).factorial : ℂ)⁻¹‖) * (s / 2) ^ jetWordOrder α * ‖z‖) := by ring
    _ ≤ (W s / (f.factorial : ℝ)) * P * (C * (s ^ 2)⁻¹ * ‖J‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hspatial (by positivity)) hP) hbound
        (by positivity) (by dsimp [W]; positivity)
    _ = _ := by ring

/-- Transport the complete-word defect mass to the half-scale sourced chart.
The output factorial cancels the chart's factorial, leaving one incoming
factorial per child. A reserve (t) is kept on both sides of the conversion. -/
theorem sourcedBBFChart_norm_le_of_weighted_word_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (σ κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (F : (Fin (q + q + (n + 2)) → JetLeg × Q[Γ]) → ℂ)
    (t B : ℝ) (ht : 0 ≤ t) :
    let W (y : Fin (n + 2) → Q[Γ]) := (s ^ 2)⁻¹ *
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e y)))
    let U (α : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → Q[Γ]) :=
      jetKernelOneStepDatumNormalization a * ∑ z : Fin (q + q) → JetLeg × Q[Γ],
        F (Fin.append z (fun j => (α j, y j)))
    let P (α : Fin (n + 2) → JetLeg) :=
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
          (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹
    (∑ w : Fin (q + q + (n + 2)) → JetLeg × Q[Γ],
      t * W (fun j => (w (Fin.natAdd (q + q) j)).2) * ‖F w‖) ≤ B →
    t * ‖sourcedJetChartOfDegree Γ e σ κ ρ (s / 2) hρ (by positivity) n
      (fun α y => P α * U α y)‖ ≤
      ((4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
        (Real.sqrt cΓ / ρ) ^ (2 * q) * (s / 2) ^ (2 - σ)) /
        ∏ i, ((a.words i).length.factorial : ℝ)) * B := by
  intro W U P hB
  let A := 4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
    (Real.sqrt cΓ / ρ) ^ (2 * q) * (s / 2) ^ (2 - σ)
  let M := ∏ i, ((a.words i).length.factorial : ℝ)
  have hM : 0 < M := Finset.prod_pos (fun _ _ => by positivity)
  have hA : 0 ≤ A / M := by dsimp only [A]; positivity
  have hfac : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hd : ‖jetKernelOneStepDatumNormalization a‖ = ((n + 2).factorial : ℝ) / M := by
    simp only [M, jetKernelOneStepDatumNormalization, norm_div, norm_prod, Complex.norm_natCast]
  let Z := Fin (q + q) → JetLeg × Q[Γ]
  let T := (Fin (n + 2) → JetLeg) × (Fin (n + 2) → Q[Γ])
  let E := (Equiv.prodComm T Z).trans
    ((Equiv.prodCongrRight (fun _ => (Equiv.arrowProdEquivProdArrow (Fin (n + 2))
      (fun _ => JetLeg) (fun _ => Q[Γ])).symm)).trans (Fin.appendEquiv (q + q) (n + 2)))
  let H (w : Fin (q + q + (n + 2)) → JetLeg × Q[Γ]) :=
    t * W (fun j => (w (Fin.natAdd (q + q) j)).2) * ‖F w‖
  have hsum : (∑ α : Fin (n + 2) → JetLeg, ∑ y : Fin (n + 2) → Q[Γ],
      ∑ z : Z, t * W y * ‖F (Fin.append z (fun j => (α j, y j)))‖) = ∑ w, H w := by
    rw [← E.sum_comp H, Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    change t * W y * ‖F (Fin.append z (fun j => (α j, y j)))‖ =
      H (Fin.append z (fun j => (α j, y j)))
    simp only [H, Fin.append_right]
  rw [sourcedJetChartOfDegree_norm, Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hA)
  change _ ≤ (A / M) * ∑ w, H w
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hv := sourcedBBFOutputFactor_weighted_le Γ e σ κ ρ s cΓ hκ hρ hs hcΓ ζ hζ
    (r := r) (q := q) heven α y (U α y)
  have hcoord := mul_le_mul_of_nonneg_left hv ht
  let f (z : Z) := F (Fin.append z (fun j => (α j, y j)))
  change _ ≤ (A / M) * ∑ z, t * W y * ‖f z‖
  refine hcoord.trans ?_
  have heq : t * ((4 / ((r + 1).factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
      (Real.sqrt cΓ / ρ) ^ (2 * q)) *
      ((s / 2) ^ (2 - σ) * (s ^ 2)⁻¹ *
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e y)))) *
      (‖U α y‖ / ((n + 2).factorial : ℝ))) =
      (A / M) * (t * W y) * ‖∑ z, f z‖ := by
    simp only [U, norm_mul, hd, W, A, f]
    field_simp [hM.ne', hfac]
    ring
  rw [heq, ← Finset.mul_sum, mul_assoc (A / M)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg ht (by dsimp only [W]; positivity))) hA

end TiltedIsing.Impl.RG
