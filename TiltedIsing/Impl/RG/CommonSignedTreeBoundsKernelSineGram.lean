-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLeaf
import Mathlib.Tactic

/-! # Displaced sine leaves in a residual Gram determinant -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped InnerProductSpace TensorProduct

/-- The lattice direction of a prescribed sine slope. -/
@[expose] def sineAxis (a : Fin 2) : Pt :=
  if a = 0 then (1, 0) else (0, 1)

theorem norm_jetShellSite_sineAxis (a : Fin 2) : ‖jetShellSite (sineAxis a)‖ = 1 := by
  fin_cases a <;> norm_num [sineAxis, jetShellSite, Complex.norm_def, Complex.normSq_apply]

/-- The real half central difference, with the unit complex factor omitted. -/
@[expose] noncomputable def sineCentral {H : Type*} [AddGroup H] [SMul ℝ H]
    (a : Fin 2) (U : Pt → H) (x : Pt) : H :=
  (2 : ℝ)⁻¹ • (U (x + sineAxis a) - U (x - sineAxis a))

/-- Pay one displacement from the primitive bound on the original vectors. -/
theorem norm_sineCentral_le_of_displacement {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (U : Pt → H) (a : Fin 2) (x : Pt) {R : ℝ}
    (hU : ∀ x y, ‖U x - U y‖ ≤ R * ‖jetShellSite x - jetShellSite y‖ * ‖U y‖) :
    ‖sineCentral a U x‖ ≤ R * ‖U x‖ := by
  let v := sineAxis a
  have hplus : jetShellSite (x + v) - jetShellSite x = jetShellSite v := by
    apply Complex.ext <;> simp [jetShellSite]
  have hminus : jetShellSite (x - v) - jetShellSite x = -jetShellSite v := by
    apply Complex.ext <;> simp [jetShellSite]
  have hp := hU (x + v) x
  have hm := hU (x - v) x
  rw [hplus, norm_jetShellSite_sineAxis, mul_one] at hp
  rw [hminus, norm_neg, norm_jetShellSite_sineAxis, mul_one] at hm
  change ‖(2 : ℝ)⁻¹ • (U (x + v) - U (x - v))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  have ht : ‖U (x + v) - U (x - v)‖ ≤ ‖U (x + v) - U x‖ + ‖U (x - v) - U x‖ := by
    rw [norm_sub_rev (U (x - v)) (U x)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc
    _ ≤ (2 : ℝ)⁻¹ * (‖U (x + v) - U x‖ + ‖U (x - v) - U x‖) :=
      mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ (2 : ℝ)⁻¹ * (R * ‖U x‖ + R * ‖U x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hm) (by norm_num)
    _ = _ := by ring

/-- Independent shifts on both sides of one Gram entry give its mixed difference. -/
theorem inner_sineCentral_sineCentral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : Fin 2) (U V : Pt → H) (x y : Pt) :
    ⟪sineCentral a U x, sineCentral b V y⟫_ℂ =
      (4 : ℂ)⁻¹ *
        ((⟪U (x + sineAxis a), V (y + sineAxis b)⟫_ℂ -
          ⟪U (x + sineAxis a), V (y - sineAxis b)⟫_ℂ) -
         (⟪U (x - sineAxis a), V (y + sineAxis b)⟫_ℂ -
          ⟪U (x - sineAxis a), V (y - sineAxis b)⟫_ℂ)) := by
  change ⟪(((2 : ℝ)⁻¹ : ℝ) : ℂ) • (U (x + sineAxis a) - U (x - sineAxis a)),
    (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (V (y + sineAxis b) - V (y - sineAxis b))⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right]
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, map_inv₀, map_ofNat, inner_sub_left,
    inner_sub_right]
  ring

/-- Each displaced row or column costs one factor of the momentum radius
in a common Gram realization. A row and column sharing an entry pay both. -/
theorem sineResidualDet_le_of_displacement
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hS : S.HasDisplacementBound R)
    (hR : 0 ≤ R)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (l m : Fin n → JetLeg × Pt) (a b : Fin n → Option (Fin 2))
    (u v : Fin n → E) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    letI := S.normedGroup
    letI := S.innerSpace
    let move := fun (U : JetLeg × Pt → S.gramSpace) (z : JetLeg × Pt) (d : Option (Fin 2)) =>
      d.elim (U z) (fun axis => sineCentral axis (fun x => U (z.1, x)) z.2)
    ‖(Matrix.of fun i j => ⟪u i, v j⟫_ℂ *
      ⟪move S.left (l i) (a i), move S.right (m j) (b j)⟫_ℂ).det‖ ≤
      (cΓ * s) ^ n *
        ((∏ i, (a i).elim 1 (fun _ => R) * s ^ (l i).1.2.order) *
         ∏ j, (b j).elim 1 (fun _ => R) * s ^ (m j).1.2.order) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  intro move
  have bound (U : JetLeg × Pt → S.gramSpace)
      (hnorm : ∀ z, ‖U z‖ ≤ Real.sqrt (cΓ * s) * s ^ z.1.2.order)
      (hd : ∀ l x y, ‖U (l,x) - U (l,y)‖ ≤
        R * ‖jetShellSite x - jetShellSite y‖ * ‖U (l,y)‖)
      (z : JetLeg × Pt) (d : Option (Fin 2)) :
      ‖move U z d‖ ≤ Real.sqrt (cΓ * s) * (d.elim 1 (fun _ => R) * s ^ z.1.2.order) := by
    rcases d with _ | axis
    · simpa only [move, Option.elim_none, one_mul] using hnorm z
    · simpa only [move, Option.elim_some, mul_left_comm] using
        (norm_sineCentral_le_of_displacement (fun x => U (z.1, x)) axis z.2 (hd z.1)).trans
          (mul_le_mul_of_nonneg_left (hnorm z) hR)
  let L := fun i => u i ⊗ₜ[ℂ] move S.left (l i) (a i)
  let M := fun i => v i ⊗ₜ[ℂ] move S.right (m i) (b i)
  have heq : (Matrix.of fun i j => ⟪u i, v j⟫_ℂ *
      ⟪move S.left (l i) (a i), move S.right (m j) (b j)⟫_ℂ) =
      (Matrix.of fun i j => ⟪L i, M j⟫_ℂ) := by
    ext i j
    exact (TensorProduct.inner_tmul _ _ _ _ _).symm
  rw [heq]
  calc
    _ ≤ (∏ i, ‖L i‖) * ∏ j, ‖M j‖ := fatPatternGramHadamard _ _
    _ ≤ (∏ i, Real.sqrt (cΓ * s) * ((a i).elim 1 (fun _ => R) * s ^ (l i).1.2.order)) *
        ∏ j, Real.sqrt (cΓ * s) * ((b j).elim 1 (fun _ => R) * s ^ (m j).1.2.order) := by
      apply mul_le_mul
      · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        dsimp only [L]
        rw [TensorProduct.norm_tmul, hu, one_mul]
        exact bound S.left S.left_bound hS.1 _ _
      · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        dsimp only [M]
        rw [TensorProduct.norm_tmul, hv, one_mul]
        exact bound S.right S.right_bound hS.2 _ _
      · exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      · exact Finset.prod_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (by cases a i <;> simp [hR]) (pow_nonneg S.scale_pos.le _)))
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsquare : (Real.sqrt (cΓ * s) ^ n) * (Real.sqrt (cΓ * s) ^ n) =
          (cΓ * s) ^ n := by
        rw [← mul_pow, ← sq, Real.sq_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le)]
      rw [← hsquare]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
