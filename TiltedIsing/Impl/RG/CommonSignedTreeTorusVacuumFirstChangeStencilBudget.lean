-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeStencilCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeStencilSpectralMass
import Mathlib.Tactic

/-! # Charge only the small stencil remainders at interior slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace

/-- The hard mask is applied to the two delta remainders. Combining
the separate Grams here increases only the perturbation norms. -/
theorem vacuumFirstChange_leftStencilMix_gram
    {I X Y H K : Type*} [Fintype I] [DecidableEq X] [DecidableEq Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A C P : Matrix I I ℂ) (x y : I → X) (π : X → Y) (keep : I → Bool)
    (a c : I → ℂ) (U W : I → H) (V Z : I → K)
    (hC : ∀ i j, (A*C) i j =
      a i * (if π (x i) = π (y j) then 1 else 0) * c j + ⟪U i,W j⟫_ℂ)
    (hP : ∀ i j, (A*P) i j = a i * (if x i = y j then 1 else 0) * c j + ⟪V i,Z j⟫_ℂ) :
    let same (i j : I) := if keep j then decide (x i = y j) else decide (π (x i) = π (y j))
    let mix : Matrix I I ℂ := Matrix.of fun i j => if keep j then P i j else C i j
    ∃ L R : I → WithLp 2 (H × K),
      (∀ i j, (A*mix) i j = a i * (if same i j then 1 else 0) * c j + ⟪L i,R j⟫_ℂ) ∧
      (∀ i, ‖L i‖ ≤ ‖U i‖ + ‖V i‖) ∧
      ∀ j, ‖R j‖ ≤ max ‖W j‖ ‖Z j‖ := by
  intro same mix
  let L (i : I) : WithLp 2 (H × K) := WithLp.toLp 2 (U i,V i)
  let R (j : I) : WithLp 2 (H × K) :=
    if keep j then WithLp.toLp 2 (0,Z j) else WithLp.toLp 2 (W j,0)
  refine ⟨L,R,?_,?_,?_⟩
  · intro i j
    have he : (A*mix) i j = if keep j then (A*P) i j else (A*C) i j := by
      by_cases hk : keep j <;> simp [Matrix.mul_apply,mix,hk]
    rw [he]
    by_cases hk : keep j
    · simpa [R,L,same,hk,WithLp.prod_inner_apply] using hP i j
    · simpa [R,L,same,hk,WithLp.prod_inner_apply] using hC i j
  · intro i
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖U i‖^2 + ‖V i‖^2 ≤ _
    nlinarith only [mul_nonneg (norm_nonneg (U i)) (norm_nonneg (V i))]
  · intro j
    by_cases hk : keep j
    · simpa [R,hk] using le_max_right ‖W j‖ ‖Z j‖
    · simpa [R,hk] using le_max_left ‖W j‖ ‖Z j‖

/-- Once the Gram defect on the interior slots is small, its product
spends an arbitrarily small part of the pressure. The remaining
finite norm cap is charged only at the exceptional rows. -/
theorem vacuumFirstChange_stencilGramProduct_le
    {I : Type*} [Fintype I] [DecidableEq I] (bad : Finset I)
    (u v : I → ℝ) {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hInterior : ∀ i ∉ bad, u i ≤ η) (hBad : ∀ i ∈ bad, u i ≤ K)
    (hColumn : ∀ i, v i ≤ η) :
    ((∏ i, (1+u i)) * ∏ j, (1+v j)) ≤
      Real.exp (2 * η * Fintype.card I) * (1+K)^bad.card := by
  let r i : ℝ := if i ∈ bad then 1+K else 1
  have hexp : 1 + η ≤ Real.exp η := by simpa [add_comm] using Real.add_one_le_exp η
  have hrow (i : I) : 1+u i ≤ Real.exp η * r i := by
    by_cases hi : i ∈ bad
    · refine (add_le_add le_rfl (hBad i hi)).trans ?_
      rw [show r i = 1+K by simp [r,hi]]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp hη)
    · simpa [r,hi] using (add_le_add le_rfl (hInterior i hi)).trans hexp
  have hcol (i : I) : 1+v i ≤ Real.exp η :=
    (add_le_add le_rfl (hColumn i)).trans hexp
  have hr₀ (i : I) : 0 ≤ r i := by unfold r; split <;> positivity
  refine (mul_le_mul
    (Finset.prod_le_prod₀ (fun i _ => by linarith only [hu i]) (fun i _ => hrow i))
    (Finset.prod_le_prod₀ (fun i _ => by linarith only [hv i]) (fun i _ => hcol i))
    (Finset.prod_nonneg fun i _ => by linarith only [hv i])
    (Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _) (hr₀ i))).trans_eq ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  have hr : (∏ i, r i) = (1+K)^bad.card := by
    simp [r,Finset.prod_ite_mem]
  rw [hr, mul_right_comm, ← Real.exp_add]
  congr 2
  ring

end TiltedIsing.Impl.RG.Packet3

