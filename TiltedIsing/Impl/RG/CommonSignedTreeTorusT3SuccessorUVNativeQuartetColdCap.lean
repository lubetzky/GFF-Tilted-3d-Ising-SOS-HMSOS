-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleRootProfile
import Mathlib.Tactic

/-! # Cold choice of the native quartet profile cap -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer
open scoped ENNReal

/-- Choose the incident cap before the torus and every upper and lower
window. The size reserve is paid once per primitive and the rooted
tree sum is bounded by twice its first term. -/
theorem uvNativeQuartet_profileFactor_le_of_coldCap
    {v Lmax ℓmax B : ℝ} (hv : 0 < v) (hLmax : 0 ≤ Lmax) (hℓmax : 0 ≤ ℓmax)
    (hB : 0 < B) (C : ℝ) :
    ∃ δCap : ℝ, 0 < δCap ∧
      ∀ {L ℓ δ₀ : ℝ≥0∞}, L ≤ ENNReal.ofReal Lmax → ℓ ≤ ENNReal.ofReal ℓmax →
        δ₀ ≤ ENNReal.ofReal δCap →
        let δ := ENNReal.ofReal (Real.exp C) * δ₀
        (δ / (1-4*(L*δ/ENNReal.ofReal v))) * (4 * ℓ) ≤ ENNReal.ofReal B := by
  let d := min (v / (8*(1+Lmax))) (B / (8*(1+ℓmax)))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨d / Real.exp C, by positivity, ?_⟩
  intro L ℓ δ₀ hL hℓ hδ₀ δ
  have hδ : δ ≤ ENNReal.ofReal d := by
    unfold δ
    refine (mul_le_mul' le_rfl hδ₀).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg C), mul_div_cancel₀ _ (Real.exp_pos C).ne']
  have hcoef : 4 * (Lmax*d/v) ≤ 1/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).mpr
    have hh := (le_div_iff₀ (show 0 < 8*(1+Lmax) by positivity)).mp
      (show d ≤ v / (8*(1+Lmax)) from min_le_left _ _)
    nlinarith [hd.le]
  have hhalf : 4*(L*δ/ENNReal.ofReal v) ≤ ENNReal.ofReal (1/2) := calc
    _ ≤ 4*(ENNReal.ofReal Lmax * ENNReal.ofReal d / ENNReal.ofReal v) :=
      mul_le_mul' le_rfl (ENNReal.div_le_div (mul_le_mul' hL hδ) le_rfl)
    _ = ENNReal.ofReal (4*(Lmax*d/v)) := by
      rw [← ENNReal.ofReal_mul hLmax, ← ENNReal.ofReal_div_of_pos hv,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hcoef
  have hden : ENNReal.ofReal (1/2) ≤ 1-4*(L*δ/ENNReal.ofReal v) := by
    have h := tsub_le_tsub_left hhalf (1 : ℝ≥0∞)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1/2)] at h
    norm_num at h
    exact h
  refine (mul_le_mul' (ENNReal.div_le_div hδ hden) (mul_le_mul' le_rfl hℓ)).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1/2),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh := (le_div_iff₀ (show 0 < 8*(1+ℓmax) by positivity)).mp
    (show d ≤ B / (8*(1+ℓmax)) from min_le_right _ _)
  nlinarith [hd.le]

/-- A mixed native tuple with even one large primitive spends its
size reserve once. The estimate sums individual histories of every
arity on the original tuple carrier. It uses no planar lift for the
exceptional owner. -/
theorem uvNativeTuple_exceptionalMass_le_of_sizeReserve
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    {A : Type*} (arity : A → ℕ) (primitive : (h : A) → Fin (arity h) → TorusFirstTreesInput T J)
    {τ η : ℝ} (hη : 0 ≤ η) (mass : A → ℝ≥0∞) (B : ℝ≥0∞) :
    let large (h : A) := ∃ i, τ * (T.scale : ℝ) ≤ vacuumTorusInputSize (primitive h i)
    let reserve (h : A) :=
      ∏ i, ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize (primitive h i)))
    (∑' h, reserve h * mass h) ≤ B →
    (∑' h : {h // large h}, mass h.val) ≤
      ENNReal.ofReal (Real.exp (-η * (τ * (T.scale : ℝ)))) * B := by
  classical
  intro large reserve hcap
  let decay := ENNReal.ofReal (Real.exp (-η * (τ * (T.scale : ℝ))))
  calc
    _ ≤ ∑' h : {h // large h}, decay * (reserve h.val * mass h.val) := by
      apply ENNReal.tsum_le_tsum
      intro h
      obtain ⟨i, hi⟩ := h.property
      have hsize (j : Fin (arity h.val)) : 0 ≤ vacuumTorusInputSize (primitive h.val j) := by
        cases hp : primitive h.val j with
        | inl p => simp [vacuumTorusInputSize]
        | inr e => simp [vacuumTorusInputSize]
      have hprod : ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize (primitive h.val i))) ≤ reserve h.val := by
        apply Finset.single_le_prod (f := fun j =>
          ENNReal.ofReal (Real.exp (η * vacuumTorusInputSize (primitive h.val j)))) _ (Finset.mem_univ i)
        intro j _
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hη (hsize j)))
      have hreserve := (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hi hη))).trans hprod
      rw [← mul_assoc]
      refine (one_mul (mass h.val)).symm.le.trans (mul_le_mul' ?_ le_rfl)
      refine le_trans (b := decay * ENNReal.ofReal (Real.exp (η * (τ * (T.scale : ℝ))))) ?_ ?_
      · dsimp only [decay]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_mul, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      · exact mul_le_mul' le_rfl hreserve
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl
        ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun h => reserve h * mass h)).trans hcap)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
