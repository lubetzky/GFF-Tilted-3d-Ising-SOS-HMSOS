-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalRootedBound
import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import TiltedIsing.Impl.RG.ReferenceUVRetainedAlternation

/-! # Volume dependence of a retained C.3 Fourier coordinate -/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock SiteCluster

private theorem occupiedSlowProbe_coord_norm_le
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) (k : Fin (2 * irDim c L)) :
    ‖phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β x)) k‖ ≤
      ‖a⁻¹‖ * (T^2)⁻¹ := by
  classical
  let j (p : IRPair c L) := phiIdx (irEquiv c L p) (!β.2)
  let A (p : IRPair c L) := if decide (p.2 = 1) = β.1 then
    ((T : ℂ)^2)⁻¹ * Complex.exp
      (referenceDensityTorusRawFourierPhase T p.1.val (if β.2 then x else -x)) else 0
  let b := if β.2 then -a⁻¹ else a⁻¹
  have hφ (i : Fin (irDim c L)) (p : Bool) :
      phiGen (shiftGen (Pi.single (phiIdx i p) 1)) = phiPart (phiIdx i p) := by
    rw [← phiGen_single]
    exact congrArg Prod.snd (split_shift_phiIdx i p)
  change ‖phiGen (shiftGen (∑ p, A p • (b • Pi.single (j p) 1))) k‖ ≤ _
  simp only [j, map_sum, map_smul, hφ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    phiPart_phiIdx_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  let I := Finset.univ.filter (fun p : IRPair c L => k.val = (j p).val)
  have hCard : I.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq => ?_
    have h := ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
    exact (irEquiv c L).injective ((phiIdx_inj.mp (Fin.ext h)).1)
  have hB : ‖b‖ = ‖a⁻¹‖ := by
    by_cases h : β.2 <;> simp [b,h]
  have hA (p : IRPair c L) : ‖A p‖ ≤ (T^2)⁻¹ := by
    by_cases hp : decide (p.2 = 1) = β.1
    · have hPhase (y : ℝ × ℝ) : (referenceDensityTorusRawFourierPhase T p.1.val y).re = 0 := by
        simp [referenceDensityTorusRawFourierPhase, Complex.mul_re]
      simp only [A, ite_eq_left hp, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Complex.norm_exp, hPhase, Real.exp_zero, mul_one, le_refl]
    · simp only [A, ite_eq_right hp, norm_zero]
      positivity
  change ‖∑ p ∈ I, A p * b‖ ≤ _
  calc
    _ ≤ ∑ p ∈ I, ‖A p * b‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ I, ‖a⁻¹‖ * (T^2)⁻¹ := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [mul_comm ‖a⁻¹‖, norm_mul, hB]
      exact mul_le_mul_of_nonneg_right (hA p) (norm_nonneg _)
    _ = (I.card : ℝ) * (‖a⁻¹‖ * (T^2)⁻¹) := by simp
    _ ≤ 1 * (‖a⁻¹‖ * (T^2)⁻¹) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
    _ = _ := one_mul _

private theorem occupiedExterior_coord_eq_det {m : ℕ}
    (u : Finset (Fin (2*m))) (e : Fin u.card → GeneratorSpace m) :
    (monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ u.card e) =
      (Matrix.of fun i j => e i (u.orderEmbOfFin rfl j) : Matrix (Fin u.card) (Fin u.card) ℂ).det := by
  classical
  let mask (i : Fin (2*m)) : ℂ := if i ∈ u then 1 else 0
  have h := coord_siteScaleBy mask u (ExteriorAlgebra.ιMulti ℂ u.card e)
  have hOne : ∏ i ∈ u, mask i = 1 := Finset.prod_eq_one fun i hi => ite_eq_left hi
  rw [hOne, one_mul] at h
  rw [← h, siteScaleBy, ExteriorAlgebra.map_apply_ιMulti]
  have he :
      (((Pi.basisFun ℂ (Fin (2*m))).constr ℂ fun i => mask i •
        (Pi.basisFun ℂ (Fin (2*m))) i) ∘ e) =
      fun i => ∑ j, e i (u.orderEmbOfFin rfl j) •
        (Pi.basisFun ℂ (Fin (2*m))) (u.orderEmbOfFin rfl j) := by
    funext i
    simp only [Function.comp_apply, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun,
      mask, ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ u rfl, Finset.sum_map]
    rfl
  rw [he]
  exact referenceUV_retainedProbe_coord_eq_det u _

/-- Every surviving Fourier field costs one inverse area, with the
original inverse field factor. The determinant uses at most the
factorial of the retained field degree, independently of the period. -/
theorem packet7C3OccupiedSlowWedge_coord_norm_le
    (c L T : ℝ) (a : ℂ) (u : Finset (Fin (2 * irDim c L)))
    (β : Fin u.card → Bool × Bool) (x : Fin u.card → ℝ × ℝ) :
    let e i := phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) (x i)))
    ‖(monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card e)‖ ≤
      (u.card.factorial : ℝ) * (‖a⁻¹‖ * (T^2)⁻¹)^u.card := by
  classical
  intro e
  rw [occupiedExterior_coord_eq_det, Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p : Equiv.Perm (Fin u.card), (‖a⁻¹‖ * (T^2)⁻¹)^u.card := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hSign : ‖(p.sign : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
      rw [norm_mul, hSign, one_mul, norm_prod]
      calc
        _ ≤ ∏ _i : Fin u.card, ‖a⁻¹‖ * (T^2)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
            occupiedSlowProbe_coord_norm_le c L T a (β (p i)) (x (p i)) (u.orderEmbOfFin rfl i))
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- At every fixed depth the finite set of Fourier labels used for
local readouts eventually lies in both cutoff plateaux. The emitted
inverse factors of the kinetic compensation then reduce exactly to one. -/
theorem packet7C3_localFourierModes_eventually_on_shellPlateau
    (P : GMT20Parameters) (c : ℝ) (hc : 0 < c) (j : ℕ) (S : Finset (ℤ × ℤ)) :
    ∀ᶠ L : ℝ in atTop, ∀ n ∈ S,
      P.irCutoff c j (adaptedMode L n) = 1 ∧
        P.irCutoff c (j+1) (adaptedMode L n) = 1 := by
  rw [Filter.eventually_all_finset]
  intro n _
  let r := c / (2 : ℝ)^(j+2)
  have hr : 0 < r := by dsimp only [r]; positivity
  have h := (continuous_planeNorm.continuousAt.tendsto.comp (tendsto_adaptedMode n))
  have hZero : planeNorm (0 : ℝ × ℝ) = 0 := by simp [planeNorm]
  have hNear : ∀ᶠ y : ℝ in 𝓝 (planeNorm (0 : ℝ × ℝ)), y < r :=
    gt_mem_nhds (by rw [hZero]; exact hr)
  have hSmall : ∀ᶠ L : ℝ in atTop, planeNorm (adaptedMode L n) < r := h.eventually hNear
  filter_upwards [hSmall] with L hL
  have hχ (k : ℕ) (hk : k ≤ j+1) : P.irCutoff c k (adaptedMode L n) = 1 := by
    unfold irCutoff irProfile
    apply P.chi.eq_one
    apply (div_le_one hc).mpr
    have hPow : (2 : ℝ)^k ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) hk
    have hq : planeNorm (adaptedMode L n) ≤ r := hL.le
    have hProd := mul_le_mul hPow hq (planeNorm_nonneg _) (by positivity)
    have hEq : 2 * ((2 : ℝ)^(j+1) * r) = c := by
      dsimp only [r]
      rw [pow_succ (2 : ℝ) (j+1)]
      field_simp
    calc
      _ ≤ 2 * ((2 : ℝ)^(j+1) * r) := mul_le_mul_of_nonneg_left hProd (by positivity)
      _ = c := hEq
  exact ⟨hχ j (Nat.le_succ j),hχ (j+1) le_rfl⟩

end TiltedIsing.Impl.Reference
