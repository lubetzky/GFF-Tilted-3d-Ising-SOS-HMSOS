-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalAverage
import TiltedIsing.Impl.Reference.GMT17PureLocalPositionQuartic
import Mathlib.Tactic

/-! # Averaging anchored Taylor terms over translations

A momentum-space translation multiplies each field by its sample
character. On the position grid this is the common shift with the
antiperiodic wrap sign. The average of any even on-site word is its
uniform on-site sum, independent of the location of its anchor.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock TiltedIsing.Impl.RG

variable (c0 : ℝ)

/-- Momentum-space translation on the external fields of the finite
reference algebra. The integrated generators have coefficient one. -/
noncomputable def taylorModeTranslate (L : ℝ) (N : ℕ) (a : Fin N × Fin N) :
    Alg (irDim c0 L) →ₐ[ℂ] Alg (irDim c0 L) := by
  let m := irDim c0 L
  let b := Pi.basisFun ℂ (Fin (4*m))
  exact ExteriorAlgebra.map (b.constr ℂ fun i =>
    if hi : i.val < 2*m then
      let n := ((irEquiv c0 L).symm ⟨i.val / 2, by omega⟩).1.1
      signedSamplePhase N (decide (i.val % 2 = 1)) n a • b i
    else b i)

private theorem taylorModeTranslate_phiMode (L : ℝ) (N : ℕ) (a : Fin N × Fin N)
    (plus : Bool) (w : ℤˣ) (n : ℤ × ℤ) :
    taylorModeTranslate c0 L N a (phiMode c0 L plus n w) =
      signedSamplePhase N plus n a • phiMode c0 L plus n w := by
  classical
  by_cases hn : n ∈ irModes c0 L
  · simp only [phiMode, dite_eq_left hn]
    let i := irEquiv c0 L (⟨n, hn⟩, w)
    change taylorModeTranslate c0 L N a (phi plus i) =
      signedSamplePhase N plus n a • phi plus i
    have hlt : (phiIdx i plus).val < 2 * irDim c0 L := by
      cases plus <;> simp [phiIdx] <;> omega
    have he : (⟨(phiIdx i plus).val / 2, by omega⟩ : Fin (irDim c0 L)) = i := by
      cases plus <;> apply Fin.ext <;> simp [phiIdx] <;> omega
    have hp : decide ((phiIdx i plus).val % 2 = 1) = plus := by
      cases plus <;> simp [phiIdx] <;> omega
    unfold taylorModeTranslate phi gen
    rw [ExteriorAlgebra.map_apply_ι, ← Pi.basisFun_apply, Module.Basis.constr_basis,
      dite_eq_left hlt, he, hp, map_smul, Pi.basisFun_apply]
    simp [i]
  · simp [phiMode, hn]

/-- Translation covariance of a derivative-weighted field, including
the sign at a wrapped grid position. -/
theorem modeWeightedPositionField_samplePoint_shift (L : ℝ) {N : ℕ} (hN : 0 < N)
    (a j : Fin N × Fin N) (plus : Bool) (w : ℤˣ) (f : ℤ × ℤ → ℂ) :
    modeWeightedPositionField c0 L N plus w f (j+a) =
      wrapSign j a • taylorModeTranslate c0 L N a
        (modeWeightedPositionField c0 L N plus w f j) := by
  have hwrap : (wrapSign j a)⁻¹ = wrapSign j a :=
    inv_eq_of_mul_eq_one_right (wrapSign_mul_self j a)
  simp only [modeWeightedPositionField, map_sum, map_smul, taylorModeTranslate_phiMode,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  cases plus <;>
    simp only [signedSamplePhase, Bool.false_eq_true, ite_false, ite_true, samplePhase_add hN,
      mul_inv, hwrap] <;> ring

/-- The average over all grid translations acts linearly on exterior
polynomials. -/
noncomputable def taylorGridAverage (L : ℝ) (N : ℕ) :
    Alg (irDim c0 L) →ₗ[ℂ] Alg (irDim c0 L) :=
  ((N : ℂ)^2)⁻¹ • ∑ a : Fin N × Fin N, (taylorModeTranslate c0 L N a).toLinearMap

private theorem taylorModeTranslate_onsite_word (L : ℝ) {N : ℕ} (hN : 0 < N)
    (a j : Fin N × Fin N) (word : List (Bool × ℤˣ × (ℤ × ℤ → ℂ))) :
    let F (k : Fin N × Fin N) := (word.map fun p =>
      modeWeightedPositionField c0 L N p.1 p.2.1 p.2.2 k).prod
    F (j+a) = (wrapSign j a)^word.length • taylorModeTranslate c0 L N a (F j) := by
  dsimp only
  induction word with
  | nil => simp
  | cons p word ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', map_mul]
    rw [modeWeightedPositionField_samplePoint_shift c0 L hN a j, ih, smul_mul_smul_comm]

/-- Every even on-site word averages to the same uniform on-site sum at
all choices of anchor. Multipliers on individual fields are arbitrary.
The scale-one local quadratic and quartic are instances. -/
theorem taylorGridAverage_onsite_word (L : ℝ) {N : ℕ} (hN : 0 < N)
    (j : Fin N × Fin N) (word : List (Bool × ℤˣ × (ℤ × ℤ → ℂ)))
    (he : Even word.length) :
    let F (k : Fin N × Fin N) := (word.map fun p =>
      modeWeightedPositionField c0 L N p.1 p.2.1 p.2.2 k).prod
    taylorGridAverage c0 L N (F j) = ((N : ℂ)^2)⁻¹ • ∑ k, F k := by
  letI : NeZero N := ⟨hN.ne'⟩
  dsimp only
  simp only [taylorGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun a => ?_)
  have h := taylorModeTranslate_onsite_word c0 L hN a j word
  have hw : wrapSign j a ^ word.length = 1 := by
    obtain ⟨k, hk⟩ := he
    rw [hk, ← two_mul, pow_mul, pow_two, wrapSign_mul_self, one_pow]
  simpa only [hw, one_smul, Equiv.coe_addLeft] using h.symm

private theorem scaledAverage_eq_cellSum {A : Type*} [AddCommGroup A] [Module ℂ A]
    (L : ℝ) (N : ℕ) (Y : A) :
    (L : ℂ)^2 • (((N : ℂ)^2)⁻¹ • Y) = ((L : ℂ)/N)^2 • Y := by
  rw [smul_smul, div_pow, div_eq_mul_inv]

/-- The average of a single anchored quadratic is exactly its local
diagonal momentum polynomial per unit torus area. -/
theorem taylorGridAverage_modeWeightedPair (L : ℝ) (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (w : ℤˣ) (f g : ℤ × ℤ → ℂ) (j : Fin N × Fin N) :
    (L : ℂ)^2 • taylorGridAverage c0 L N
      (modeWeightedPositionField c0 L N true w f j *
        modeWeightedPositionField c0 L N false w g j) =
      ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c0 L,
        (f n * g n) • (phiMode c0 L true n w * phiMode c0 L false n w) := by
  have h := taylorGridAverage_onsite_word c0 L hN j
    [(true, w, f), (false, w, g)] ⟨1, rfl⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h, scaledAverage_eq_cellSum]
  exact sampled_modeWeightedPair_eq c0 L hL N hN hgrid w f g

/-- The average of an ordered on-site quartic at any anchor is the
prescribed local quartic per unit torus area. -/
theorem taylorGridAverage_positionQuartic (L : ℝ) (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (j : Fin N × Fin N) :
    (L : ℂ)^2 • taylorGridAverage c0 L N
      (positionField c0 L N true 1 j * positionField c0 L N false 1 j *
        positionField c0 L N true (-1) j * positionField c0 L N false (-1) j) =
      localQuartic c0 L := by
  let one : ℤ × ℤ → ℂ := fun _ => 1
  have h := taylorGridAverage_onsite_word c0 L hN j
    [(true, 1, one), (false, 1, one), (true, -1, one), (false, -1, one)] (by decide)
  have hfield (plus : Bool) (w : ℤˣ) (a : Fin N × Fin N) :
      modeWeightedPositionField c0 L N plus w one a = positionField c0 L N plus w a := by
    simp [modeWeightedPositionField, signedSamplePhase, positionField, one]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hfield,
    ← mul_assoc] at h
  rw [h, scaledAverage_eq_cellSum, localQuartic_eq_sampled c0 L hL N hN hgrid]

end TiltedIsing.Impl.Reference.GMT20Parameters
