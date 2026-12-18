-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse
public import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Full outgoing jet maps in terms of the reduced site resolvent -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Matrix Matrix.Norms.Operator Topology

/-- Apply the inverse of a factored perturbation to an arbitrary
outgoing wave. The reduced inverse acts on the image of the second
factor. The correction retains all the rows of the first factor. -/
theorem vacuumPlanarSpatial_inverse_mulVec_factored
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (P : Matrix I A ℂ) (Q : Matrix A I ℂ) (v : I → ℂ)
    (h : (1 + Q * P).det ≠ 0) :
    (1 + P * Q)⁻¹ *ᵥ v = v - P *ᵥ ((1 + Q * P)⁻¹ *ᵥ (Q *ᵥ v)) := by
  let D := 1 + Q * P
  let E := 1 + P * Q
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr h
  have hdet : E.det = D.det := Matrix.det_one_add_mul_comm P Q
  have hE : IsUnit E.det := hdet.symm ▸ hD
  have hED : E * P = P * D := by
    simp only [E, D, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  have hEP : E * P * D⁻¹ = P := by
    rw [hED, Matrix.mul_nonsing_inv_cancel_right _ _ hD]
  have he : E *ᵥ (v - P *ᵥ (D⁻¹ *ᵥ (Q *ᵥ v))) = v := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hEP]
    simp only [E, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      add_sub_cancel_right]
  have hv := congrArg (fun w => E⁻¹ *ᵥ w) he
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec] at hv
  exact hv.symm

/-- The black outgoing map uses the direct reduced inverse and the
white outgoing map uses the transpose of that same inverse. The jet
injection and the full covariance are retained in both formulas. -/
theorem vacuumPlanarSpatial_jetOutgoing_mulVec_of_reducedDenominator
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (B : Matrix A I ℂ) (T : Matrix I A ℂ) (C : Matrix I I ℂ)
    (black white : I → ℂ) :
    let D := 1 + (B * C) * T
    D.det ≠ 0 →
    (1 + C * (T * B))⁻¹ *ᵥ black =
        black - (C * T) *ᵥ (D⁻¹ *ᵥ (B *ᵥ black)) ∧
    (1 + ((T * B) * C).transpose)⁻¹ *ᵥ white =
        white - (B * C).transpose *ᵥ (D.transpose⁻¹ *ᵥ (T.transpose *ᵥ white)) := by
  intro D hD
  have hd : (1 + B * (C * T)).det ≠ 0 := by
    rw [← Matrix.mul_assoc]
    exact hD
  have hdt : (1 + T.transpose * (B * C).transpose).det ≠ 0 := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_one, ← Matrix.transpose_add,
      Matrix.det_transpose]
    exact hD
  constructor
  · simpa only [D, Matrix.mul_assoc] using
      vacuumPlanarSpatial_inverse_mulVec_factored (C * T) B black hd
  · simpa only [D, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.mul_assoc] using
      vacuumPlanarSpatial_inverse_mulVec_factored (B * C).transpose T.transpose white hdt

/-- Taking the zero-jet selection after applying the black outgoing
inverse gives exactly the reduced site inverse on the same selection. -/
theorem vacuumPlanarSpatial_inverseWave_select
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (P : Matrix I A ℂ) (B : Matrix A I ℂ) (v : I → ℂ)
    (h : (1 + B * P).det ≠ 0) :
    B *ᵥ ((1 + P * B)⁻¹ *ᵥ v) =
      (1 + B * P)⁻¹ *ᵥ (B *ᵥ v) := by
  let D := 1 + B * P
  let E := 1 + P * B
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr h
  have hE : IsUnit E.det := (Matrix.det_one_add_mul_comm P B).symm ▸ hD
  have he : D * B = B * E := by
    simp only [D,E,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  have hstep : D *ᵥ (B *ᵥ (E⁻¹ *ᵥ v)) = B *ᵥ v := by
    rw [Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_right _ _ hE]
  have hsol := congrArg (fun u => D⁻¹ *ᵥ u) hstep
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec] at hsol
  exact hsol

/-- A finite inverse with a strict row reserve has a uniform bound
on its zero-extended outgoing wave whenever the incident wave is
bounded. The bound holds for every spatial section. -/
theorem vacuumPlanarSpatial_inverseWave_norm_le
    {I : Type*} [DecidableEq I] (a : I → I → ℂ) (b : I → ℂ)
    {r M : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hM : 0 ≤ M)
    (ha : ∀ x, Summable fun y => ‖a x y‖)
    (hm : ∀ x, (∑' y, ‖a x y‖) ≤ r)
    (hb : ∀ x, ‖b x‖ ≤ M) (V : Finset I) (x : I) :
    let A : Matrix V V ℂ := fun i j => a i.val j.val
    ‖if hx : x ∈ V then ((1 + A)⁻¹ *ᵥ (fun i => b i.val)) ⟨x,hx⟩ else 0‖ ≤
      M / (1-r) := by
  intro A
  have hnorm : ‖A‖ ≤ r := vacuumPlanar_spatialSection_norm_le a V hr ha hm
  have hdet : IsUnit (1+A).det := by
    apply (Matrix.isUnit_iff_isUnit_det (1+A)).mp
    have h : ‖-A‖ < 1 := (norm_neg _).trans_lt (hnorm.trans_lt hr₁)
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h
  let B : V → ℂ := fun i => b i.val
  let F := (1+A)⁻¹ *ᵥ B
  have hEq : F = B - A *ᵥ F := by
    have h : (1+A) *ᵥ F = B := by
      change (1+A) *ᵥ ((1+A)⁻¹ *ᵥ B) = B
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at h
    exact eq_sub_of_add_eq h
  have hb' : ‖B‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr (fun i => hb i.val)
  have hF : ‖F‖ ≤ M / (1-r) := by
    have he : ‖F‖ ≤ M + r * ‖F‖ := by
      calc
        _ = ‖B - A *ᵥ F‖ := congrArg norm hEq
        _ ≤ ‖B‖ + ‖A *ᵥ F‖ := norm_sub_le _ _
        _ ≤ M + r * ‖F‖ := add_le_add hb'
          ((Matrix.linfty_opNorm_mulVec _ _).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
    exact (le_div_iff₀ (sub_pos.mpr hr₁)).mpr (by linarith)
  by_cases hx : x ∈ V
  · rw [dite_eq_left hx]
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg F)).mp le_rfl ⟨x,hx⟩).trans hF
  · rw [dite_eq_right hx,norm_zero]
    exact div_nonneg hM (sub_nonneg.mpr hr₁.le)

/-- A uniformly bounded outgoing wave passes through one summable
spatial lift under exhaustion. The limit keeps the full exterior
profile of the original site leg. -/
theorem vacuumPlanarSpatial_outgoingLift_tendsto
    {I : Type*} [DecidableEq I] (a : I → ℂ)
    (u : (V : Finset I) → V → ℂ) (v : I → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : Summable (fun x => ‖a x‖)) (hu : ∀ V x, ‖u V x‖ ≤ M)
    (hv : ∀ x, Tendsto (fun V : Finset I =>
      if hx : x ∈ V then u V ⟨x,hx⟩ else 0) atTop (𝓝 (v x))) :
    Tendsto (fun V : Finset I => ∑ x : V, a x.val * u V x) atTop
      (𝓝 (∑' x, a x * v x)) := by
  let row (V : Finset I) (x : I) := a x * if hx : x ∈ V then u V ⟨x,hx⟩ else 0
  have hlim (x : I) : Tendsto (fun V => row V x) atTop (𝓝 (a x * v x)) :=
    tendsto_const_nhds.mul (hv x)
  have hbound (V : Finset I) (x : I) : ‖row V x‖ ≤ ‖a x‖ * M := by
    unfold row
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    split
    · exact hu _ _
    · simpa only [norm_zero] using hM
  refine (tendsto_tsum_of_dominated_convergence (ha.mul_right M) hlim
    (Eventually.of_forall hbound)).congr' (Eventually.of_forall fun V => ?_)
  have hV : (∑' x, row V x) = ∑ x ∈ V, row V x := by
    apply tsum_eq_sum
    intro x hx
    simp only [row,dite_eq_right hx,mul_zero]
  rw [hV, ← Finset.sum_coe_sort V (row V)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [row,dite_eq_left x.property]

/-- The black and white exterior lifts of opposite waves have the
same Fourier multiplier. The site phases are kept in their original
directions. -/
theorem vacuumPlanarSpatial_outgoingFourierLift_tendsto
    {I : Type*} [AddCommGroup I] [DecidableEq I] (a : I → ℂ)
    (χ : AddChar I ℂ) (z : ℂ)
    (u w : (V : Finset I) → V → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (ha : Summable (fun x => ‖a x‖))
    (hu : ∀ V x, ‖u V x‖ ≤ M) (hw : ∀ V x, ‖w V x‖ ≤ M)
    (hu' : ∀ x, Tendsto (fun V : Finset I =>
      if hx : x ∈ V then u V ⟨x,hx⟩ else 0) atTop (𝓝 (z * χ x)))
    (hw' : ∀ x, Tendsto (fun V : Finset I =>
      if hx : x ∈ V then w V ⟨x,hx⟩ else 0) atTop (𝓝 (z * χ (-x))))
    (s : I) :
    let m := ∑' x, a x * χ (-x)
    Tendsto (fun V : Finset I => ∑ x : V, a (s-x.val) * u V x) atTop
      (𝓝 (m * (z * χ s))) ∧
    Tendsto (fun V : Finset I => ∑ x : V, a (x.val-s) * w V x) atTop
      (𝓝 (m * (z * χ (-s)))) := by
  intro m
  let E := (Equiv.neg I).trans (Equiv.addLeft s)
  let E' := Equiv.addLeft s
  have he (x : I) : E x = s-x := by simp [E,sub_eq_add_neg]
  have he' (x : I) : E' x = s+x := rfl
  have hb : Summable (fun x => ‖a (s-x)‖) := by
    exact (E.summable_iff.mpr ha).congr (fun x => congrArg (fun y => ‖a y‖) (he x))
  have hc : Summable (fun x => ‖a (x-s)‖) := by
    exact ((Equiv.addRight (-s)).summable_iff.mpr ha).congr
      (fun x => congrArg (fun y => ‖a y‖) (sub_eq_add_neg x s).symm)
  have huL := vacuumPlanarSpatial_outgoingLift_tendsto (fun x => a (s-x)) u
    (fun x => z * χ x) M hM hb hu hu'
  have hwL := vacuumPlanarSpatial_outgoingLift_tendsto (fun x => a (x-s)) w
    (fun x => z * χ (-x)) M hM hc hw hw'
  constructor
  · convert huL using 2
    rw [← E.tsum_eq (fun x => a (s-x) * (z * χ x)), ← tsum_mul_right]
    apply tsum_congr
    intro x
    rw [he,sub_sub_cancel,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  · convert hwL using 2
    rw [← E'.tsum_eq (fun x => a (x-s) * (z * χ (-x))), ← tsum_mul_right]
    apply tsum_congr
    intro x
    simp only [he', add_comm s x, add_sub_cancel_right, neg_add_rev, AddChar.map_add_eq_mul]
    ring

end TiltedIsing.Impl.RG.Packet3

