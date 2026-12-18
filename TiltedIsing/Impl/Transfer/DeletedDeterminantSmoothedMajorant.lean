-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantAnnular
public import TiltedIsing.Impl.Transfer.DeletedDeterminantUnitCell
public import TiltedIsing.Impl.Transfer.DeletedDeterminantSmoothedDerivatives
import Mathlib.Tactic

/-! # Summation of the third derivative on the regularized reciprocal grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set
open scoped Classical

/-- A regularized inverse cube has uniformly bounded mass on any
bounded-shape shifted grid after the scale is pulled into the distance. -/
theorem rgMomentumGrid_sum_regularizedInvCube_le (T : RGTorusShape) {H : ℝ}
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (θ : ℝ × ℝ) (p : FourierTorus) :
    let d := min (Real.pi / (3*H)) Real.pi
    let N : ℝ := T.scale
    (∑ k ∈ rgMomentumGrid T.basis θ, ((1 + N * dist k p)^3)⁻¹) ≤
      ((1+d)/d)^2 + 2*((2+d)/d)^2 := by
  intro d N
  let grid := rgMomentumGrid T.basis θ
  let f (k : FourierTorus) := ((1 + N * dist k p)^3)⁻¹
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun k => N * dist k p ≤ 1)]
  apply add_le_add
  · have hnear : grid.filter (fun k => N * dist k p ≤ 1) =
        grid.filter (fun k => dist k p ≤ 1/N) := by
      apply Finset.filter_congr
      intro k _
      rw [le_div_iff₀ hN, mul_comm]
    change (∑ k ∈ grid.filter (fun k => N * dist k p ≤ 1), f k) ≤ _
    rw [hnear]
    refine (Finset.sum_le_sum (g := fun _ => 1) fun k _ => ?_).trans ?_
    · dsimp [f]
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ (by linarith [mul_nonneg hN.le (dist_nonneg (x := k) (y := p))])
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact rgMomentumGrid_card_near_le T hH hshape (R := 1) zero_le_one θ p
  · simp only [not_le]
    change (∑ k ∈ grid.filter (fun k => 1 < N * dist k p), f k) ≤ _
    refine (Finset.sum_le_sum (g := fun k => ((N * dist k p)^3)⁻¹) fun k hk => ?_).trans ?_
    · dsimp [f]
      have hp : 0 < N * dist k p := zero_lt_one.trans (Finset.mem_filter.mp hk).2
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le (by linarith) 3)
    · simpa only [mul_one, one_pow, div_one] using
        rgMomentumGrid_sum_invCube_far_le T hH hshape (R := 1) one_pos θ p

/-- One summable third-derivative majorant controls both the centered Taylor
error and the Hessian sampling throughout each cell (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLog_cellMajorant
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : ℝ × ℝ),
      ∃ m : FourierTorus → ℝ, (∀ k, 0 ≤ m k) ∧
        (∑ k ∈ rgMomentumGrid T.basis θ, m k) * (2*Real.pi*H/(T.scale : ℝ))^3 ≤ C ∧
        ∀ (z u : ℝ × ℝ), ‖u‖ ≤ 2*Real.pi*H/(T.scale : ℝ) →
          ‖iteratedFDeriv ℝ 3
            (rgQuarticLogRegularization (T.scale : ℝ)⁻¹ ∘
              physicalDressedDispersion (F.physicalSetup y)) (z + u)‖ ≤ m (rgFourierProjection z) := by
  let P := F.physicalSetup y
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
  let L := 2*Real.pi*H
  let d := min (Real.pi / (3*H)) Real.pi
  let K := ((1+d)/d)^2 + 2*((2+d)/d)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hd : 0 < d := lt_min (by positivity) Real.pi_pos
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C₀, hC₀, hder⟩ := rgDressedQuarticLogRegularization_thirdDerivative F y
  refine ⟨C₀*(1+L)^3 * (2*K) * L^3, by positivity, ?_⟩
  intro T hT θ
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast T.scale.pos
  let r (k p : FourierTorus) := ((1 + N * dist k p)^3)⁻¹
  let m (k : FourierTorus) := C₀*(1+L)^3 * N^3 * (r k p₁ + r k p₂)
  have hr (k p : FourierTorus) : 0 ≤ r k p := by dsimp [r]; positivity
  refine ⟨m, fun k => by dsimp [m]; positivity, ?_, ?_⟩
  · have h₁ : (∑ k ∈ rgMomentumGrid T.basis θ, r k p₁) ≤ K :=
      rgMomentumGrid_sum_regularizedInvCube_le T hH hT θ p₁
    have h₂ : (∑ k ∈ rgMomentumGrid T.basis θ, r k p₂) ≤ K :=
      rgMomentumGrid_sum_regularizedInvCube_le T hH hT θ p₂
    change (∑ k ∈ rgMomentumGrid T.basis θ, m k) * (L/N)^3 ≤ _
    simp only [m, ← Finset.mul_sum, Finset.sum_add_distrib]
    calc
      _ ≤ (C₀*(1+L)^3*N^3 * (2*K)) * (L/N)^3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp [hN.ne'] <;> ring
  · intro z u hu
    have hx : dist (rgFourierProjection (z+u)) (rgFourierProjection z) ≤ ‖u‖ := by
      rw [show rgFourierProjection (z+u) = rgFourierProjection u + rgFourierProjection z by
        apply Prod.ext <;> simp [rgFourierProjection, add_comm]]
      have htrans : dist (rgFourierProjection u + rgFourierProjection z) (rgFourierProjection z) =
          ‖rgFourierProjection u‖ := by simpa using
        (dist_add_right (rgFourierProjection u) 0 (rgFourierProjection z))
      rw [htrans]
      change max ‖(u.1 : AddCircle (2*Real.pi))‖ ‖(u.2 : AddCircle (2*Real.pi))‖ ≤ _
      exact max_le_max (QuotientAddGroup.norm_mk_le_norm) (QuotientAddGroup.norm_mk_le_norm)
    have hsample (p : FourierTorus) :
        1 + N * dist (rgFourierProjection z) p ≤
          (1+L) * (1 + N * dist (rgFourierProjection (z+u)) p) := by
      have ht := dist_triangle (rgFourierProjection z) (rgFourierProjection (z+u)) p
      rw [dist_comm (rgFourierProjection z) (rgFourierProjection (z+u))] at ht
      have ht := ht.trans (add_le_add (hx.trans hu) le_rfl)
      have ht' := mul_le_mul_of_nonneg_left ht hN.le
      change N * dist (rgFourierProjection z) p ≤ N * (L/N + _) at ht'
      rw [mul_add, mul_div_cancel₀ _ hN.ne'] at ht'
      nlinarith [mul_nonneg hL.le (mul_nonneg hN.le
        (dist_nonneg (x := rgFourierProjection (z+u)) (y := p)))]
    have hsingle (p : FourierTorus) :
        C₀ / (dist (rgFourierProjection (z+u)) p + N⁻¹)^3 ≤ C₀*(1+L)^3*N^3*r (rgFourierProjection z) p := by
      let a := dist (rgFourierProjection (z+u)) p
      let b := dist (rgFourierProjection z) p
      have hmain : (1+N*b) ≤ (1+L)*N*(a+N⁻¹) := by
        convert hsample p using 1
        field_simp [hN.ne']
        <;> ring
      change C₀ / (a+N⁻¹)^3 ≤ C₀*(1+L)^3*N^3*((1+N*b)^3)⁻¹
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1+N*b) hmain 3) hC₀.le
      simpa only [mul_pow, mul_assoc] using hh
    refine (hder N⁻¹ (inv_pos.mpr hN) (inv_le_one_of_one_le₀ hN₁) (z+u)).trans ?_
    rcases le_total (dist (rgFourierProjection (z+u)) p₁)
        (dist (rgFourierProjection (z+u)) p₂) with h | h
    · rw [min_eq_left h]
      exact (hsingle p₁).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hr _ _)) (by positivity))
    · rw [min_eq_right h]
      exact (hsingle p₂).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hr _ _)) (by positivity))

end TiltedIsing.Impl.Transfer
end
