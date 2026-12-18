-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLocalReadoutTail
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointCoefficients
import Mathlib.Tactic

/-! # Controlling the local readout on the actual central lift -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A rooted central lift pays at most twice the torus diameter and one
torus Steiner length per slot. This handles pairs lying on opposite sides
of a seam while using the weighted norm of the actual torus coefficient. -/
theorem referencePlanar_centralSteinerWeight_le_torus {I : Type*} [Fintype I]
    (j : I) (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (x : I → ℝ × ℝ) (hj : x j = 0) (hx : ∀ i, ‖x i‖ ≤ L/2) :
    referencePlanar_steinerWeight (κ / Fintype.card I) x ≤
      4 * referenceUV_torusSteinerWeight L κ x := by
  classical
  letI : Nonempty I := ⟨j⟩
  let p := fun i : I => referenceUV_toSquareTorus L (x i)
  let X := Finset.univ.image x
  let Y := Finset.univ.image p
  have hY : Y.Nonempty := Finset.univ_nonempty.image p
  have hroot (i : I) : dist (x i) (x j) = dist (p i) (p j) := by
    rw [hj, dist_zero_right]
    change ‖x i‖ = dist (referenceUV_toSquareTorus L (x i))
      (referenceUV_toSquareTorus L (x j))
    rw [hj, show referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 by rfl, dist_zero_right]
    exact (referencePlanar_norm_toSquareTorus L Fact.out (hx i)).symm
  have hp (i : I) : p i ∈ Y := Finset.mem_image_of_mem p (Finset.mem_univ _)
  have hstar : referenceUV_steinerLength X ≤
      (Fintype.card I : ℝ) * referenceUV_steinerLength Y := by
    have h := referenceUV_steinerLength_tuple_dist_le x (fun _ => x j)
    rw [Finset.image_const Finset.univ_nonempty, referenceUV_steinerLength_singleton,
      Real.dist_eq, sub_zero, abs_le] at h
    refine h.2.trans ?_
    calc
      _ ≤ ∑ _i : I, referenceUV_steinerLength Y := Finset.sum_le_sum fun i _ => by
        rw [hroot]
        exact referenceUV_sqrt_dist_le_steinerLength (hp i) (hp j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdiam : Metric.diam (X : Set (ℝ × ℝ)) ≤ 2 * Metric.diam (Y : Set (ReferenceUVSquareTorus L)) := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show a ∈ X from ha)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (show b ∈ X from hb)
    have hbnd (i : I) : dist (x i) (x j) ≤ Metric.diam (Y : Set (ReferenceUVSquareTorus L)) := by
      rw [hroot]
      exact Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded (hp i) (hp j)
    have hd := dist_triangle (x i) (x j) (x k)
    rw [dist_comm (x j) (x k)] at hd
    linarith [hbnd i, hbnd k]
  have hpoly : (1 + Metric.diam (X : Set (ℝ × ℝ)))^2 ≤
      4 * (1 + Metric.diam (Y : Set (ReferenceUVSquareTorus L)))^2 := by
    calc
      _ ≤ (2 * (1 + Metric.diam (Y : Set (ReferenceUVSquareTorus L))))^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hexp : 2 * (κ / Fintype.card I) * referenceUV_steinerLength X ≤
      2 * κ * referenceUV_steinerLength Y := by
    calc
      _ ≤ 2 * (κ / Fintype.card I) * (Fintype.card I * referenceUV_steinerLength Y) :=
        mul_le_mul_of_nonneg_left hstar (by positivity)
      _ = _ := by field_simp
  unfold referencePlanar_steinerWeight referenceUV_torusSteinerWeight
    referenceUV_steinerTupleWeight referenceUV_steinerWeight
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul hpoly (Real.exp_le_exp.mpr hexp) (by positivity) (by positivity)).trans_eq
    (by ring)

/-- The pinned torus coefficient lives in the central cell, including its seams. -/
theorem referencePlanar_torusCoefficient_central_ae {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    let μ := referenceUV_torusCoefficient (r := r) L hL v χ α M h n j
    ∀ᵐ x ∂μ.variation, ∀ i, ‖x i‖ ≤ L/2 := by
  intro μ
  have hwrap : referenceUV_wrappedCoefficientReanchor L j μ = μ :=
    (referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h n j j).symm
  have hdom := referenceUV_wrappedCoefficientReanchor_variation_le L j μ
  rw [hwrap] at hdom
  apply ae_mono hdom
  have hm : MeasurableSet {x : (Fin f ⊕ Fin q) → ℝ × ℝ | ∀ i, ‖x i‖ ≤ L/2} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (measurable_pi_apply i).norm measurable_const
  apply (ae_map_iff (referenceUV_wrapReanchor_measurable L j).aemeasurable hm).mpr
  filter_upwards [] with x i
  let z := referenceUV_relativeTorusPositions L j x i
  change ‖referenceUV_squareCellLift L z‖ ≤ L/2
  have hcell (u : AddCircle L) : |referenceUV_circleCellLift L u| ≤ L/2 := by
    have hu := (AddCircle.measurableEquivIoc L (-L/2) u).property
    change -L/2 < referenceUV_circleCellLift L u ∧
      referenceUV_circleCellLift L u ≤ -L/2+L at hu
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp only [referenceUV_squareCellLift, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (hcell z.1) (hcell z.2)

/-- The lifted finite-cutoff coefficient inherits the planar Steiner norm
at the reduced exponent, using the torus norm already controlled by the UV
construction. -/
theorem referencePlanar_torusCoefficient_centralSteinerMass_le {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) (κ : ℝ) (hκ : 0 ≤ κ) :
    let μ := referenceUV_torusCoefficient (r := r) L hL v χ α M h n j
    (∫⁻ x, referencePlanar_steinerWeight (κ / Fintype.card (Fin f ⊕ Fin q)) x
      ∂μ.variation) ≤ 4 * ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation := by
  intro μ
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have hcenter := referencePlanar_torusCoefficient_central_ae (r := r)
    L hL v hv χ α M h n j
  rw [← lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable L κ)]
  apply lintegral_mono_ae
  filter_upwards [hcenter,
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := r) L hL v hv χ α M h n j] with x hx hj
  exact referencePlanar_centralSteinerWeight_le_torus j L κ hκ x hj hx

/-- The lifted finite-volume and planar width-family local readouts differ
by their close-lift difference and an explicit far contribution.
The far contribution uses the original torus Steiner norm, including
configurations at the seam of the chosen period cell. -/
theorem referencePlanar_widthLocalMoment_sub_le_of_close
    {r f : ℕ} [Nonempty (Fin (r+0))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (w : ℝ) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin 0) (κ R Bclose BT BP : ℝ)
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hclose₀ : 0 ≤ Bclose)
    (hBT : 0 ≤ BT) (hBP : 0 ≤ BP)
    (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ)
    (hF : ∀ x, ‖F x‖ ≤ 1 + Metric.diam (Set.range x)) :
    let T := referenceUV_torusCoefficient (r := r) L hL v Fin.elim0 α M h n j
    let P := referencePlanar_widthCoefficient (r := r) w Fin.elim0 α h n j
    let k := κ / Fintype.card (Fin f ⊕ Fin 0)
    T.Integrable F → P.Integrable F →
    (∫⁻ x in {x | ∀ i j, dist (x i) (x j) ≤ R}, ‖F x‖ₑ ∂(T - P).variation) ≤
      ENNReal.ofReal Bclose →
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂T.variation) ≤ ENNReal.ofReal BT →
    (∫⁻ x, referencePlanar_steinerWeight k x ∂P.variation) ≤ ENNReal.ofReal BP →
    ‖referenceTorus_localMoment T F - referenceTorus_localMoment P F‖ ≤
      Bclose + Real.exp (-2 * k * √R) * (4*BT + BP) := by
  intro T P k hTF hPF hclose hT hP
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  apply referencePlanar_localMoment_sub_le_of_close_and_steiner T P F hTF hPF
    k R Bclose (4*BT+BP) (by positivity) hR hclose₀ (by positivity) hF hclose
  rw [lintegral_add_measure, ENNReal.ofReal_add (by positivity) hBP,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact add_le_add ((referencePlanar_torusCoefficient_centralSteinerMass_le (r := r)
    L hL v hv Fin.elim0 α M h n j κ hκ).trans (mul_le_mul' le_rfl hT)) hP

end TiltedIsing.Impl.RG
