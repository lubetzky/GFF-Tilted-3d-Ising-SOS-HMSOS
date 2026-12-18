-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarQuadraticJetRealization
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # The two-derivative mass at the next native radius -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem quadraticDisplacement_sq_le_exp {κ d : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d) :
    d^2 ≤ (24 / (κ/2)^4) * Real.exp ((κ/2) * Real.sqrt d) := by
  have h := Real.pow_div_factorial_le_exp (x := (κ/2) * Real.sqrt d) (by positivity) 4
  norm_num [mul_pow, show Real.sqrt d ^ 4 = d^2 by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hd]] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos (half_pos hκ) 4)).mpr
  rw [mul_comm (d^2) ((κ/2)^4)]
  simpa only [mul_comm (Real.exp _) (24 : ℝ)] using
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp h

private theorem edgeWeight_le_torusSteiner
    {I : Type*} [Fintype I] [Nonempty I] (T κ : ℝ) [Fact (0 < T)] (hκ : 0 ≤ κ)
    (x : I → ℝ × ℝ) (a b : I) :
    let q (l : I) := referenceUV_toSquareTorus T (x l)
    ENNReal.ofReal ((1 + dist (q a) (q b))^2 * Real.exp (2*κ*Real.sqrt (dist (q a) (q b)))) ≤
      referenceUV_torusSteinerWeight T κ x := by
  classical
  intro q
  let E : Finset (ReferenceUVSquareTorus T) := {q a, q b}
  let S : Finset (ReferenceUVSquareTorus T) := Finset.univ.image q
  have hES : E ⊆ S := by
    intro z hz
    rcases (by simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hz :
      z = q a ∨ z = q b) with rfl | rfl
    · exact Finset.mem_image_of_mem q (Finset.mem_univ a)
    · exact Finset.mem_image_of_mem q (Finset.mem_univ b)
  have hE : referenceUV_steinerWeight κ E =
      (1 + dist (q a) (q b))^2 * Real.exp (2*κ*Real.sqrt (dist (q a) (q b))) := by
    unfold E referenceUV_steinerWeight
    rw [referenceUV_steinerLength_pair, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair]
  rw [← hE]
  exact ENNReal.ofReal_le_ofReal
    (referenceUV_steinerWeight_mono κ hκ (Finset.univ_nonempty.image q) hES)

private theorem halfEdgeWeight_measurable (κ : ℝ) :
    Measurable (fun y : ℝ × ℝ => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0)) := by
  unfold referenceUV_steinerEdgeWeight
  exact (show Continuous (fun y : ℝ × ℝ =>
    (1 + dist ((1/2 : ℝ) • y) 0)^2 * Real.exp (2*κ*Real.sqrt (dist ((1/2 : ℝ) • y) 0))) by
    fun_prop).measurable.ennreal_ofReal

/-- Each of the four signed Taylor coefficient measures of a pinned
quadratic word has a weighted mass at the next native radius. The
radius is halved in the output weight, so the spatial exponent stays
fixed while paying both displacement factors (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
The displacement chart is already in incoming shell units. -/
theorem selectedOrdinaryQuadraticJet_halfRadius_mass_le
    {I : Type*} [Fintype I] [Nonempty I] (T κ : ℝ) [Fact (0 < T)] (hκ : 0 < κ)
    (a b : I) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (i j : Fin 2) :
    let u (x : I → ℝ × ℝ) := referenceUV_squareCellLift T
      (referenceUV_toSquareTorus T (x a) - referenceUV_toSquareTorus T (x b))
    let c (y : ℝ × ℝ) : Fin 2 → ℝ := ![y.1, y.2]
    let ν := referencePlanar_p115_taylorJetMeasure 1 μ u (fun x => c (u x) i * c (u x) j)
    (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0) ∂ν.variation) ≤
      ENNReal.ofReal (24 / (κ/2)^4) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  classical
  intro u c ν
  let W (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0)
  let m (x : I → ℝ × ℝ) := c (u x) i * c (u x) j
  let C : ℝ := 24 / (κ/2)^4
  have hu : Measurable u :=
    (referenceUV_squareCellLift_measurable T).comp
      (((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply a)).sub
        ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply b)))
  have hc (l : Fin 2) : Measurable (fun x => c (u x) l) := by
    fin_cases l
    · exact hu.fst
    · exact hu.snd
  have hnorm (l : Fin 2) (y : ℝ × ℝ) : ‖c y l‖ ≤ ‖y‖ := by
    fin_cases l
    · exact norm_fst_le y
    · exact norm_snd_le y
  have hW (y : ℝ × ℝ) :
      W y = ENNReal.ofReal ((1 + ‖y‖/2)^2 * Real.exp (2*κ*Real.sqrt (‖y‖/2))) := by
    simp [W, referenceUV_steinerEdgeWeight, norm_smul,
      div_eq_mul_inv, mul_comm]
  have hmono (x : I → ℝ × ℝ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : W (t • u x) ≤ W (u x) := by
    have hd : ‖t • u x‖ ≤ ‖u x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [hW, hW]
    apply ENNReal.ofReal_le_ofReal
    gcongr
  refine (referencePlanar_p115_taylorJetMeasure_weightedVariation_le 1 μ u hu m
    ((hc i).mul (hc j)) W (halfEdgeWeight_measurable κ) hmono).trans ?_
  rw [← lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable T κ)]
  apply lintegral_mono
  intro x
  let d := ‖u x‖
  let q l := referenceUV_toSquareTorus T (x l)
  have hda : d = dist (q a) (q b) := by
    rw [dist_eq_norm]
    exact referenceUV_squareCellLift_norm T Fact.out _
  have hEdge : ENNReal.ofReal ((1+d)^2 * Real.exp (2*κ*Real.sqrt d)) ≤
      referenceUV_torusSteinerWeight T κ x := by
    rw [hda]
    exact edgeWeight_le_torusSteiner T κ hκ.le x a b
  have hsqrt : Real.sqrt (d/2) ≤ (3/4)*Real.sqrt d := by
    have h : d/2 ≤ ((3/4)*Real.sqrt d)^2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      linarith only [norm_nonneg (u x)]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))
  have hexp : (κ/2)*Real.sqrt d + 2*κ*Real.sqrt (d/2) ≤ 2*κ*Real.sqrt d := by
    linarith only [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2*κ by positivity)]
  have hm : ‖m x‖ ≤ d^2 := by
    rw [show m x = c (u x) i * c (u x) j from rfl, norm_mul, pow_two]
    exact mul_le_mul (hnorm i _) (hnorm j _) (norm_nonneg _) (norm_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ‖m x‖ₑ * W (u x) ≤ ENNReal.ofReal C * referenceUV_torusSteinerWeight T κ x
  rw [hW, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul' (a := ENNReal.ofReal C) le_rfl hEdge)
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (C * Real.exp ((κ/2)*Real.sqrt d)) *
        ((1+d/2)^2 * Real.exp (2*κ*Real.sqrt (d/2))) :=
      mul_le_mul_of_nonneg_right (hm.trans (quadraticDisplacement_sq_le_exp hκ (norm_nonneg _)))
        (by positivity)
    _ = C * ((1+d/2)^2 * Real.exp ((κ/2)*Real.sqrt d + 2*κ*Real.sqrt (d/2))) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul (pow_le_pow_left₀ (by positivity)
        (by linarith only [norm_nonneg (u x)]) _) (Real.exp_le_exp.mpr hexp)
        (Real.exp_nonneg _) (by positivity)

end TiltedIsing.Impl.Reference.Packet7R1
