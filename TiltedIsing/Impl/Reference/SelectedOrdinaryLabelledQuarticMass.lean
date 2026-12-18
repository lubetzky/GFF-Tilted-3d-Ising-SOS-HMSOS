-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticLift
public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetTransport
import all TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticJet
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # Variation of the coherent quartic Taylor trim -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem diameter_le_steiner_sq {G : Type*} [PseudoMetricSpace G]
    (X : Finset G) :
    Metric.diam (X : Set G) ≤ referenceUV_steinerLength X ^ 2 := by
  apply Metric.diam_le_of_forall_dist_le (sq_nonneg _)
  intro a ha b hb
  rw [← Real.sq_sqrt (dist_nonneg (x := a) (y := b))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (referenceUV_sqrt_dist_le_steinerLength ha hb) 2

private theorem displacement_pow_mul_halfWeight_le {I : Type*} [Fintype I]
    (κ : ℝ) (hκ : 0 < κ) (u : I → ℝ × ℝ) (pin i : I) (hpin : u pin = 0)
    (N : ℝ) (hN : 0 ≤ N)
    (hℓ : referenceUV_steinerLength (Finset.univ.image u) ≤ N+1) (p : ℕ) :
    ENNReal.ofReal (‖u i‖^p) * referencePlanar_steinerWeight κ ((1/2 : ℝ) • u) ≤
      ENNReal.ofReal ((4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4)) *
        Real.exp (2*κ*(N+1))) := by
  classical
  letI : Nonempty I := ⟨pin⟩
  let X := Finset.univ.image u
  let b := N+1
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hℓ₀ : 0 ≤ referenceUV_steinerLength X :=
    referenceUV_steinerLength_nonneg _ (Finset.univ_nonempty.image _)
  have hdist : ‖u i‖ ≤ b^2 := by
    have h := referenceUV_sqrt_dist_le_steinerLength
      (Finset.mem_image_of_mem u (Finset.mem_univ i))
      (Finset.mem_image_of_mem u (Finset.mem_univ pin))
    rw [hpin, dist_zero_right] at h
    exact (Real.sq_sqrt (norm_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.trans hℓ) 2)
  have hdiam := (diameter_le_steiner_sq X).trans (pow_le_pow_left₀ hℓ₀ hℓ 2)
  refine (mul_le_mul' le_rfl (halfPlanarSteinerWeight_le κ hκ.le u)).trans ?_
  change ENNReal.ofReal (‖u i‖^p) *
    ENNReal.ofReal (referenceUV_steinerWeight (3*κ/4) X) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb₂ : 1 ≤ b^2 := one_le_pow₀ hb
  let q := 2*p+4
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have hpow : b^q ≤ ((q.factorial : ℝ) / (κ/2)^q) * Real.exp ((κ/2)*b) := by
    have h := Real.pow_div_factorial_le_exp (x := (κ/2)*b) (by positivity) q
    rw [mul_pow] at h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos (half_pos hκ) q)).mpr
    rw [mul_comm (b^q)]
    simpa only [mul_comm (Real.exp _) (q.factorial : ℝ)] using (div_le_iff₀ hfac).mp h
  unfold referenceUV_steinerWeight
  calc
    _ ≤ ((b^2)^p * (2*b^2)^2) * Real.exp (2*(3*κ/4)*b) := by
      rw [← mul_assoc]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
      · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdist p)
          (pow_le_pow_left₀ (by positivity) (by linarith only [hdiam, hb₂]) 2)
          (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left hℓ (by positivity)
    _ = 4*b^q * Real.exp (2*(3*κ/4)*b) := by
      rw [show b^q = (b^2)^p * b^4 by simp only [q, pow_add, pow_mul]]
      ring
    _ ≤ (4*((q.factorial : ℝ) / (κ/2)^q) * Real.exp ((κ/2)*b)) *
        Real.exp (2*(3*κ/4)*b) :=
      mul_le_mul_of_nonneg_right
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 4))
        (Real.exp_nonneg _)
    _ = _ := by
      change _ = (4 * (q.factorial : ℝ) / (κ/2)^q) * Real.exp (2*κ*(N+1))
      rw [mul_assoc, ← Real.exp_add]
      rw [show (κ/2)*b + 2*(3*κ/4)*b = 2*κ*(N+1) by dsimp [b]; ring]
      ring

private theorem exp_steinerLength_le_weight {G : Type*} [PseudoMetricSpace G]
    (κ : ℝ) (X : Finset G) :
    Real.exp (2*κ*referenceUV_steinerLength X) ≤ referenceUV_steinerWeight κ X := by
  have hdiam : 1 ≤ 1 + Metric.diam (X : Set G) :=
    le_add_of_nonneg_right Metric.diam_nonneg
  unfold referenceUV_steinerWeight
  exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right
    (one_le_pow₀ hdiam) (Real.exp_nonneg _))

/-- Taylor density on a coherently lifted pinned word.
The input spatial weight is at side `T`, and the output uses the
same exponent at side `T/2` in outgoing units. The coefficient carries
the displacement in its density. This bound also applies to a signed
input measure obtained by inserting an image character. -/
theorem nativeTaylorJet_coherent_halfRadius_moment_le
    {I : Type*} [Fintype I] (T κ : ℝ) [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (pin i : I) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : (I → ℝ × ℝ) → (I → ℝ × ℝ)) (hu : Measurable u)
    (hpin : ∀ x, u x pin = 0)
    (hℓ : ∀ x, referenceUV_steinerLength (Finset.univ.image (u x)) ≤
      referenceUV_steinerLength
        (Finset.univ.image (referenceUV_relativeTorusPositions T pin x)) + 1)
    (k p : ℕ) (m : (I → ℝ × ℝ) → ℝ) (hm : Measurable m) (hMoment : ∀ x, ‖m x‖ ≤ ‖u x i‖^p) :
    let J := referencePlanar_p115_taylorJetMeasure k μ u m
    (∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂J.variation) ≤
      ENNReal.ofReal (4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ)) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  classical
  intro J
  letI : Nonempty I := ⟨pin⟩
  let W (y : I → ℝ × ℝ) := referencePlanar_steinerWeight κ ((1/2 : ℝ) • y)
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (show Measurable
      (fun y : I → ℝ × ℝ => (1/2 : ℝ) • y) by fun_prop)
  have hmono (x : I → ℝ × ℝ) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) : W (a • u x) ≤ W (u x) := by
    change referencePlanar_steinerWeight κ ((1/2 : ℝ) • (a • u x)) ≤ _
    rw [smul_comm (1/2 : ℝ) a]
    exact referencePlanar_p115_steinerWeight_smul_le a _ ha.1.le ha.2 hκ.le _
  refine (lintegral_mono (fun y => referencePlanar_torusSteinerWeight_le_planar
    (T/2) κ hκ.le ((1/2 : ℝ) • y))).trans ?_
  refine (referencePlanar_p115_taylorJetMeasure_weightedVariation_le
    k μ u hu m hm W hW hmono).trans ?_
  rw [← lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable T κ)]
  apply lintegral_mono
  intro x
  let X := Finset.univ.image (referenceUV_relativeTorusPositions T pin x)
  let N := referenceUV_steinerLength X
  have hN : 0 ≤ N := referenceUV_steinerLength_nonneg X (Finset.univ_nonempty.image _)
  refine (mul_le_mul' ?_ le_rfl).trans ((displacement_pow_mul_halfWeight_le κ hκ
    (u x) pin i (hpin x) N hN (hℓ x) p).trans ?_)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hMoment x)
  dsimp only
  rw [← referenceUV_torusSteinerWeight_wrap T κ pin x]
  have he : referenceUV_torusSteinerWeight T κ (referenceUV_wrapReanchor T pin x) =
      ENNReal.ofReal (referenceUV_steinerWeight κ X) := by
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
    simp only [X, referenceUV_wrapReanchor, Function.comp_apply, referenceUV_squareCellLift_quotient]
  rw [he, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2*κ*(N+1) = 2*κ + 2*κ*N by ring, Real.exp_add]
  calc
    _ = (4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ)) * Real.exp (2*κ*N) := by ring
    _ ≤ (4 * ((2*p+4).factorial : ℝ) / (κ/2)^(2*p+4) * Real.exp (2*κ)) * referenceUV_steinerWeight κ X :=
      mul_le_mul_of_nonneg_left (exp_steinerLength_le_weight κ X) (by positivity)

/-- First-order Taylor density on a coherently lifted quartic word.
The input spatial weight is at side `T`, and the output uses the
same exponent at side `T/2` in outgoing units. The coefficient carries
the displacement in its density. This bound also applies to a signed
input measure obtained by inserting an image character. -/
theorem selectedOrdinaryQuarticJet_coherent_halfRadius_mass_le
    {I : Type*} [Fintype I] (T κ : ℝ) [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (pin i : I) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : (I → ℝ × ℝ) → (I → ℝ × ℝ)) (hu : Measurable u)
    (hpin : ∀ x, u x pin = 0)
    (hℓ : ∀ x, referenceUV_steinerLength (Finset.univ.image (u x)) ≤
      referenceUV_steinerLength
        (Finset.univ.image (referenceUV_relativeTorusPositions T pin x)) + 1)
    (m : (I → ℝ × ℝ) → ℝ) (hm : Measurable m) (hMoment : ∀ x, ‖m x‖ ≤ ‖u x i‖) :
    let J := referencePlanar_p115_taylorJetMeasure 0 μ u m
    (∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂J.variation) ≤
      ENNReal.ofReal (8 * 720 / (κ/2)^6 * Real.exp (2*κ)) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  have h := nativeTaylorJet_coherent_halfRadius_moment_le
    T κ hκ pin i μ u hu hpin hℓ 0 1 m hm (by simpa only [pow_one] using hMoment)
  norm_num [Nat.factorial_succ] at h
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- The same coherent chart supplies the six quartic displacement
densities. Both densities attached to the pin vanish. -/
theorem exists_selectedOrdinaryQuarticJet_coherent_halfRadius_mass_le
    (T κ : ℝ) [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (pin : Fin 4 ⊕ Fin 0) :
    let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
    ∃ u : X → X, Measurable u ∧ (∀ x, u x pin = 0) ∧
      (∀ x i, referenceUV_toSquareTorus T (u x i) = referenceUV_relativeTorusPositions T pin x i) ∧
      ∀ (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (i : Fin 4 ⊕ Fin 0) (j : Fin 2),
        let m (x : X) := ![(u x i).1,(u x i).2] j
        let J := referencePlanar_p115_taylorJetMeasure 0 μ u m
        (∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂J.variation) ≤
          ENNReal.ofReal (8 * 720 / (κ/2)^6 * Real.exp (2*κ)) *
            ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  obtain ⟨u, hu, hpin, hq, hℓ, _⟩ := exists_measurableOrdinarySteinerTuple_lift T pin 1 zero_lt_one
  refine ⟨u, hu, hpin, hq, ?_⟩
  intro μ hμ i j m J
  have hmeas := (measurable_pi_apply i).comp hu
  have hm : Measurable m := by
    fin_cases j
    · exact hmeas.fst
    · exact hmeas.snd
  have hMoment (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) : ‖m x‖ ≤ ‖u x i‖ := by
    fin_cases j
    · exact norm_fst_le _
    · exact norm_snd_le _
  exact selectedOrdinaryQuarticJet_coherent_halfRadius_mass_le
    T κ hκ pin i μ u hu hpin (fun x => (hℓ x).le) m hm hMoment

end TiltedIsing.Impl.Reference.Packet7R1
