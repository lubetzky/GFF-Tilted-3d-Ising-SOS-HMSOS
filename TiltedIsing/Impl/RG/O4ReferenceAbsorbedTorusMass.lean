-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedTorusDecay
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.ReferenceUVShellMass
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Weighted Haar mass of an absorbed shell line -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A momentum-dependent scalar multiplier preserves the
antiperiodic character of each Fourier summand. -/
theorem o4SpatialWeightedShellKernel_add_image
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool)
    (F : (ℝ × ℝ) → ℂ) (x : ℝ × ℝ) (k : ℤ × ℤ) :
    o4SpatialWeightedShellKernel L hL N h chirality F
        (x + (L*(k.1 : ℝ),L*(k.2 : ℝ))) =
      referenceDensityTorusImageSign k * o4SpatialWeightedShellKernel L hL N h chirality F x := by
  simp only [o4SpatialWeightedShellKernel, referenceTorus_rawPhase_add_image L hL,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- The absolute value of the absorbed kernel is well defined on the
torus edge displacement, including displacements across the seam. -/
theorem o4SpatialWeightedShellKernel_norm_cellLift
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N : ℕ) (h : ℤ)
    (chirality : Bool) (F : (ℝ × ℝ) → ℂ) (x : ℝ × ℝ) :
    ‖o4SpatialWeightedShellKernel L hL N h chirality F
        (referenceUV_squareCellLift L (referenceUV_toSquareTorus L x))‖ =
      ‖o4SpatialWeightedShellKernel L hL N h chirality F x‖ := by
  let y := referenceUV_squareCellLift L (referenceUV_toSquareTorus L x)
  let k := referenceUV_liftImageIndex L x y
  have hy : y = x + referenceUV_imageDisplacement L k :=
    referenceUV_add_image_of_quotient_eq L x y (referenceUV_squareCellLift_quotient L _)
  change ‖o4SpatialWeightedShellKernel L hL N h chirality F y‖ = _
  rw [hy, referenceUV_imageDisplacement, o4SpatialWeightedShellKernel_add_image, norm_mul]
  have hs : ‖referenceDensityTorusImageSign k‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  rw [hs, one_mul]

/-- The absorbed shell line integrated over the central cell pays
two spatial moments and a stretched exponential in shell units.
The constants precede the period, UV depth, shell and scalar. -/
theorem o4SpatialAbsorbedShell_weighted_mass (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool) (z : ℂ) (κ : ℝ),
        h ≤ N → ‖z‖ ≤ 1/2 → cstar ≤ L * (2 : ℝ)^h → κ ≤ κ₀ →
        let s := (2 : ℝ)^h
        (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2),
          ‖o4SpatialWeightedShellKernel L hL N h chirality (o4SpatialAbsorptionFactor h z) x‖ *
            ((1+s*‖x‖)^2 * Real.exp (2*κ*Real.sqrt (s*‖x‖)))) ≤ C / s := by
  obtain ⟨A,a,hA,ha,H⟩ := o4SpatialAbsorbedShell_decay cstar hcstar
  let G := fun x : ℝ × ℝ => (1+‖x‖)^2 * Real.exp (-(a/2)*Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := referenceUV_planar_weight_integrable (a/2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨a/4,A*(I+1),by positivity,by positivity,?_⟩
  intro L hL N h chirality z κ hh hz hstop hκ s
  have hs : 0 < s := by dsimp [s]; positivity
  let F := fun x : ℝ × ℝ =>
    ‖o4SpatialWeightedShellKernel L hL N h chirality (o4SpatialAbsorptionFactor h z) x‖ *
      ((1+s*‖x‖)^2 * Real.exp (2*κ*Real.sqrt (s*‖x‖)))
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  have hF : Continuous F := by
    unfold F o4SpatialWeightedShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hFi : IntegrableOn F B := hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hGi : Integrable (fun x : ℝ × ℝ => A*s*G (s • x)) :=
    ((hG.comp_smul hs.ne').const_mul _)
  have hdom (x : ℝ × ℝ) (hx : x ∈ B) : F x ≤ A*s*G (s • x) := by
    have hnorm : ‖x‖ ≤ L/2 := by simpa [B, dist_zero_right] using hx
    have he : 2*κ*Real.sqrt (s*‖x‖) ≤ (a/2)*Real.sqrt (s*‖x‖) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc
      F x ≤ (A*s*Real.exp (-a*Real.sqrt (s*‖x‖))) *
          ((1+s*‖x‖)^2*Real.exp ((a/2)*Real.sqrt (s*‖x‖))) := by
        unfold F
        gcongr
        exact H L hL N h chirality z hh hz hstop x hnorm
      _ = A*s*G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [show -(a/2)*Real.sqrt (s*‖x‖) =
          -a*Real.sqrt (s*‖x‖)+(a/2)*Real.sqrt (s*‖x‖) by ring, Real.exp_add]
        ring
  change (∫ x in B, F x) ≤ _
  calc
    _ ≤ ∫ x in B, A*s*G (s • x) :=
      setIntegral_mono_on hFi hGi.integrableOn measurableSet_closedBall hdom
    _ ≤ ∫ x, A*s*G (s • x) :=
      setIntegral_le_integral hGi (Filter.Eventually.of_forall fun _ => by dsimp [G]; positivity)
    _ = A*I/s := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le),
        show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change A*s*((s^2)⁻¹*I) = _
      field_simp
    _ ≤ _ := by gcongr; linarith

/-- The same bound against the Haar measure used in connected
shell integrals, with the edge displacement lifted to the central cell. -/
theorem o4SpatialAbsorbedShell_weighted_haar_mass (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N : ℕ) (h : ℤ)
        (chirality : Bool) (z : ℂ) (κ : ℝ),
        h ≤ N → ‖z‖ ≤ 1/2 → cstar ≤ L * (2 : ℝ)^h → κ ≤ κ₀ →
        let s := (2 : ℝ)^h
        let F := fun x : ℝ × ℝ =>
          ‖o4SpatialWeightedShellKernel L hL N h chirality (o4SpatialAbsorptionFactor h z) x‖ *
            ((1+s*‖x‖)^2 * Real.exp (2*κ*Real.sqrt (s*‖x‖)))
        (∫⁻ y, ENNReal.ofReal (F (referenceUV_squareCellLift L y)) ∂volume) ≤
          ENNReal.ofReal (C / s) := by
  obtain ⟨κ₀,C,hκ₀,hC,H⟩ := o4SpatialAbsorbedShell_weighted_mass cstar hcstar
  refine ⟨κ₀,C,hκ₀,hC,?_⟩
  intro L _ hL N h chirality z κ hh hz hstop hκ s F
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hF : Continuous F := by
    unfold F o4SpatialWeightedShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hi : Integrable F m := hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hn : 0 ≤ᵐ[m] F := Filter.Eventually.of_forall fun x => by unfold F; positivity
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hF.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_le_ofReal (H L hL N h chirality z κ hh hz hstop hκ)

/-- Edge mass in the coefficient-measure coordinates, before
changing physical distances to shell units. -/
@[expose] noncomputable def o4SpatialAbsorbedEdgeMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N : ℕ) (h : ℤ)
    (chirality : Bool) (z : ℂ) (κ : ℝ) (q : ReferenceUVSquareTorus L) : ℝ≥0∞ :=
  let x := referenceUV_squareCellLift L q
  ENNReal.ofReal (‖o4SpatialWeightedShellKernel L hL N h chirality
    (o4SpatialAbsorptionFactor h z) x‖ * ((1+‖x‖)^2*Real.exp (2*κ*Real.sqrt ‖x‖)))

/-- The physical edge mass is measurable in its torus displacement. -/
theorem o4SpatialAbsorbedEdgeMass_measurable
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N : ℕ) (h : ℤ)
    (chirality : Bool) (z : ℂ) (κ : ℝ) :
    Measurable (o4SpatialAbsorbedEdgeMass L hL N h chirality z κ) := by
  have hc : Continuous (fun x : ℝ × ℝ =>
      ‖o4SpatialWeightedShellKernel L hL N h chirality (o4SpatialAbsorptionFactor h z) x‖ *
        ((1+‖x‖)^2*Real.exp (2*κ*Real.sqrt ‖x‖))) := by
    unfold o4SpatialWeightedShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  exact hc.measurable.ennreal_ofReal.comp (referenceUV_squareCellLift_measurable L)

/-- The absorbed edge mass can be evaluated with any lifts of the
endpoints and the physical Steiner weight between them. -/
theorem o4SpatialAbsorbedEdgeMass_eq
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N : ℕ) (h : ℤ)
    (chirality : Bool) (z : ℂ) (κ : ℝ) (x y : ℝ × ℝ) :
    o4SpatialAbsorbedEdgeMass L hL N h chirality z κ (referenceUV_toSquareTorus L (x-y)) =
      ENNReal.ofReal (‖o4SpatialWeightedShellKernel L hL N h chirality
        (o4SpatialAbsorptionFactor h z) (x-y)‖ *
        referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L x)
          (referenceUV_toSquareTorus L y)) := by
  have he : referenceUV_toSquareTorus L (x-y) =
      referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y :=
    Prod.ext (AddCircle.coe_sub L x.1 y.1) (AddCircle.coe_sub L x.2 y.2)
  simp only [o4SpatialAbsorbedEdgeMass, referenceUV_steinerEdgeWeight]
  rw [o4SpatialWeightedShellKernel_norm_cellLift L hL, referenceUV_squareCellLift_norm L hL,
    he, dist_eq_norm]

/-- Passing to physical distances costs the explicit second moment
factor at an infrared scale. For the first absorbed shell this is a
fixed numerical factor, independent of the member and both cutoffs. -/
theorem o4SpatialAbsorbedEdgeMass_lintegral_le (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (N : ℕ) (h : ℤ)
        (chirality : Bool) (z : ℂ) (κ : ℝ),
        h ≤ N → ‖z‖ ≤ 1/2 → cstar ≤ L * (2 : ℝ)^h →
        κ ≤ κ₀ * Real.sqrt ((2 : ℝ)^h) →
        (∫⁻ q, o4SpatialAbsorbedEdgeMass L hL N h chirality z κ q ∂volume) ≤
          ENNReal.ofReal (C / (2 : ℝ)^h * (max 1 ((2 : ℝ)^h)⁻¹)^2) := by
  obtain ⟨κ₀,C,hκ₀,hC,H⟩ := o4SpatialAbsorbedShell_weighted_haar_mass cstar hcstar
  refine ⟨κ₀,C,hκ₀,hC,?_⟩
  intro L _ hL N h chirality z κ hh hz hstop hκ
  let s := (2 : ℝ)^h
  let R := max (1 : ℝ) s⁻¹
  let F (q : ReferenceUVSquareTorus L) :=
    let x := referenceUV_squareCellLift L q
    ENNReal.ofReal (‖o4SpatialWeightedShellKernel L hL N h chirality
        (o4SpatialAbsorptionFactor h z) x‖ *
      ((1+s*‖x‖)^2*Real.exp (2*κ₀*Real.sqrt (s*‖x‖))))
  have hs : 0 < s := by dsimp [s]; positivity
  have hR : 1 ≤ R := le_max_left _ _
  have hRs : 1 ≤ R*s := by
    simpa only [inv_mul_cancel₀ hs.ne'] using
      mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) s⁻¹) hs.le
  have hdom (q : ReferenceUVSquareTorus L) :
      o4SpatialAbsorbedEdgeMass L hL N h chirality z κ q ≤ ENNReal.ofReal (R^2)*F q := by
    let x := referenceUV_squareCellLift L q
    have hweight : 1+‖x‖ ≤ R*(1+s*‖x‖) := by
      have hx := mul_le_mul_of_nonneg_right hRs (norm_nonneg x)
      nlinarith only [hR,hx]
    have hexp : 2*κ*Real.sqrt ‖x‖ ≤ 2*κ₀*Real.sqrt (s*‖x‖) := by
      rw [Real.sqrt_mul hs.le]
      have hx := mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg ‖x‖)
      nlinarith only [hx]
    rw [← ENNReal.ofReal_mul (sq_nonneg R)]
    apply ENNReal.ofReal_le_ofReal
    let K := ‖o4SpatialWeightedShellKernel L hL N h chirality
      (o4SpatialAbsorptionFactor h z) x‖
    change K*((1+‖x‖)^2*Real.exp _) ≤ R^2*(K*((1+s*‖x‖)^2*Real.exp _))
    calc
      _ ≤ K*((R*(1+s*‖x‖))^2*Real.exp (2*κ₀*Real.sqrt (s*‖x‖))) := by
        gcongr
      _ = _ := by ring
  have hF : Measurable F := by
    have hFc : Continuous (fun x : ℝ × ℝ =>
        ‖o4SpatialWeightedShellKernel L hL N h chirality (o4SpatialAbsorptionFactor h z) x‖ *
          ((1+s*‖x‖)^2*Real.exp (2*κ₀*Real.sqrt (s*‖x‖)))) := by
      unfold o4SpatialWeightedShellKernel referenceDensityTorusRawFourierPhase
      fun_prop
    exact hFc.measurable.ennreal_ofReal.comp (referenceUV_squareCellLift_measurable L)
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal (R^2)*F q := lintegral_mono hdom
    _ = ENNReal.ofReal (R^2) * ∫⁻ q, F q := lintegral_const_mul _ hF
    _ ≤ ENNReal.ofReal (R^2) * ENNReal.ofReal (C/s) :=
      mul_le_mul' le_rfl (H L hL N h chirality z κ₀ hh hz hstop le_rfl)
    _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

end TiltedIsing.Impl.RG
