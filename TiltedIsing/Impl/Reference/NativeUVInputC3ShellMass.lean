-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TorusShell
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Weighted UV shell mass for the Appendix C.3 regulator -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- For a central displacement each image is at least as far from zero
as the central displacement, and at least half the length of its period.
This permits separate reserves for spatial decay and image summation. -/
private theorem c3CentralImageDistances (L : ℝ) (hL : 0 < L)
    (x : ℝ × ℝ) (hx : ‖x‖ ≤ L / 2) (k : ℤ × ℤ) :
    ‖x‖ ≤ ‖x + (L * (k.1 : ℝ), L * (k.2 : ℝ))‖ ∧
    (L / 4) * momentumNorm (k.1, k.2) ≤ ‖x + (L * (k.1 : ℝ), L * (k.2 : ℝ))‖ := by
  let y : ℝ × ℝ := (k.1, k.2)
  let v : ℝ × ℝ := (L * (k.1 : ℝ), L * (k.2 : ℝ))
  have hv : v = L • y := rfl
  have hnormV : ‖v‖ = L * ‖y‖ := by rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  have hdim : momentumNorm y ≤ 2 * ‖y‖ := by
    have hs : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    exact (momentumNorm_le_sqrt_two_mul_productNorm y).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg y))
  have htriangle : ‖v‖ ≤ ‖x + v‖ + ‖x‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x + v) x
  by_cases hk : k = 0
  · subst k
    simp [momentumNorm, show ((0, 0) : ℝ × ℝ) = 0 by rfl]
  have hy : 1 ≤ ‖y‖ := by
    have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra! h
      exact hk (Prod.ext h.1 h.2)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases hne with h | h
    · apply le_max_of_le_left
      change (1 : ℝ) ≤ |(k.1 : ℝ)|
      exact_mod_cast Int.one_le_abs h
    · apply le_max_of_le_right
      change (1 : ℝ) ≤ |(k.2 : ℝ)|
      exact_mod_cast Int.one_le_abs h
  have hL' : L ≤ ‖v‖ := by rw [hnormV]; exact le_mul_of_one_le_right hL.le hy
  have hd : L * momentumNorm y ≤ 2 * ‖v‖ := by
    rw [hnormV]
    nlinarith [mul_le_mul_of_nonneg_left hdim hL.le]
  change ‖x‖ ≤ ‖x + v‖ ∧ L / 4 * momentumNorm y ≤ ‖x + v‖
  constructor <;> linarith

/-- The first, pointwise clause (P) for the physical finite
Fourier shell, including central displacements out to (L/2). -/
theorem nativeUVC3FiniteShell_decay (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool) (x : ℝ × ℝ),
        h ≤ N → cstar ≤ L * (2 : ℝ) ^ h → ‖x‖ ≤ L / 2 →
        ‖nativeUVC3FiniteShellKernel L hL N h chirality x‖ ≤
          C * (2 : ℝ) ^ h * Real.exp (-a * Real.sqrt ((2 : ℝ) ^ h * ‖x‖)) := by
  obtain ⟨C, a, hC, ha, hplanar⟩ := nativeUVC3ShellPropagator_inverse_fourier_decay
  let σ : ℝ := cstar / 4
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨K, hK, hsum⟩ := infrared_exp_sqrt_lattice_sum (a / 2) σ (by positivity) hσ
  obtain ⟨hg, hmass⟩ := hsum σ hσ le_rfl
  refine ⟨C * (K / σ ^ 2), a / 2, by positivity, by positivity, ?_⟩
  intro L hL N h chirality x hh hstop hx
  rw [nativeUVC3FiniteShell_eq_reflected_image L hL N h hh chirality]
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  let e := Real.exp (-(a / 2) * Real.sqrt (s * ‖x‖))
  let g := fun z : ℤ × ℤ =>
    Real.exp (-(a / 2) * Real.sqrt (σ * momentumNorm (z.1, z.2)))
  let F := fun z : ℤ × ℤ => referenceDensityTorusImageSign z *
    shellInverseFourierInterpolation (nativeUVC3ShellPropagator h chirality)
      (-(x + (L * (z.1 : ℝ), L * (z.2 : ℝ))))
  have hdom (z : ℤ × ℤ) : ‖F z‖ ≤ (C * s * e) * g z := by
    let u := x + (L * (z.1 : ℝ), L * (z.2 : ℝ))
    obtain ⟨hmin, himage⟩ := c3CentralImageDistances L hL x hx z
    have hnorm : ‖u‖ ≤ momentumNorm (-u) := by simpa using momentumProductNorm_le (-u)
    have hα : Real.sqrt (s * ‖x‖) ≤ Real.sqrt (s * momentumNorm (-u)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hmin.trans hnorm) hs.le)
    have hβ : Real.sqrt (σ * momentumNorm (z.1, z.2)) ≤ Real.sqrt (s * momentumNorm (-u)) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ((L * s) / 4) * momentumNorm (z.1, z.2) :=
          mul_le_mul_of_nonneg_right (by dsimp [σ, s]; linarith) (momentumNorm_nonneg _)
        _ = s * (L / 4 * momentumNorm (z.1, z.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (himage.trans hnorm) hs.le
    have hsign : ‖referenceDensityTorusImageSign z‖ = 1 := by
      unfold referenceDensityTorusImageSign
      split_ifs <;> simp
    change ‖referenceDensityTorusImageSign z *
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator h chirality) (-u)‖ ≤ _
    rw [norm_mul, hsign, one_mul, mul_assoc]
    refine (hplanar h chirality (-u)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [e, g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hα' := mul_le_mul_of_nonneg_left hα ha.le
    have hβ' := mul_le_mul_of_nonneg_left hβ ha.le
    linarith only [hα', hβ']
  have hmajor := hg.mul_left (C * s * e)
  have habs : Summable (fun z => ‖F z‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  change ‖∑' z, F z‖ ≤ (C * (K / σ ^ 2)) * s * e
  calc
    _ ≤ ∑' z, ‖F z‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' z, (C * s * e) * g z := habs.tsum_le_tsum hdom hmajor
    _ = (C * s * e) * ∑' z, g z := tsum_mul_left
    _ ≤ (C * s * e) * (K / σ ^ 2) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

/-- Uniform weighted shell-row mass (2.2). The weight has a
two-moment reserve, and the scale factor comes from the two-dimensional
Jacobian and the one-dimensional degree of the propagator. -/
theorem nativeUVC3FiniteShell_weightedMass (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool) (κ : ℝ),
        0 ≤ h → h ≤ N → cstar ≤ L * (2 : ℝ) ^ h → κ ≤ κ₀ →
        (∫ x : ℝ × ℝ in Metric.closedBall 0 (L / 2),
          ‖nativeUVC3FiniteShellKernel L hL N h chirality x‖ *
            ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))) ≤ C * (2 : ℝ) ^ (-h) := by
  obtain ⟨C₀, a, hC₀, ha, hdec⟩ := nativeUVC3FiniteShell_decay cstar hcstar
  let G := fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-(a / 2) * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := referenceUV_planar_weight_integrable (a / 2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨a / 4, C₀ * (I + 1), by positivity, by positivity, ?_⟩
  intro L hL N h chirality κ hh₀ hh hstop hκ
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) hh₀
  let P := fun x : ℝ × ℝ => ‖nativeUVC3FiniteShellKernel L hL N h chirality x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))
  let B := Metric.closedBall (0 : ℝ × ℝ) (L / 2)
  have hcont : Continuous P := by
    unfold P nativeUVC3FiniteShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hP : IntegrableOn P B := hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hM : Integrable (fun x : ℝ × ℝ => C₀ * s * G (s • x)) :=
    ((hG.comp_smul hs.ne').const_mul _)
  have hdom (x : ℝ × ℝ) (hx : x ∈ B) : P x ≤ C₀ * s * G (s • x) := by
    have hx' : ‖x‖ ≤ L / 2 := by simpa [B, dist_zero_right] using hx
    have hgrow : ‖x‖ ≤ s * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hs₁
    have hroot := Real.sqrt_le_sqrt hgrow
    have hexp : 2 * κ * Real.sqrt ‖x‖ ≤ (a / 2) * Real.sqrt (s * ‖x‖) := by
      calc
        _ ≤ (a / 2) * Real.sqrt ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)
    calc
      P x ≤ (C₀ * s * Real.exp (-a * Real.sqrt (s * ‖x‖))) *
          ((1 + s * ‖x‖)^2 * Real.exp ((a / 2) * Real.sqrt (s * ‖x‖))) := by
        unfold P
        gcongr
        · exact hdec L hL N h chirality x hh hstop hx'
      _ = C₀ * s * G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [show -((a / 2)) * Real.sqrt (s * ‖x‖) =
          -a * Real.sqrt (s * ‖x‖) + (a / 2) * Real.sqrt (s * ‖x‖) by ring, Real.exp_add]
        ring
  change (∫ x in B, P x) ≤ _
  calc
    _ ≤ ∫ x in B, C₀ * s * G (s • x) :=
      setIntegral_mono_on hP hM.integrableOn measurableSet_closedBall hdom
    _ ≤ ∫ x, C₀ * s * G (s • x) :=
      setIntegral_le_integral hM (Filter.Eventually.of_forall fun _ => by dsimp [G]; positivity)
    _ = C₀ * I * s⁻¹ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C₀ * s * ((s ^ 2)⁻¹ * I) = _
      field_simp
    _ ≤ _ := by
      rw [zpow_neg]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The antiperiodic sign of the C.3 kernel follows from the Fourier phase
at each active mode. -/
theorem nativeUVC3FiniteShell_add_image (L : ℝ) (hL : 0 < L) (M : ℕ)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) (n : ℤ × ℤ) :
    nativeUVC3FiniteShellKernel L hL M h chirality
        (x + (L * (n.1 : ℝ), L * (n.2 : ℝ))) =
      referenceDensityTorusImageSign n * nativeUVC3FiniteShellKernel L hL M h chirality x := by
  simp only [nativeUVC3FiniteShellKernel, referenceTorus_rawPhase_add_image L hL,
    mul_left_comm, ← Finset.mul_sum]

/-- The weighted absolute shell function on torus edge displacements. -/
@[expose] noncomputable def nativeUVC3TorusShellEdgeMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (chirality : Bool) (κ : ℝ)
    (z : ReferenceUVSquareTorus L) : ℝ≥0∞ :=
  let x := referenceUV_squareCellLift L z
  ENNReal.ofReal (‖nativeUVC3FiniteShellKernel L hL M h chirality x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2*κ*Real.sqrt ‖x‖)))

/-- Absolute values of the antiperiodic shell depend only on the torus
displacement. The actual signed kernel continues to live on the lift. -/
theorem nativeUVC3FiniteShell_norm_cellLift
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    ‖nativeUVC3FiniteShellKernel L hL M h chirality
      (referenceUV_squareCellLift L (referenceUV_toSquareTorus L x))‖ =
      ‖nativeUVC3FiniteShellKernel L hL M h chirality x‖ := by
  let y := referenceUV_squareCellLift L (referenceUV_toSquareTorus L x)
  let a := referenceUV_liftImageIndex L x y
  have hy : y = x + referenceUV_imageDisplacement L a :=
    referenceUV_add_image_of_quotient_eq L x y (referenceUV_squareCellLift_quotient L _)
  change ‖nativeUVC3FiniteShellKernel L hL M h chirality y‖ = _
  rw [hy, referenceUV_imageDisplacement, nativeUVC3FiniteShell_add_image, norm_mul]
  have hs : ‖referenceDensityTorusImageSign a‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  rw [hs, one_mul]

/-- The weighted line in the Haar integral is the actual line times
the edge weight, for any lifts of its endpoints. -/
theorem nativeUVC3TorusShellEdgeMass_eq
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (chirality : Bool)
    (κ : ℝ) (a b : ℝ × ℝ) :
    nativeUVC3TorusShellEdgeMass L hL M h chirality κ
        (referenceUV_toSquareTorus L (a-b)) =
      ENNReal.ofReal (‖nativeUVC3FiniteShellKernel L hL M h chirality (a-b)‖ *
        referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L a)
          (referenceUV_toSquareTorus L b)) := by
  have he : referenceUV_toSquareTorus L (a-b) =
      referenceUV_toSquareTorus L a - referenceUV_toSquareTorus L b := by
    exact Prod.ext (AddCircle.coe_sub L a.1 b.1) (AddCircle.coe_sub L a.2 b.2)
  simp only [nativeUVC3TorusShellEdgeMass, referenceUV_steinerEdgeWeight]
  rw [nativeUVC3FiniteShell_norm_cellLift L hL M h chirality (a-b),
    referenceUV_squareCellLift_norm L hL, he, dist_eq_norm]

/-- A weighted shell line pays its uniform mass against Haar
measure, with the same normalization as the independent vertex
translations used in the BBF integral. -/
theorem nativeUVC3TorusShellEdgeMass_le (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (chirality : Bool) (κ : ℝ),
        0 ≤ h → h ≤ M → cstar ≤ L * (2 : ℝ)^h → κ ≤ κ₀ →
          (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL M h chirality κ z ∂volume) ≤
            ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  obtain ⟨κ₀,C,hκ₀,hC,hb⟩ := nativeUVC3FiniteShell_weightedMass cstar hcstar
  refine ⟨κ₀,C,hκ₀,hC,?_⟩
  intro L _ hL M h chirality κ h₀ hM hstop hκ
  let F := fun x : ℝ × ℝ => ‖nativeUVC3FiniteShellKernel L hL M h chirality x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2*κ*Real.sqrt ‖x‖))
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hF : Continuous F := by
    unfold F nativeUVC3FiniteShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hi : Integrable F m := hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hn : 0 ≤ᵐ[m] F := Filter.Eventually.of_forall fun x => by unfold F; positivity
  change (∫⁻ z, ENNReal.ofReal (F (referenceUV_squareCellLift L z)) ∂volume) ≤ _
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hF.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_le_ofReal (hb L hL M h chirality κ h₀ hM hstop hκ)

end TiltedIsing.Impl.Reference
