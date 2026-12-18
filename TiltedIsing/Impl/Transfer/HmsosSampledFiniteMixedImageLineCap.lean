-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellLineEnvelope
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImagePointCap
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOneShell
import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTreeImages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absolute winding lines at the planar point constant -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem sampledMixed_imageLine_exponent
    (Γ : AddSubgroup (ℤ × ℤ)) (z : ℤ × ℤ) {a c w s κ : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hκ : w + c + a * Real.sqrt (Real.sqrt 2) ≤ κ) :
    jetKernelOneStepLineWeight c s z *
      finiteVolumeJetBBFLineWeight Γ w s (z : (ℤ × ℤ) ⧸ Γ) ≤
      jetKernelOneStepLineWeight κ s z * Real.exp (-a * Real.sqrt
        (s * momentumNorm (rgIntegerDisplacement z))) := by
  let X := Real.sqrt (s * ‖rgIntegerDisplacement z‖)
  let Y := Real.sqrt (s * momentumNorm (rgIntegerDisplacement z))
  have hY : Y ≤ Real.sqrt (Real.sqrt 2) * X := by
    have h := mul_le_mul_of_nonneg_left
      (momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement z)) hs
    rw [mul_left_comm s] at h
    change Real.sqrt (s * momentumNorm (rgIntegerDisplacement z)) ≤
      Real.sqrt (Real.sqrt 2) * Real.sqrt (s * ‖rgIntegerDisplacement z‖)
    rw [← Real.sqrt_mul (Real.sqrt_nonneg 2)]
    exact Real.sqrt_le_sqrt h
  have hQ : Real.sqrt (s * finiteVolumeJetDistance Γ (z : (ℤ × ℤ) ⧸ Γ)) ≤ X :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (finiteVolumeJetDistance_le_lift Γ z) hs)
  unfold jetKernelOneStepLineWeight finiteVolumeJetBBFLineWeight
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change c * X + w * _ ≤ κ * X + -a * Y
  calc
    _ ≤ c * X + w * X := add_le_add_right (mul_le_mul_of_nonneg_left hQ hw) _
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right hκ (show 0 ≤ X from Real.sqrt_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hY ha
      nlinarith only [h1, h2]

private theorem sampledMixed_normalizedPoint
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ)
    {s cGram κ A : ℝ} (hs : 0 < s) (hcGram : 0 < cGram)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (l m : JetLeg) (z : ℤ × ℤ)
    (hpoint : ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s z ≤ A * s ^ (1 + (l.2.order + m.2.order))) :
    ‖τ (infraredLabelFlavor l.1) z *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s z ≤ A / cGram := by
  simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, norm_mul, hτ, one_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcGram, abs_of_pos hs, norm_pow]
  let n := l.2.order + m.2.order
  have hn : 0 < s ^ n := pow_pos hs _
  calc
    _ = ((cGram * s) * s ^ n)⁻¹ *
        (‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight κ s z) := by
      simp only [n, mul_inv, pow_add]
      ring
    _ ≤ ((cGram * s) * s ^ n)⁻¹ * (A * s ^ (1 + n)) :=
      mul_le_mul_of_nonneg_left hpoint (inv_nonneg.mpr (mul_pos (mul_pos hcGram hs) hn).le)
    _ = _ := by
      have hp : s ^ (1 + n) = s * s ^ n := by simp only [pow_add, pow_one]
      rw [hp]
      field_simp [hcGram.ne', hs.ne', hn.ne']

/-- The absolute normalized line-image mass uses the planar point
constant multiplied by a factor tending to one as (N s) grows.
The extra exponent is paid by the unused planar line weight
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_unitImageEnvelope_le_planarPoint_add_winding
    (a b lo : ℝ) (ha : 0 < a) (hb : 0 < b) (hlo : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ) (N : ℝ)
        (D : AdaptedInfraredCutoffData) (j : ℕ),
      let s := infraredScale D.shell j
      0 < N → lo ≤ N * s →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (g : Fin 2 → ℝ × ℝ → ℂ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
        (_ : ∀ w z, ‖τ w z‖ = 1) (A cGram κ w c : ℝ),
      0 ≤ A → 0 < cGram → 0 ≤ w → w + c + a * Real.sqrt (Real.sqrt 2) ≤ κ →
      (∀ (l m : JetLeg) (z : ℤ × ℤ), ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s z ≤ A * s ^ (1 + (l.2.order + m.2.order))) →
      ∀ (l m : JetLeg) (q : (ℤ × ℤ) ⧸ Γ),
        hmsosSampledShell_unitImageEnvelope Γ g s cGram c l m q *
          finiteVolumeJetBBFLineWeight Γ w s q ≤
            (A / cGram) * (1 + C * Real.exp (-(a / 2) * Real.sqrt (s * (b * N / 2)))) := by
  obtain ⟨C, hC, hCap⟩ := hmsosSampledShell_imageEnvelope_le_one_add_winding a b lo ha hb hlo
  refine ⟨C, hC, ?_⟩
  intro Γ P N D j s hN hstop hperiod g τ hτ A cGram κ w c hA hcGram hw hκ hpoint l m q
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  let z (γ : Γ) := infraredTorusImageEquiv Γ (q, γ)
  let G (x : ℤ × ℤ) := τ (infraredLabelFlavor l.1) x *
    jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
  let f (γ : Γ) := ‖G (z γ)‖ * jetKernelOneStepLineWeight c s (z γ) *
    finiteVolumeJetBBFLineWeight Γ w s q
  let e (γ : Γ) := Real.exp (-a * Real.sqrt (s * momentumNorm (rgIntegerDisplacement (z γ))))
  obtain ⟨he, hm⟩ := hCap Γ P N s hN hs hstop hperiod (z 0)
  have hLift (γ : Γ) : z γ = z 0 + γ.val := infraredTorusImageEquiv_add Γ q γ
  have heq : e = fun γ : Γ => Real.exp (-a * Real.sqrt
      (s * momentumNorm (rgIntegerDisplacement (z 0 + γ.val)))) := by
    funext γ
    unfold e
    rw [hLift]
  rw [← heq] at he hm
  have hLine (γ : Γ) : f γ ≤ (A / cGram) * e γ := by
    have hfibre := infraredTorusImageEquiv_quotient Γ q γ
    calc
      _ = ‖G (z γ)‖ * (jetKernelOneStepLineWeight c s (z γ) *
          finiteVolumeJetBBFLineWeight Γ w s (z γ : (ℤ × ℤ) ⧸ Γ)) := by
        unfold f
        rw [hfibre, mul_assoc]
      _ ≤ ‖G (z γ)‖ * (jetKernelOneStepLineWeight κ s (z γ) * e γ) :=
        mul_le_mul_of_nonneg_left
          (sampledMixed_imageLine_exponent Γ (z γ) ha.le hw hs.le hκ) (norm_nonneg _)
      _ = (‖G (z γ)‖ * jetKernelOneStepLineWeight κ s (z γ)) * e γ := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sampledMixed_normalizedPoint D g hs hcGram τ hτ l m (z γ) (hpoint l m (z γ)))
        (Real.exp_nonneg _)
  have hDom := he.mul_left (A / cGram)
  have hf : Summable f := hDom.of_nonneg_of_le (fun γ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)) hLine
  rw [hmsosSampledShell_unitImageEnvelope_eq_tsum Γ D j c cGram hcGram τ hτ g l m q,
    ← tsum_mul_right]
  calc
    (∑' γ, f γ) ≤ ∑' γ, (A / cGram) * e γ := hf.tsum_le_tsum hLine hDom
    _ = (A / cGram) * (∑' γ, e γ) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (div_nonneg hA hcGram.le)

/-- The actual signed quotient line is bounded by its absolute image
sum at the same unit Gram normalization. The bound retains every
image on the original quotient fibre (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_quotientLine_norm_le_imageEnvelope
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) {c₁ cΓ cGram : ℝ} (hcGram : 0 < cGram)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hm : jetWickAdaptedRadius D j < Real.pi)
    (hg : SourceRGShellBounds D j 0 c₁ cΓ g)
    (l m : JetLeg) (x y : (ℤ × ℤ) ⧸ Γ) :
    let s := infraredScale D.shell j
    ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s) (l, x) (m, y)‖ ≤
      hmsosSampledShell_unitImageEnvelope Γ g s cGram 0 l m (x - y) := by
  intro s
  let z (γ : Γ) := infraredTorusImageEquiv Γ (x - y, γ)
  let f (u : ℤ × ℤ) := τ (infraredLabelFlavor l.1) u *
    jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, u) (m, 0)
  rw [sourceRGShellBounds_unitPairing_eq_image_sum Γ τ hτ D j 0 c₁ cΓ cGram g hm hg l m x y,
    hmsosSampledShell_unitImageEnvelope_eq_tsum Γ D j 0 cGram hcGram τ hτ g l m (x - y)]
  have hWeight (u : ℤ × ℤ) : jetKernelOneStepLineWeight 0 s u = 1 := by
    simp only [jetKernelOneStepLineWeight, zero_mul, Real.exp_zero]
  change ‖∑' γ : Γ, f (z γ)‖ ≤ ∑' γ : Γ, ‖f (z γ)‖ * jetKernelOneStepLineWeight 0 s (z γ)
  simp only [hWeight, mul_one]
  have h := (hmsosSampledShell_latticeLine_mass_le D j 0 c₁ cΓ cGram hcGram τ hτ g hg l m).1
  change Summable (fun u => ‖f u‖ * jetKernelOneStepLineWeight 0 s u) at h
  simp only [hWeight, mul_one] at h
  have hz : Function.Injective z := fun _ _ h =>
    congrArg Prod.snd ((infraredTorusImageEquiv Γ).injective h)
  exact norm_tsum_le_tsum_norm (h.comp_injective hz)

end TiltedIsing.Impl.Transfer

end
