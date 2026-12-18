-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSummedNonlinear
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import TiltedIsing.Impl.RG.ReferencePlanarWidthUniformFixedExponent
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # Uniform small incoming masses with the ultraviolet spatial cap -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- A zero source fugacity selects the source-free coefficients.
Their joint mass is linear in a reduction of the coupling radius
when the empty source-free coefficient vanishes. -/
theorem referencePlanar_p115_sourceFree_jointMass_le_of_jointBound
    (τ γ R ζ B : ℝ≥0∞) (X : ℕ → ℕ → ℕ → ℝ≥0∞) (hγ : γ ≤ R)
    (hR : R ≠ 0) (hRt : R ≠ ⊤) (hzero : ∀ f, X 0 0 f = 0)
    (hB : τ * referenceUV_uvJointMass R ζ X ≤ B) :
    τ * referenceUV_uvJointMass γ 0 X ≤ (γ*R⁻¹)*B := by
  let N (r : ℕ) := ∑' f, X r 0 f
  have hzero' : N 0 = 0 := by simp [N, hzero]
  have hsource (r : ℕ) : (∑' q, ∑' f, γ^r*(0 : ℝ≥0∞)^q*X r q f) = γ^r*N r := by
    rw [tsum_eq_single 0]
    · simp only [pow_zero, mul_one, ENNReal.tsum_mul_left]
      rfl
    · intro q hq
      simp [zero_pow hq]
  have hRsum : (∑' r, R^r*N r) ≤ referenceUV_uvJointMass R ζ X := by
    apply ENNReal.tsum_le_tsum
    intro r
    calc
      _ = ∑' f, R^r*ζ^0*X r 0 f := by
        simp only [pow_zero, mul_one, ENNReal.tsum_mul_left]
        rfl
      _ ≤ _ := ENNReal.le_tsum (f := fun q => ∑' f, R^r*ζ^q*X r q f) 0
  have hprod (r : ℕ) : γ^(r+1)*N (r+1) ≤ (γ*R⁻¹)*(R^(r+1)*N (r+1)) := by
    have he : (γ*R⁻¹)*(R^(r+1)*N (r+1)) = (γ*R^r)*N (r+1) := by
      rw [pow_succ' R]
      calc
        _ = (γ*R^r)*N (r+1)*(R⁻¹*R) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hR hRt, mul_one]
    rw [he, pow_succ' γ]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hγ _)) le_rfl
  unfold referenceUV_uvJointMass
  simp_rw [hsource]
  rw [tsum_eq_zero_add' ENNReal.summable, hzero', mul_zero, zero_add]
  calc
    _ ≤ τ*(∑' r, (γ*R⁻¹)*(R^(r+1)*N (r+1))) :=
      mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hprod)
    _ = (γ*R⁻¹)*(τ*(∑' r, R^(r+1)*N (r+1))) := by rw [ENNReal.tsum_mul_left]; ac_rfl
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply (mul_le_mul' (le_rfl (a := τ)) ?_).trans ((mul_le_mul' le_rfl hRsum).trans hB)
      conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
      exact le_add_left le_rfl

/-- The source-free incoming norms used by the square 
finite-size budget are small on a common ultraviolet coupling disc.
The comparison uses the capped torus weight and a possibly stronger
planar weight for the finite-size forcing. -/
theorem referencePlanar_p115_uniform_cappedSourceFree_inputs
    (w : ℝ) (hw : 0 < w) :
    ∃ κ > 0, ∀ (ε : ℝ) (_hε : 0 < ε) (_hsmall : Real.sqrt 1000 * ε ≤ 1/64),
    ∃ γ₀ > 0, ∃ C ≥ 0,
    ∀ (R : ℝ) [Fact (0 < R)] [Fact (0 < w*R)] (hR : 0 < R)
    (_hR₁ : 1 ≤ R) (_hL₁ : 1 ≤ w*R)
    (M : ℕ) (h : ℤ) (_hh : 0 ≤ h) (n : ℕ) (_hM : h+(n : ℤ) ≤ M)
    (σ δ δ' γ : ℝ) [Fact (0 < σ*(w*R))] (_hσ : 0 < σ) (_hσ₁ : σ ≤ 1)
    (_hδ : 0 ≤ δ) (_hδδ' : δ ≤ δ') (_hδ' : δ' ≤ κ) (_hγ : 0 ≤ γ) (_hγ₀ : γ ≤ γ₀),
    let L := w*R
    let hL := mul_pos hw hR
    let v := referencePlanar_widthTorusPotential R w hR hw
    let A := referenceUV_fermionFugacity ε h
    let P (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referencePlanar_widthCoefficient (r := r) w χ β h n j
    let W r q f χ β j := referenceUV_wrappedCoefficientReanchor L j (P r q f χ β j)
    let T (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :=
      referenceUV_torusCoefficient (r := r) L hL v χ β M h n j
    let torusMass (q f : ℕ) (K : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (σ*L) δ (fun l => σ • x l) ∂K.variation
    let planar r q f χ β j := ∫⁻ x, referencePlanar_steinerWeight δ'
      (fun l => σ • x l) ∂(P r q f χ β j).variation
    let both r q f χ β j := torusMass q f (T r q f χ β j) + torusMass q f (W r q f χ β j)
    let τ := referenceUV_uvNormScale h
    let norm X := τ * referenceUV_uvJointMass (ENNReal.ofReal γ) 0 (referencePlanar_p115_inputMass A X)
    norm planar ≤ ENNReal.ofReal (C*γ) ∧ norm both ≤ ENNReal.ofReal (C*γ) := by
  classical
  obtain ⟨κP, hκP, HP⟩ := referencePlanar_widthUniformComparison_fixedExponent w hw
  obtain ⟨κT, hκT, HT⟩ := referencePlanar_widthTorusComparison w hw
  let κ := min κP κT
  refine ⟨κ, lt_min hκP hκT, ?_⟩
  intro ε hε hsmall
  obtain ⟨ρP, hρP, γP, hγP, KP, hKP, dP, hdP, HP⟩ := HP ε hε hsmall
  obtain ⟨ρT, hρT, γT, hγT, KT, hKT, dT, hdT, HT⟩ := HT ε hε hsmall
  let θ := min γP γT
  let C := (KP+dP+KT+dT)/θ
  have hθ : 0 < θ := lt_min hγP hγT
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨θ, hθ, C, hC, ?_⟩
  intro R instR instL hR hR₁ hL₁ M h hh n hM σ δ δ' γ instS hσ hσ₁ hδ hδδ' hδκ hγ hγθ
    L hL v A P W T torusMass planar both τ norm
  let mP := referencePlanar_widthSteinerInputMass w h n κP A
  let mT := referenceUV_torusSteinerInputMass L hL v M h n κT A
  have hP : τ * referenceUV_uvJointMass (ENNReal.ofReal θ)
      (referenceUV_sourceFugacity ρP h) mP ≤ ENNReal.ofReal (KP+dP) :=
    ((HP θ hθ.le (min_le_left _ _)).1 h n hh).2
  have hT : τ * referenceUV_uvJointMass (ENNReal.ofReal θ)
      (referenceUV_sourceFugacity ρT h) mT ≤ ENNReal.ofReal (KT+dT) :=
    ((HT R hR hR₁ hL₁ M θ hθ.le (min_le_right _ _)).1 h n hh hM).2
  have mP₀ (f : ℕ) : mP 0 0 f = 0 := by
    unfold mP referencePlanar_widthSteinerInputMass
    split_ifs <;> simp [referencePlanar_widthCoefficient_zeroOrder]
  have mT₀ (f : ℕ) : mT 0 0 f = 0 := by
    unfold mT referenceUV_torusSteinerInputMass
    split_ifs <;> simp [referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources]
  let g := ENNReal.ofReal γ
  let B := ENNReal.ofReal θ
  have hB : B ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hθ)
  have hg : g ≤ B := ENNReal.ofReal_le_ofReal hγθ
  have hPL := referencePlanar_p115_sourceFree_jointMass_le_of_jointBound τ g B _ _ mP
    hg hB ENNReal.ofReal_ne_top mP₀ hP
  have hTL := referencePlanar_p115_sourceFree_jointMass_le_of_jointBound τ g B _ _ mT
    hg hB ENNReal.ofReal_ne_top mT₀ hT
  have hplanar (r q f : ℕ) : referencePlanar_p115_inputMass A planar r q f ≤ mP r q f := by
    unfold referencePlanar_p115_inputMass mP referencePlanar_widthSteinerInputMass
    by_cases hf : 2 ≤ f ∧ Even f
    · simp only [dite_eq_left hf]
      let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
      let : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun β _ => ?_)
      exact lintegral_mono (fun x => (referencePlanar_p115_steinerWeight_smul_le σ δ'
        hσ.le hσ₁ (hδ.trans hδδ') x).trans
        (referencePlanar_steinerWeight_mono_parameter κP δ' (hδκ.trans (min_le_left _ _)) x))
    · simp only [dite_eq_right hf, zero_le]
  have hboth (r q f : ℕ) : referencePlanar_p115_inputMass A both r q f ≤ mT r q f + mP r q f := by
    unfold referencePlanar_p115_inputMass mT mP referenceUV_torusSteinerInputMass referencePlanar_widthSteinerInputMass
    by_cases hf : 2 ≤ f ∧ Even f
    · simp only [dite_eq_left hf, ← mul_add, ← Finset.sum_add_distrib]
      let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
      let : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
      let : Fact (0 < 1*L) := ⟨by rw [one_mul]; exact hL⟩
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun β _ => ?_)
      apply add_le_add
      · apply lintegral_mono
        intro x
        have hx := referencePlanar_scaledTorusSteinerWeight_mono L σ 1 δ hL hσ zero_lt_one hσ₁ hδ x
        refine (by simpa only [one_mul, one_smul] using hx : _ ≤ referenceUV_torusSteinerWeight L δ x).trans ?_
        exact referenceTorus_torusSteinerWeight_mono L (hδδ'.trans (hδκ.trans (min_le_right _ _))) x
      · exact (referencePlanar_p115_wrapped_weightedMass_le L σ δ hδ j _).trans
          (lintegral_mono fun x => (referencePlanar_p115_steinerWeight_smul_le σ δ hσ.le hσ₁ hδ x).trans
            (referencePlanar_steinerWeight_mono_parameter κP δ
              (hδδ'.trans (hδκ.trans (min_le_left _ _))) x))
    · simp only [dite_eq_right hf, add_zero, zero_le]
  have mono (X Y : ℕ → ℕ → ℕ → ℝ≥0∞) (hXY : ∀ r q f, X r q f ≤ Y r q f) :
      referenceUV_uvJointMass g 0 X ≤ referenceUV_uvJointMass g 0 Y :=
    ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum
      fun f => mul_le_mul' le_rfl (hXY r q f)
  have hc : (g*B⁻¹)*(ENNReal.ofReal (KP+dP) + ENNReal.ofReal (KT+dT)) = ENNReal.ofReal (C*γ) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    change (ENNReal.ofReal γ / ENNReal.ofReal θ) * ENNReal.ofReal (KP+dP+(KT+dT)) = _
    rw [← ENNReal.ofReal_div_of_pos hθ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [C]
    ring
  constructor
  · calc
      _ ≤ τ * referenceUV_uvJointMass g 0 mP := mul_le_mul' le_rfl (mono _ _ hplanar)
      _ ≤ _ := hPL.trans ((mul_le_mul' le_rfl le_self_add).trans_eq hc)
  · calc
      _ ≤ τ * referenceUV_uvJointMass g 0 (fun r q f => mT r q f + mP r q f) :=
        mul_le_mul' le_rfl (mono _ _ hboth)
      _ = τ * referenceUV_uvJointMass g 0 mT + τ * referenceUV_uvJointMass g 0 mP := by
        unfold referenceUV_uvJointMass
        simp only [mul_add, ENNReal.tsum_add]
      _ ≤ _ := (add_le_add hTL hPL).trans_eq (by rw [← mul_add, add_comm]; exact hc)

end TiltedIsing.Impl.RG
