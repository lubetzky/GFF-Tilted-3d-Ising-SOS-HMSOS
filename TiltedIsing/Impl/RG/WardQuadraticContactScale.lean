-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactVariation
import all TiltedIsing.Impl.Reference.PositionContactVariation
import all TiltedIsing.Impl.Reference.PositionPlaneQuadraticSwap
import TiltedIsing.Impl.Reference.LabelledContacts
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

private theorem ward_quadraticContactSign_eq_zero_of_order_ne
    (raw canonical : Fin 2 → Bool × Bool) (dirs store : Fin 2 → List (Fin 2))
    (h : ordinaryJetOrder dirs ≠ ordinaryJetOrder store) :
    nativePositionQuadraticContactSign raw canonical dirs store = 0 := by
  unfold nativePositionQuadraticContactSign
  dsimp only
  split
  · rfl
  rename_i hStore
  have hEmpty : store 0 = [] := by
    by_contra h'
    exact hStore (Or.inr (Or.inl h'))
  have hSlope (d : Fin 2 → List (Fin 2)) (hOrder : ordinaryJetOrder d = ordinaryJetOrder dirs) :
      (if d = store then (1 : ℂ) else if d 0 = store 1 ∧ d 1 = [] then -1 else 0) = 0 := by
    rw [ite_eq_right (fun he => h (hOrder.symm.trans (congrArg ordinaryJetOrder he)))]
    rw [ite_eq_right]
    rintro ⟨h₀, h₁⟩
    apply h
    rw [← hOrder]
    simp [ordinaryJetOrder, Fin.sum_univ_two, hEmpty, h₀, h₁]
  split
  · exact hSlope dirs rfl
  · split
    · simpa only [Function.comp_def, neg_zero] using
        congrArg Neg.neg (hSlope (dirs ∘ Equiv.swap 0 1) (quadraticOrder_swap dirs))
    · rfl

/-- In the normalized quadratic contact, the outgoing derivative
weight pays the first-moment scale. The bound is uniform at every
positive shell radius. -/
theorem wardQuadraticContact_scaledAmplitude_le
    (T R κ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ)
    (raw canonical : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2))
    {dirs : Fin 2 → List (Fin 2)} (trim : NativePositionTrim 2 0 dirs) (ζ : ℂ)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let store := nativePositionQuadraticContactDirs slope
    ENNReal.ofReal (R^(ordinaryJetOrder store)) *
      ‖nativePositionContactAmplitude (m := 0) trim
        (nativePositionTrimGeometryT T R hR) raw ζ U (.inl (canonical, slope))‖ₑ ≤
      3 * ‖ζ⁻¹‖ₑ * (ENNReal.ofReal (R^(ordinaryJetOrder dirs)) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) := by
  classical
  intro store
  let G := nativePositionTrimGeometryT T R hR
  let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation
  let sig (d : Fin 2 → List (Fin 2)) := nativePositionQuadraticContactSign raw canonical d store
  let weight (d : Fin 2 → List (Fin 2)) := ENNReal.ofReal (R^(ordinaryJetOrder d))
  let X := weight dirs * M
  have hTerm (d : Fin 2 → List (Fin 2)) (z : ℂ)
      (hz : ‖z‖ₑ ≤ ENNReal.ofReal (R^(ordinaryJetOrder dirs)/R^(ordinaryJetOrder d))*M) :
      weight store * ‖sig d*z‖ₑ ≤ X := by
    by_cases hD : ordinaryJetOrder d = ordinaryJetOrder store
    · have hP : weight store * ENNReal.ofReal (R^(ordinaryJetOrder dirs)/R^(ordinaryJetOrder d)) =
          weight dirs := by
        dsimp only [weight]
        rw [← hD, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [pow_ne_zero (ordinaryJetOrder d) hR.ne']

      rw [enorm_mul]
      have hS : ‖sig d‖ₑ ≤ 1 := nativePositionQuadraticContactSign_enorm_le _ _ _ _
      calc
        _ ≤ weight store * (1 * (ENNReal.ofReal (R^(ordinaryJetOrder dirs)/R^(ordinaryJetOrder d))*M)) :=
          mul_le_mul' le_rfl (mul_le_mul' hS hz)
        _ = X := by rw [one_mul, ← mul_assoc, hP]
    · simp only [sig, ward_quadraticContactSign_eq_zero_of_order_ne raw canonical d store hD,
        zero_mul, enorm_zero, mul_zero, zero_le]
  have hAmp :
      nativePositionContactAmplitude (m := 0) trim G raw ζ U (.inl (canonical, slope)) =
        ζ⁻¹ * ((trim.contactAmplitudes G U).map fun (d, z) => sig d*z).sum := by
    have hdeg : (2 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inl (canonical, slope)) := rfl
    simp only [nativePositionContactAmplitude, dite_eq_left hdeg, dite_eq_left rfl,
      show (2 : ℕ)/2 = 1 by decide, pow_one, sig, store]
    rfl
  rw [hAmp, enorm_mul, mul_left_comm, mul_comm (3 : ℝ≥0∞) ‖ζ⁻¹‖ₑ, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  cases trim with
  | keep =>
    simp [NativePositionTrim.contactAmplitudes]
  | quadratic _ _ hIn =>
    let d₀ := nativePositionQuadraticContactDirs none
    let d₁ (a : Fin 2) := nativePositionQuadraticContactDirs (some (1,a))
    have hO₀ : ordinaryJetOrder d₀ = 0 := by
      simp [ordinaryJetOrder, d₀, nativePositionQuadraticContactDirs]
    have hO₁ (a : Fin 2) : ordinaryJetOrder (d₁ a) = 1 := by
      simp [ordinaryJetOrder, Fin.sum_univ_two, d₁, nativePositionQuadraticContactDirs]
    have h₀ : weight store * ‖sig d₀ * nativePositionQuadraticContact G U‖ₑ ≤ X :=
      hTerm _ _ (by simpa only [hIn, hO₀, pow_zero, div_one, ENNReal.ofReal_one, one_mul] using
        nativePositionQuadraticContactT_enorm_le T κ R hR hκ.le U)
    have h₁ (a : Fin 2) : weight store * ‖sig (d₁ a) * nativePositionQuadraticSlopeContact G U a‖ₑ ≤ X :=
      hTerm _ _ (by simpa only [hIn, hO₁, pow_zero, pow_one] using
        nativePositionQuadraticSlopeContactT_enorm_le T κ R hR hκ.le U a)
    let z₀ := sig d₀ * nativePositionQuadraticContact G U
    let z₁ (a : Fin 2) := sig (d₁ a) * nativePositionQuadraticSlopeContact G U a
    simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    change weight store * ‖z₀+(z₁ 0+z₁ 1)‖ₑ ≤ 3*X
    calc
      _ ≤ weight store * (‖z₀‖ₑ + (‖z₁ 0‖ₑ + ‖z₁ 1‖ₑ)) :=
        mul_le_mul' le_rfl ((enorm_add_le _ _).trans (add_le_add le_rfl (enorm_add_le _ _)))
      _ = weight store*‖z₀‖ₑ + (weight store*‖z₁ 0‖ₑ + weight store*‖z₁ 1‖ₑ) := by
        rw [mul_add, mul_add]
      _ ≤ X+(X+X) := add_le_add h₀ (add_le_add (h₁ 0) (h₁ 1))
      _ = _ := by ring
  | slope _ _ _ =>
    simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    exact (hTerm _ _ (by simpa only [div_self (pow_ne_zero _ hR.ne'), ENNReal.ofReal_one, one_mul] using
      nativePositionQuadraticContactT_enorm_le T κ R hR hκ.le U)).trans
        (le_mul_of_one_le_left' (by norm_num))
  | quartic h _ _ => omega
  | marked _ h _ => omega

/-- For each ordinary contact label, the derivative part of its
outgoing engineering weight pays the corresponding coefficient
extraction uniformly in the shell radius. -/
theorem wardOrdinaryContact_scaledAmplitude_le
    (T R κ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) {f : ℕ} (raw : Fin f → Bool × Bool)
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (l : NativePositionLocalLabel 0) :
    let out := nativePositionLocalWordLabels.directions 0 l
    ENNReal.ofReal (R^(ordinaryJetOrder out)) *
      ‖nativePositionContactAmplitude (m := 0) trim
        (nativePositionTrimGeometryT T R hR) raw ζ U l‖ₑ ≤
      24 * ‖ζ⁻¹^(f/2)‖ₑ * (ENNReal.ofReal (R^(ordinaryJetOrder dirs)) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) := by
  classical
  intro out
  change (((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕ (Fin 4 → Bool × Bool)) at l
  rcases l with ⟨canonical, slope⟩ | canonical
  · by_cases hf : f = 2
    · subst f
      have h := wardQuadraticContact_scaledAmplitude_le T R κ hR hκ raw canonical slope trim ζ U
      dsimp only at h
      refine h.trans ?_
      simp only [show (2 : ℕ)/2 = 1 by decide, pow_one]
      gcongr
      norm_num
    · have h : f ≠ nativePositionLocalWordLabels.degree 0 (.inl (canonical, slope)) := hf
      simp only [nativePositionContactAmplitude, dite_eq_right h, enorm_zero, mul_zero, zero_le]
  · by_cases hf : f = 4
    · subst f
      cases trim with
      | keep =>
        simp [nativePositionContactAmplitude, NativePositionTrim.contactAmplitudes]
      | quadratic h _ _ => omega
      | slope h _ _ => omega
      | marked h _ _ => omega
      | quartic _ _ hOrder =>
        let G := nativePositionTrimGeometryT T R hR
        let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation
        have hOut : ordinaryJetOrder out = 0 := by simp [out, ordinaryJetOrder, nativePositionLocalWordLabels]
        have hAmp : nativePositionContactAmplitude (m := 0) (.quartic rfl rfl hOrder) G raw ζ U (.inr canonical) =
            ζ⁻¹^(4/2 : ℕ) * (nativePositionQuarticContactSign raw canonical *
              nativePositionTrimFirstContact G (.inl 0) U) := by
          have hdeg : (4 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inr canonical) := rfl
          simp only [nativePositionContactAmplitude, dite_eq_left hdeg, dite_eq_left rfl,
            dite_eq_right (by decide : (4 : ℕ) ≠ 2), NativePositionTrim.contactAmplitudes,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rfl
        change ENNReal.ofReal (R^(ordinaryJetOrder out)) *
            ‖nativePositionContactAmplitude (m := 0) (.quartic rfl rfl hOrder) G raw ζ U (.inr canonical)‖ₑ ≤
          24 * ‖ζ⁻¹^(4/2 : ℕ)‖ₑ * (ENNReal.ofReal (R^(ordinaryJetOrder dirs))*M)
        rw [hAmp, hOut, hOrder, pow_zero, ENNReal.ofReal_one, one_mul, one_mul, enorm_mul, enorm_mul]
        exact (mul_le_mul' le_rfl (mul_le_mul' (nativePositionQuarticContactSign_enorm_le _ _)
          (nativePositionFirstContactT_enorm_le T κ R hR hκ _ U))).trans_eq (by
            change ‖ζ⁻¹^(4/2 : ℕ)‖ₑ * (24*M) = 24*‖ζ⁻¹^(4/2 : ℕ)‖ₑ*M
            ac_rfl)
    · have h : f ≠ nativePositionLocalWordLabels.degree 0 (.inr canonical) := hf
      simp only [nativePositionContactAmplitude, dite_eq_right h, enorm_zero, mul_zero, zero_le]

/-- The contribution of one signed ordinary contact atom to the
outgoing engineering mass is bounded by the incoming row mass with
a constant independent of the period and the shell radius. -/
theorem wardOrdinaryContact_atomMass_le
    (T R κ ρ a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (ha : 0 < a)
    {f : ℕ} (raw : Fin f → Bool × Bool) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (l : NativePositionLocalLabel 0) :
    let out := nativePositionLocalWordLabels.directions 0 l
    let amp := nativePositionContactAmplitude (m := 0) trim (nativePositionTrimGeometryT T R hR) raw ζ U l
    nativeJetMass T κ ρ (R/2) (R/2) out (VectorMeasure.dirac (0 : (Fin _ ⊕ Fin 0) → ℝ × ℝ) amp) ≤
      96 * ENNReal.ofReal ((ρ/a)^f) * ‖ζ⁻¹^(f/2)‖ₑ * nativeJetMass T κ a R R dirs U := by
  intro out amp
  have hSlot : Nonempty (Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, nativePositionLocalWordLabels.positive 0 l⟩⟩
  rw [nativeJetMass_dirac_contact hSlot]
  by_cases hf : f = nativePositionLocalWordLabels.degree 0 l
  · let k := ordinaryJetOrder out
    let j := ordinaryJetOrder dirs
    let field := a^f * (Real.sqrt R)^f/R^2
    let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation
    have hA := wardOrdinaryContact_scaledAmplitude_le T R κ hR hκ raw trim ζ U l
    change ENNReal.ofReal (R^k)*‖amp‖ₑ ≤ 24*‖ζ⁻¹^(f/2)‖ₑ*(ENNReal.ofReal (R^j)*M) at hA
    have hScale : ρ^f * (Real.sqrt (R/2))^f * (R/2)^k / (R/2)^2 ≤ 4*(ρ/a)^f * field * R^k := by
      have hHalf : R/2 ≤ R := by linarith
      calc
        _ ≤ ρ^f * (Real.sqrt R)^f * R^k / (R/2)^2 :=
          div_le_div_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hHalf) f)
              (pow_nonneg hρ _))
            (pow_le_pow_left₀ (half_pos hR).le hHalf k) (by positivity) (by positivity)) (sq_nonneg _)
        _ = _ := by
          dsimp only [field]
          rw [div_pow]
          field_simp [hR.ne', ha.ne', pow_ne_zero f ha.ne']
          <;> ring
          rw [inv_pow, mul_assoc (ρ^f), mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), mul_one]
    have hMass : nativeJetMass T κ a R R dirs U = ENNReal.ofReal field * (ENNReal.ofReal (R^j)*M) := by
      rw [nativeJetMass, Nat.add_zero, ← mul_assoc, ← ENNReal.ofReal_mul (by dsimp only [field]; positivity)]
      congr 2
      dsimp only [field, j]
      ring
    change ENNReal.ofReal (ρ^(nativePositionLocalWordLabels.degree 0 l) *
      (Real.sqrt (R/2))^(nativePositionLocalWordLabels.degree 0 l) * (R/2)^(k+0)/(R/2)^2) * ‖amp‖ₑ ≤ _
    rw [← hf, Nat.add_zero, hMass]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) le_rfl).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (q := field) (by positivity),
      ENNReal.ofReal_mul (q := (ρ/a)^f) (by norm_num), ENNReal.ofReal_ofNat]
    calc
      _ = (4 * ENNReal.ofReal ((ρ/a)^f)*ENNReal.ofReal field) * (ENNReal.ofReal (R^k)*‖amp‖ₑ) := by ac_rfl
      _ ≤ _ := (mul_le_mul' le_rfl hA).trans_eq (by
        rw [show (96 : ℝ≥0∞) = 4*24 by norm_num]
        ac_rfl)
  · simp only [amp, nativePositionContactAmplitude, dite_eq_right hf, enorm_zero, mul_zero, zero_le]

/-- The normalized ordinary contact extractor is Lipschitz in the
signed incoming row norm with a depth-uniform coefficient. -/
theorem wardOrdinaryContact_atomMass_le_of_difference
    (T R κ ρ a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (ha : 0 < a)
    {f : ℕ} (raw : Fin f → Bool × Bool) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (ζ : ℂ)
    (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] (l : NativePositionLocalLabel 0) :
    let out := nativePositionLocalWordLabels.directions 0 l
    let amp (Y : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      nativePositionContactAmplitude (m := 0) trim (nativePositionTrimGeometryT T R hR) raw ζ Y l
    nativeJetMass T κ ρ (R/2) (R/2) out (VectorMeasure.dirac (0 : (Fin _ ⊕ Fin 0) → ℝ × ℝ)
      (amp U - amp V)) ≤
      96 * ENNReal.ofReal ((ρ/a)^f) * ‖ζ⁻¹^(f/2)‖ₑ * nativeJetMass T κ a R R dirs (U-V) := by
  intro out amp
  have he : amp (U-V) = amp U-amp V := nativePositionContactAmplitudeT_sub trim T R hR raw ζ U V l
  rw [← he]
  exact wardOrdinaryContact_atomMass_le T R κ ρ a hR hκ hρ ha raw trim ζ (U-V) l

end TiltedIsing.Impl.RG.Weak51.WardMerger
