-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardQuadraticContactWinding
public import TiltedIsing.Impl.RG.WardFirstContactWinding
public import TiltedIsing.Impl.Reference.PositionContactVariation
import all TiltedIsing.Impl.RG.WardQuadraticContactScale
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- At each ordinary Taylor contact the outgoing derivative unit
cancels the corresponding moment scale in the signed winding defect. -/
theorem wardOrdinaryContact_scaledWinding_le
    (T R κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < R*T)]
    (hR : 0 < R) (hκ : 0 ≤ κ) (hκ' : κ < κ')
    {f : ℕ} (raw : Fin f → Bool × Bool) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (ζ : ℂ)
    (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂U.variation) < ⊤)
    (hV : (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂V.variation) < ⊤)
    (l : NativePositionLocalLabel 0) :
    let out := nativePositionLocalWordLabels.directions 0 l
    let G := nativePositionTrimGeometryT T R hR
    let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
    ENNReal.ofReal (R^(ordinaryJetOrder out)) *
      ‖nativePositionContactAmplitude (m := 0) trim G raw ζ U l -
        nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP raw ζ V l‖ₑ ≤
      48 * ‖ζ⁻¹^(f/2)‖ₑ * (ENNReal.ofReal (R^(ordinaryJetOrder dirs)) *
        ((∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U-V).variation) +
         3 * (wind * (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂V.variation)))) := by
  classical
  intro out G wind
  let Δ := ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U-V).variation
  let M := ∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂V.variation
  let B := Δ+3*(wind*M)
  let w {f : ℕ} (d : Fin f → List (Fin 2)) := ENNReal.ofReal (R^(ordinaryJetOrder d))
  change w out * ‖_ - _‖ₑ ≤ 48*‖ζ⁻¹^(f/2)‖ₑ*(w dirs*B)
  change (((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕ (Fin 4 → Bool × Bool)) at l
  rcases l with ⟨canonical, slope⟩ | canonical
  · by_cases hf : f = 2
    · subst f
      let store := nativePositionQuadraticContactDirs slope
      let sign (d : Fin 2 → List (Fin 2)) := nativePositionQuadraticContactSign raw canonical d store
      have hTerm (d : Fin 2 → List (Fin 2)) (x : ℂ) (hx : w d * ‖x‖ₑ ≤ w dirs * B) :
          w store * ‖sign d*x‖ₑ ≤ w dirs*B := by
        by_cases hOrder : ordinaryJetOrder d = ordinaryJetOrder store
        · have hw : w store = w d := by simp only [w, hOrder]
          rw [hw, enorm_mul]
          exact (mul_le_mul' le_rfl (mul_le_mul' (nativePositionQuadraticContactSign_enorm_le _ _ _ _)
            le_rfl)).trans (by simpa only [one_mul] using hx)
        · simp only [sign, ward_quadraticContactSign_eq_zero_of_order_ne raw canonical d store hOrder,
            zero_mul, enorm_zero, mul_zero, zero_le]
      let c := nativePositionQuadraticContact G U - nativePositionQuadraticContact nativePositionTrimGeometryP V
      have hc : ‖c‖ₑ ≤ B := (wardQuadraticContact_winding_le T R κ κ' hR hκ hκ' U V hU hV).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_self_add le_rfl)))
      let z (i : Fin 2) := nativePositionQuadraticSlopeContact G U i -
        nativePositionQuadraticSlopeContact nativePositionTrimGeometryP V i
      let d₀ := nativePositionQuadraticContactDirs none
      let d₁ (i : Fin 2) := nativePositionQuadraticContactDirs (some (1,i))
      have hd₀ : ordinaryJetOrder d₀ = 0 := by
        simp [d₀, ordinaryJetOrder, nativePositionQuadraticContactDirs]
      have hd₁ (i : Fin 2) : ordinaryJetOrder (d₁ i) = 1 := by
        simp [d₁, ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
      have hz (i : Fin 2) : w (d₁ i)*‖z i‖ₑ ≤ B := by
        have h := wardQuadraticSlopeContact_scaledWinding_le T R κ κ' hR hκ hκ' U V i hU hV
        rw [Complex.real_smul, enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
        exact (by simpa only [w, hd₁, pow_one, z, G] using h :
          w (d₁ i)*‖z i‖ₑ ≤ _).trans
            (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_self_add le_rfl)))
      have hAmp (H : NativePositionTrimGeometry)
          (X : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
          nativePositionContactAmplitude (m := 0) trim H raw ζ X (.inl (canonical, slope)) =
            ζ⁻¹ * ((trim.contactAmplitudes H X).map fun (d,x) => sign d*x).sum := by
        have hdeg : (2 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inl (canonical, slope)) := rfl
        simp only [nativePositionContactAmplitude, dite_eq_left hdeg, dite_eq_left rfl,
          show (2 : ℕ)/2 = 1 by decide, pow_one, sign, store]
        rfl
      change w store * ‖_ - _‖ₑ ≤ _
      rw [hAmp, hAmp, ← mul_sub, enorm_mul]
      have hFactor : (2 : ℕ)/2 = 1 := by decide
      rw [hFactor, pow_one, mul_left_comm (w store), mul_comm (48 : ℝ≥0∞), mul_assoc]
      refine mul_le_mul' le_rfl ?_
      cases trim with
      | keep =>
        simp [NativePositionTrim.contactAmplitudes]
      | quadratic _ _ hIn =>
        let x := sign d₀*c
        let y (i : Fin 2) := sign (d₁ i)*z i
        have hx : w store*‖x‖ₑ ≤ w dirs*B :=
          hTerm d₀ c (by simpa only [w, hd₀, hIn, pow_zero, ENNReal.ofReal_one, one_mul] using hc)
        have hy (i : Fin 2) : w store*‖y i‖ₑ ≤ w dirs*B :=
          hTerm (d₁ i) (z i) (by simpa only [w, hIn, pow_zero, ENNReal.ofReal_one, one_mul] using hz i)
        simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        rw [show _ - _ = x+(y 0+y 1) by dsimp [x,y,c,z,d₀,d₁]; ring]
        calc
          _ ≤ w store*(‖x‖ₑ+(‖y 0‖ₑ+‖y 1‖ₑ)) :=
            mul_le_mul' le_rfl ((enorm_add_le _ _).trans (add_le_add le_rfl (enorm_add_le _ _)))
          _ ≤ (w dirs*B)+((w dirs*B)+(w dirs*B)) := by rw [mul_add, mul_add]; exact add_le_add hx (add_le_add (hy 0) (hy 1))
          _ = 3*(w dirs*B) := by ring
          _ ≤ _ := mul_le_mul' (by norm_num) le_rfl
      | slope _ _ _ =>
        simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, ← mul_sub]
        exact (hTerm dirs c (mul_le_mul' le_rfl hc)).trans (le_mul_of_one_le_left' (by norm_num))
      | quartic h _ _ => omega
      | marked _ h _ => omega
    · have h : f ≠ nativePositionLocalWordLabels.degree 0 (.inl (canonical, slope)) := hf
      simp only [nativePositionContactAmplitude, dite_eq_right h, sub_self, enorm_zero, mul_zero, zero_le]
  · by_cases hf : f = 4
    · subst f
      cases trim with
      | keep =>
        simp [nativePositionContactAmplitude, NativePositionTrim.contactAmplitudes]
      | quadratic h _ _ => omega
      | slope h _ _ => omega
      | marked h _ _ => omega
      | quartic _ _ hOrder =>
        let sign := nativePositionQuarticContactSign raw canonical
        have hAmp (H : NativePositionTrimGeometry)
            (X : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
            nativePositionContactAmplitude (m := 0) (.quartic rfl rfl hOrder) H raw ζ X (.inr canonical) =
              ζ⁻¹^(4/2 : ℕ) * (sign * nativePositionTrimFirstContact H (.inl 0) X) := by
          have hdeg : (4 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inr canonical) := rfl
          simp only [nativePositionContactAmplitude, dite_eq_left hdeg, dite_eq_left rfl,
            dite_eq_right (by decide : (4 : ℕ) ≠ 2), NativePositionTrim.contactAmplitudes,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rfl
        let x := nativePositionTrimFirstContact G (.inl 0) U -
          nativePositionTrimFirstContact nativePositionTrimGeometryP (.inl 0) V
        have hx : ‖x‖ₑ ≤ 2*B := by
          refine (wardFirstContact_winding_le (.inl 0) T R κ κ' hR hκ hκ' U V).trans ?_
          have hTail : ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1))) ≤ wind :=
            le_add_self
          rw [mul_add]
          exact add_le_add le_rfl (mul_le_mul' le_rfl
            ((mul_le_mul' hTail le_rfl).trans
              (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 3))))
        have hOut : w out = 1 := by simp [w, out, ordinaryJetOrder, nativePositionLocalWordLabels]
        rw [hAmp, hAmp, ← mul_sub, ← mul_sub, enorm_mul, enorm_mul, hOut, one_mul]
        simp only [w, hOrder, pow_zero, ENNReal.ofReal_one, one_mul]
        exact (mul_le_mul' le_rfl (mul_le_mul' (nativePositionQuarticContactSign_enorm_le raw canonical)
          hx)).trans_eq (by rw [show (48 : ℝ≥0∞) = 24*2 by norm_num]; ac_rfl)
    · have h : f ≠ nativePositionLocalWordLabels.degree 0 (.inr canonical) := hf
      simp only [nativePositionContactAmplitude, dite_eq_right h, sub_self, enorm_zero, mul_zero, zero_le]

/-- The normalized contact atom uses the same pretrim weights as the
retained Wick rows. -/
theorem wardOrdinaryContact_atomWindingMass_le
    (T R κ κ' ρ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 ≤ κ) (hκ' : κ < κ') (hρ : 0 ≤ ρ)
    {f : ℕ} (hf : Even f) (raw : Fin f → Bool × Bool) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (ζ : ℂ)
    (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂U.variation) < ⊤)
    (hV : (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂V.variation) < ⊤)
    (l : NativePositionLocalLabel 0) :
    let out := nativePositionLocalWordLabels.directions 0 l
    let G := nativePositionTrimGeometryT T R hR
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
    let diff := nativePositionContactAmplitude (m := 0) trim G raw ζ U l -
      nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP raw ζ V l
    nativeJetMass (m := 0) T κ ρ (R/2) (R/2) out (VectorMeasure.dirac 0 diff) ≤
      48 * ENNReal.ofReal (4/R^2) *
        (ENNReal.ofReal ((a*Real.sqrt R)^f*R^(ordinaryJetOrder dirs)) *
         ((∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U-V).variation) +
          3 * (wind * (∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂V.variation)))) := by
  intro out G a wind diff
  have hSlots : Nonempty (Fin (nativePositionLocalWordLabels.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, nativePositionLocalWordLabels.positive 0 l⟩⟩
  rw [nativeJetMass_dirac_contact hSlots]
  by_cases h : f = nativePositionLocalWordLabels.degree 0 l
  · let k := ordinaryJetOrder out
    let P := ENNReal.ofReal (ρ^f*(Real.sqrt (R/2))^f/(R/2)^2)
    let B := (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U-V).variation) +
      3*(wind*(∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂V.variation))
    simp only [← h, Nat.add_zero]
    have hWeight : ENNReal.ofReal (ρ^f*(Real.sqrt (R/2))^f*(R/2)^k/(R/2)^2) ≤
        P*ENNReal.ofReal (R^k) := by
      unfold P
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (half_pos hR).le (by linarith) k) (by positivity)) (sq_nonneg _)
    have hFactor : P * ‖ζ⁻¹^(f/2)‖ₑ ≤ ENNReal.ofReal (4/R^2) *
        ENNReal.ofReal ((a*Real.sqrt R)^f) := by
      dsimp only [P, a]
      rw [← ofReal_norm, norm_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Nat.add_zero, pow_zero, mul_one] using
        nativePositionPretrim_weight_le f 0 0 hf ρ R hρ hR ζ⁻¹
    have hAmp : ENNReal.ofReal (R^k)*‖diff‖ₑ ≤
        48*‖ζ⁻¹^(f/2)‖ₑ*(ENNReal.ofReal (R^(ordinaryJetOrder dirs))*B) :=
      wardOrdinaryContact_scaledWinding_le T R κ κ' hR hκ hκ' raw trim ζ U V hU hV l
    calc
      _ ≤ (P*ENNReal.ofReal (R^k))*‖diff‖ₑ := mul_le_mul' hWeight le_rfl
      _ = P*(ENNReal.ofReal (R^k)*‖diff‖ₑ) := mul_assoc _ _ _
      _ ≤ P*(48*‖ζ⁻¹^(f/2)‖ₑ*(ENNReal.ofReal (R^(ordinaryJetOrder dirs))*B)) :=
        mul_le_mul' le_rfl hAmp
      _ = 48*(P*‖ζ⁻¹^(f/2)‖ₑ)*(ENNReal.ofReal (R^(ordinaryJetOrder dirs))*B) := by ac_rfl
      _ ≤ _ := (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl).trans_eq (by
        change _ = 48*ENNReal.ofReal (4/R^2)*
          (ENNReal.ofReal ((a*Real.sqrt R)^f*R^(ordinaryJetOrder dirs))*B)
        rw [ENNReal.ofReal_mul (by positivity)]
        ac_rfl)
  · simp only [diff, nativePositionContactAmplitude, dite_eq_right h, sub_self, enorm_zero, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.WardMerger
