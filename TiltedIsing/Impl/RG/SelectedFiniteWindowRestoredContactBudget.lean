-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticMassContact
public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContactBudget
import all TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContactBudget
public import TiltedIsing.Impl.Reference.PositionQuarticContactPrice
import TiltedIsing.Impl.Reference.PositionOrdinaryContactLimit
import TiltedIsing.Impl.Reference.NativeColumnBareContact
import all TiltedIsing.Impl.Reference.PositionContactVariation

/-! # Restored contact prices in the outgoing engineering units -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem quarticContact_weighted_half_le
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (T κ a R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (γ : Fin 4 → Bool × Bool) :
    ENNReal.ofReal (nativeJetContactWeight 0 a (R/2) (fun _ : Fin 4 => [])) *
      ‖nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR)
        β ζ μ (.inr γ)‖ₑ ≤
      (24 * ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ) * nativeJetMass T κ a R R dirs μ := by
  classical
  let G := nativePositionTrimGeometryT T R hR
  by_cases hf : f = 4
  · subst f
    by_cases hγ : γ = nativePositionLocalQuarticColors
    · subst γ
      have hPrice : nativeJetContactWeight 0 a (R/2) (fun _ : Fin 4 => []) = a^4 := by
        unfold nativeJetContactWeight
        simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
        rw [show (Real.sqrt (R/2))^4 = (R/2)^2 by
          rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (half_pos hR).le],
          mul_div_cancel_right₀ _ (pow_ne_zero _ (half_pos hR).ne'), max_eq_right (by positivity)]
      have hEq := nativePositionContactAmplitude_eq_mul_undivided (m := 0) tr G β ζ μ
        (.inr nativePositionLocalQuarticColors)
      have h := nativePositionQuarticContactT_enorm_le_engineeringMass tr T κ R a hR hκ ha β μ
      have hMass : nativeJetMass T κ a R R dirs μ =
          ENNReal.ofReal ((a * Real.sqrt R)^4 * R^(ordinaryJetOrder dirs) / R^2) *
            (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation) := by
        simp only [nativeJetMass, mul_pow, add_zero]
        rfl
      rw [← hMass] at h
      change ENNReal.ofReal (nativeJetContactWeight 0 a (R/2) (fun _ : Fin 4 => [])) *
        ‖nativePositionContactAmplitude (m := 0) tr G β ζ μ (.inr nativePositionLocalQuarticColors)‖ₑ ≤ _
      rw [hPrice, hEq, enorm_mul]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h)).trans_eq ?_
      have hc : (ENNReal.ofReal (a^4)) * ENNReal.ofReal (a^4)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), ENNReal.ofReal_one]
      rw [show 4 / 2 = 2 by decide]
      rw [show ENNReal.ofReal (a^4) * (‖ζ⁻¹ ^ (2 : ℕ)‖ₑ *
          (24 * ENNReal.ofReal (a^4)⁻¹ * nativeJetMass T κ a R R dirs μ)) =
          (ENNReal.ofReal (a^4) * ENNReal.ofReal (a^4)⁻¹) *
            ((24 * ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ) * nativeJetMass T κ a R R dirs μ) from by ac_rfl,
        hc, one_mul]
    · have hdeg : (4 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inr γ) := rfl
      have hSign :
          nativePositionQuarticContactSign β γ = 0 := by
        simp [nativePositionQuarticContactSign, hγ]
      have hC : nativePositionContactAmplitude (m := 0) tr G β ζ μ (.inr γ) = 0 := by
        simp only [nativePositionContactAmplitude, dite_eq_left hdeg, show ¬ (4 : ℕ) = 2 by decide,
          dite_false, dite_true, Fin.cast_refl, Function.comp_id]
        change ζ⁻¹ ^ (4/2 : ℕ) * (((tr.contactAmplitudes G μ).map fun (_,a) =>
          nativePositionQuarticContactSign β γ * a).sum) = 0
        simp only [hSign, zero_mul]
        induction tr.contactAmplitudes G μ with
        | nil => simp
        | cons x l ih => simpa only [List.map_cons, List.sum_cons, zero_add] using ih
      simp only [G] at hC
      rw [hC, enorm_zero, mul_zero]
      exact zero_le
  · have hdeg : f ≠ nativePositionLocalWordLabels.degree 0 (.inr γ) := hf
    simp only [nativePositionContactAmplitude, dite_eq_right hdeg, enorm_zero, mul_zero, zero_le]

/-- Every ordinary restored atom is priced in the next engineering units
by the same incoming row mass. The bound keeps the outgoing divisor and
works for all ordered contact labels. -/
theorem nativePositionOrdinaryContact_weighted_half_le
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (T κ a R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hR1 : R ≤ 1) (hκ : 0 < κ) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (l : NativePositionLocalLabel 0) :
    ENNReal.ofReal (nativeJetContactWeight 0 a (R/2) (nativePositionLocalWordLabels.directions 0 l)) *
      ‖nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR) β ζ μ l‖ₑ ≤
      (72 * ‖ζ⁻¹‖ₑ + 24 * ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ) * nativeJetMass T κ a R R dirs μ := by
  classical
  rcases l with (⟨γ, _ | ⟨field,axis⟩⟩ | γ)
  · let v := nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR)
      β ζ μ (.inl (γ,none))
    have hW : nativeJetContactWeight 0 a (R/2) (fun _ : Fin 2 => []) =
        2 * nativeJetContactWeight 0 a R (fun _ : Fin 2 => []) := by
      have hK (s : ℝ) (hs : 0 < s) :
          nativeJetContactWeight 0 a s (fun _ : Fin 2 => []) = a^2 / s := by
        simp only [nativeJetContactWeight, ordinaryJetOrder, List.length_nil, Finset.sum_const_zero,
          add_zero, pow_zero, mul_one, Real.sq_sqrt hs.le]
        rw [max_eq_right (by positivity)]
        field_simp
      rw [hK _ (half_pos hR), hK _ hR]
      ring
    change ENNReal.ofReal (nativeJetContactWeight 0 a (R/2) (fun _ : Fin 2 => [])) * ‖v‖ₑ ≤ _
    rw [hW, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
    have h := nativePositionQuadraticMassContact_weighted_le tr T κ a R hR hκ.le ha β ζ μ γ
    apply (mul_le_mul' le_rfl h).trans
    rw [← mul_assoc]
    exact mul_le_mul' ((mul_le_mul' (by norm_num : (2 : ℝ≥0∞) ≤ 72) le_rfl).trans le_self_add) le_rfl
  · let d := nativePositionQuadraticContactDirs (some (field,axis))
    have hd : ordinaryJetOrder d = 1 := by
      fin_cases field <;> simp [d, ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
    have hW : nativeJetContactWeight 0 a (R/2) d = a^2 := by
      rw [nativeJetContactWeight, hd, add_zero, pow_one, Real.sq_sqrt (half_pos hR).le,
        show a^2 * (R/2) * (R/2) / (R/2)^2 = a^2 from by field_simp]
      exact max_eq_right (sq_nonneg a)
    change ENNReal.ofReal (nativeJetContactWeight 0 a (R/2) d) * _ ≤ _
    rw [hW]
    have h := nativePositionContactAmplitudeT_enorm_le_engineeringMass_degreeTwo
      tr T κ R a hR hR1 hκ ha β ζ μ (.inl (γ,some (field,axis))) rfl
    refine (mul_le_mul' le_rfl h).trans ?_
    let E := ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
    let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation
    have hE : ENNReal.ofReal (a^2) * ENNReal.ofReal ((a^2 * R^2)⁻¹) * E =
        ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg a), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hBudget : ENNReal.ofReal (a^2) * ((‖ζ⁻¹‖ₑ * 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * (E * M)) =
        (72 * ‖ζ⁻¹‖ₑ) * nativeJetMass T κ a R R dirs μ := by
      rw [show ENNReal.ofReal (a^2) * ((‖ζ⁻¹‖ₑ * 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) * (E * M)) =
        (72 * ‖ζ⁻¹‖ₑ) * ((ENNReal.ofReal (a^2) * ENNReal.ofReal ((a^2 * R^2)⁻¹) * E) * M) from by ac_rfl,
        hE]
      unfold nativeJetMass
      rw [show (a * Real.sqrt R)^f = a^f * (Real.sqrt R)^f from mul_pow _ _ _]
      simp only [add_zero]
      rfl
    exact hBudget.le.trans (mul_le_mul' le_self_add le_rfl)
  · exact (quarticContact_weighted_half_le tr T κ a R hR hκ ha β ζ μ γ).trans
      (mul_le_mul' le_add_self le_rfl)

/-- The marked restored label pays its contact in the next engineering
units with the incoming marked mass as its bound. -/
theorem nativePositionMarkedContact_weighted_half_le
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 1 dirs)
    (T κ a R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel 1) :
    ENNReal.ofReal (nativeJetContactWeight 1 a (R/2) (nativePositionLocalWordLabels.directions 1 l)) *
      ‖nativePositionContactAmplitude (m := 1) tr (nativePositionTrimGeometryT T R hR) β 1 μ l‖ₑ ≤
      nativeJetMass T κ a R R dirs μ := by
  have hW : nativeJetContactWeight 1 a (R/2) (fun _ : Fin 2 => []) = a^2 := by
    rw [nativeJetContactWeight]
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, zero_add, pow_one,
      Real.sq_sqrt (half_pos hR).le, show a^2 * (R/2) * (R/2) / (R/2)^2 = a^2 from by field_simp]
    exact max_eq_right (sq_nonneg a)
  change ENNReal.ofReal (nativeJetContactWeight 1 a (R/2) (fun _ : Fin 2 => [])) * _ ≤ _
  rw [hW]
  refine (mul_le_mul' le_rfl (nativePositionMarkedContactAmplitudeT_enorm_le_of_mass
    tr T κ R a hR hκ ha β μ l)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg a), mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),
    ENNReal.ofReal_one, one_mul]

/-- A weighted bound for every raw row controls the signed restored
contact block, after summing its Taylor terms and subtracting the kinetic
atom at the outgoing ratio. The constant uses the number of local labels
and is independent of the raw row count, receiving scale and period. -/
theorem nativePositionRestoredContactBatch_weighted_half_le
    {I : Type*} (m : Fin 2) (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (tr : ∀ i, NativePositionTrim (f i) m.val (dirs i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (T κ a R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hR1 : R ≤ 1) (hκ : 0 < κ) (ha : 0 < a) (z : ℂ) :
    let labels := nativePositionLocalWordLabels
    let ζ := if m = 0 then 1 + z else 1
    let G := nativePositionTrimGeometryT T R hR
    let C := max 1 (72 * ‖ζ⁻¹‖ₑ + 24 * ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ)
    let A (l : NativePositionLocalLabel m) := ∑' i, nativePositionContactAmplitude
      (tr i) G (β i) ζ (U i) l
    let E := ∑' i, nativeJetMass T κ a R R (dirs i) (U i)
    E < ⊤ →
    (∀ l, Summable (fun i => ‖nativePositionContactAmplitude (tr i) G (β i) ζ (U i) l‖)) ∧
    (∑ l : NativePositionLocalLabel m,
        ENNReal.ofReal (nativeJetContactWeight m.val a (R/2) (labels.directions m l)) *
          ‖A l - Weak51.FiniteWindow.finiteWindowKineticContacts z m l‖ₑ) ≤
      Fintype.card (NativePositionLocalLabel m) *
        (C * E + ENNReal.ofReal (a^2) * (‖(1+z)⁻¹‖ₑ * ‖z‖ₑ)) := by
  classical
  intro labels ζ G C A E hE
  let w (l : NativePositionLocalLabel m) :=
    ENNReal.ofReal (nativeJetContactWeight m.val a (R/2) (labels.directions m l))
  have hw (l : NativePositionLocalLabel m) : 0 < w l := by
    apply ENNReal.ofReal_pos.mpr
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    positivity
  have hRow (i : I) (l : NativePositionLocalLabel m) :
      w l * ‖nativePositionContactAmplitude (tr i) G (β i) ζ (U i) l‖ₑ ≤
        C * nativeJetMass T κ a R R (dirs i) (U i) := by
    fin_cases m
    · change _ ≤ max 1 (72 * ‖(1+z)⁻¹‖ₑ + 24 * ‖(1+z)⁻¹ ^ (2 : ℕ)‖ₑ) * _
      exact (nativePositionOrdinaryContact_weighted_half_le (tr i) T κ a R hR hR1 hκ ha
        (β i) (1+z) (U i) l).trans (mul_le_mul' (le_max_right _ _) le_rfl)
    · change _ ≤ C * _
      exact (nativePositionMarkedContact_weighted_half_le (tr i) T κ a R hR hκ ha
        (β i) (U i) l).trans (le_mul_of_one_le_left' (le_max_left _ _))
  have hsum (l : NativePositionLocalLabel m) :
      w l * ∑' i, ‖nativePositionContactAmplitude (tr i) G (β i) ζ (U i) l‖ₑ ≤ C * E := by
    simp only [E, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (hRow · l)
  have hFin : C * E < ⊤ := by
    refine ENNReal.mul_lt_top ?_ hE
    unfold C
    finiteness
  have hs (l : NativePositionLocalLabel m) : Summable (fun i =>
      ‖nativePositionContactAmplitude (tr i) G (β i) ζ (U i) l‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    intro h
    have hmul := (hsum l).trans_lt hFin
    rw [h, ENNReal.mul_top (hw l).ne'] at hmul
    exact (lt_irrefl _ hmul)
  refine ⟨hs,?_⟩
  refine le_trans (b := ∑ _ : NativePositionLocalLabel m,
    (C * E + ENNReal.ofReal (a^2) * (‖(1+z)⁻¹‖ₑ * ‖z‖ₑ))) ?_ (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl])
  apply Finset.sum_le_sum
  intro l _
  have hA : w l * ‖A l‖ₑ ≤ C * E := (mul_le_mul' le_rfl
    enorm_tsum_le_tsum_enorm).trans (hsum l)
  have hK := Weak51.FiniteWindow.kineticContact_weightedAmplitude_le m a (R/2) (half_pos hR) z l
  exact (mul_le_mul' le_rfl enorm_sub_le).trans (by rw [mul_add]; exact add_le_add hA hK)

end TiltedIsing.Impl.Reference.Packet7R1
