-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellWithContacts
public import TiltedIsing.Impl.Reference.LatticeContactLimit
import TiltedIsing.Impl.Reference.LabelledContacts
import TiltedIsing.Impl.Reference.SquareChartKineticBudget
import Mathlib.Tactic

/-! # Variation of the finite position contact block -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem positionQuadraticSlopeContactT_sub (T R : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (axis : Fin 2)
    (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    let geom := nativePositionTrimGeometryT T R hR
    nativePositionQuadraticSlopeContact geom (U - V) axis =
      nativePositionQuadraticSlopeContact geom U axis - nativePositionQuadraticSlopeContact geom V axis := by
  intro geom
  let pin := referenceUV_wrappedCoefficientReanchor (f := 2) (q := 0) T (.inl 0)
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let v (x : X) := nativeSquareQuadraticDisplacement T x
  let F (x : X) : ℂ := (nativePositionQuadraticComponent (v x) axis : ℂ)
  have hv : Measurable v := (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
    (referenceUV_wrapReanchor_measurable T (.inl 0 : Fin 2 ⊕ Fin 0))
  have hF : Measurable F := by
    dsimp only [F]
    apply Complex.continuous_ofReal.measurable.comp
    fin_cases axis
    · exact hv.fst
    · exact hv.snd
  have hT : 0 < T := Fact.out
  have hBound (x : X) : ‖F x‖ ≤ T/2 := by
    let q := referenceUV_toSquareTorus T (x (.inl 1) - x (.inl 0))
    have hV : ‖v x‖ ≤ T/2 := by
      change ‖referenceUV_squareCellLift T q‖ ≤ T/2
      rw [referenceUV_squareCellLift_norm T hT, Prod.norm_def]
      exact max_le
        (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.1))
        (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.2))
    refine le_trans ?_ hV
    dsimp only [F]
    rw [Complex.norm_real]
    fin_cases axis
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hInt (Y : VectorMeasure X ℂ) [IsFiniteMeasure Y.variation] :
      (pin Y).Integrable F := by
    haveI : IsFiniteMeasure (pin Y).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) Y)
    exact Integrable.of_bound hF.aestronglyMeasurable _ (Filter.Eventually.of_forall hBound)
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; pin (U - V)]) = _
  rw [map_sub, VectorMeasure.integral_sub_vectorMeasure (hInt U) (hInt V)]
  rfl

/-- The signed torus Taylor amplitude of one row commutes with
subtraction, including the quadratic first moment and the orientation
of the stored contact. -/
theorem nativePositionContactAmplitudeT_sub
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (T R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)]
    (hR : 0 < R) (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (l : NativePositionLocalLabel m) :
    let geom := nativePositionTrimGeometryT T R hR
    nativePositionContactAmplitude trim geom β ζ (U - V) l =
      nativePositionContactAmplitude trim geom β ζ U l - nativePositionContactAmplitude trim geom β ζ V l := by
  classical
  intro geom
  have hFirst {n p : ℕ} (pin : Fin n ⊕ Fin p)
      (U V : VectorMeasure ((Fin n ⊕ Fin p) → ℝ × ℝ) ℂ) :
      nativePositionTrimFirstContact geom pin (U - V) =
        nativePositionTrimFirstContact geom pin U - nativePositionTrimFirstContact geom pin V := by
    simp only [nativePositionTrimFirstContact, map_sub, VectorMeasure.sub_apply]
  have hQuad (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      nativePositionQuadraticContact geom (U - V) =
        nativePositionQuadraticContact geom U - nativePositionQuadraticContact geom V := by
    simp only [nativePositionQuadraticContact, map_sub, VectorMeasure.sub_apply]
  let sum (sign : (Fin f → List (Fin 2)) → ℂ)
      (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
    ((trim.contactAmplitudes geom Y).map fun (d,a) => sign d * a).sum
  have hSum (sign : (Fin f → List (Fin 2)) → ℂ) :
      sum sign (U - V) = sum sign U - sum sign V := by
    dsimp only [sum]
    cases trim with
    | keep => simp [NativePositionTrim.contactAmplitudes]
    | quadratic hf hm _ =>
      subst f
      have hm' : m = 0 := Fin.ext hm
      subst m
      have hSlope (axis : Fin 2) :
          nativePositionQuadraticSlopeContact geom (U - V) axis =
            nativePositionQuadraticSlopeContact geom U axis -
              nativePositionQuadraticSlopeContact geom V axis :=
        positionQuadraticSlopeContactT_sub T R hR axis U V
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hQuad, hSlope]
      ring
    | slope hf hm _ =>
      subst f
      have hm' : m = 0 := Fin.ext hm
      subst m
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hQuad]
      ring
    | quartic =>
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hFirst]
      ring
    | marked =>
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hFirst]
      ring
  by_cases h : f = nativePositionLocalWordLabels.degree m l
  · simp only [nativePositionContactAmplitude, dite_eq_left h]
    rw [← mul_sub]
    apply congrArg (fun z => ζ⁻¹ ^ (f/2) * z)
    let γ := fun k : Fin f => nativePositionLocalWordLabels.colors m l (Fin.cast h k)
    let store := fun k : Fin f => nativePositionLocalWordLabels.directions m l (Fin.cast h k)
    let sign (d : Fin f → List (Fin 2)) : ℂ :=
      if h₂ : f = 2 then
        let back := Fin.cast h₂.symm
        nativePositionQuadraticContactSign (β ∘ back) (γ ∘ back) (d ∘ back) (store ∘ back)
      else if h₄ : f = 4 then
        let back := Fin.cast h₄.symm
        nativePositionQuarticContactSign (β ∘ back) (γ ∘ back)
      else 0
    exact hSum sign
  · simp [nativePositionContactAmplitude, h]

/-- The quadratic first moment costs one inverse incoming radius.
Its bound is uniform in the torus period. -/
theorem nativePositionQuadraticSlopeContactT_enorm_le
    (T κ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hκ : 0 ≤ κ)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) (axis : Fin 2) :
    ‖nativePositionQuadraticSlopeContact (nativePositionTrimGeometryT T R hR) U axis‖ₑ ≤
      ENNReal.ofReal (1 / R) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation := by
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let μ := referenceUV_wrappedCoefficientReanchor T (.inl 0) U
  let F (x : X) : ℂ := (nativePositionQuadraticComponent (nativeSquareQuadraticDisplacement T x) axis : ℂ)
  change ‖∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤ _
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  refine (mul_le_mul' hB (lintegral_mono (g := fun x : X =>
    ENNReal.ofReal (‖x (.inl 1) - x (.inl 0)‖)) ?_)).trans ?_
  · intro x
    let y := x (.inl 1) - x (.inl 0)
    have hNorm : ‖nativeSquareQuadraticDisplacement T x‖ ≤ ‖y‖ := by
      change ‖referenceUV_squareCellLift T (referenceUV_toSquareTorus T y)‖ ≤ ‖y‖
      rw [referenceUV_squareCellLift_norm T Fact.out, Prod.norm_def, Prod.norm_def]
      exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
    change ‖F x‖ₑ ≤ ENNReal.ofReal ‖y‖
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ hNorm
    dsimp only [F]
    rw [Complex.norm_real]
    fin_cases axis
    · exact norm_fst_le _
    · exact norm_snd_le _
  · rw [one_mul]
    exact nativeSquareWrappedDisplacement_mass_le T κ R hR hκ U

private theorem nativePositionQuadraticContactT_enorm_le
    (T κ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hκ : 0 ≤ κ)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ‖nativePositionQuadraticContact (nativePositionTrimGeometryT T R hR) U‖ₑ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation := by
  let μ := referenceUV_wrappedCoefficientReanchor T (.inl 0) U
  change ‖μ Set.univ‖ₑ ≤ _
  refine (μ.enorm_measure_le_variation _).trans ?_
  refine ((referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) U) Set.univ).trans ?_
  rw [Measure.map_apply (referenceUV_wrapReanchor_measurable T _) MeasurableSet.univ, Set.preimage_univ]
  rw [← lintegral_one]
  exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (R • x)

private theorem nativePositionFirstContactT_enorm_le
    {f m : ℕ} (T κ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)]
    [Fact (0 < (R/2)*T)] (hR : 0 < R) (hκ : 0 < κ)
    (pin : Fin f ⊕ Fin m) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    ‖nativePositionTrimFirstContact (nativePositionTrimGeometryT T R hR) pin U‖ₑ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation := by
  obtain ⟨b, J, _, hEq, hBound, _⟩ := exists_nativeJetSquareFirstTrimBranches 0 0 T R κ hR hκ pin
  exact ((congrArg (fun z : ℂ => ‖z‖ₑ) (hEq U).1).symm.le).trans (hBound U)

private theorem nativePositionQuadraticContactSign_enorm_le (raw canonical : Fin 2 → Bool × Bool)
    (dirs store : Fin 2 → List (Fin 2)) :
    ‖nativePositionQuadraticContactSign raw canonical dirs store‖ₑ ≤ 1 := by
  unfold nativePositionQuadraticContactSign
  dsimp only
  split <;> try rename_i h <;> simp only [enorm_zero, zero_le]
  split
  · split <;> try simp
    split <;> simp
  · split
    · rw [enorm_neg]
      split <;> try simp
      split <;> simp
    · simp

private theorem nativePositionQuarticContactSign_enorm_le (raw canonical : Fin 4 → Bool × Bool) :
    ‖nativePositionQuarticContactSign raw canonical‖ₑ ≤ 24 := by
  classical
  unfold nativePositionQuarticContactSign
  split
  · refine (enorm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin 4), (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro π _
        split
        · rw [← ofReal_norm, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
        · simp
      _ = 24 := by norm_num [Fintype.card_perm, Nat.factorial]
  · simp

/-- At fixed output degree the oriented contact amplitude of a raw
torus row is bounded by its pretrim spatial mass. The coefficient is
independent of the torus period. -/
theorem nativePositionContactAmplitudeT_enorm_le
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (T κ R : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) (l : NativePositionLocalLabel m) :
    ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ U l‖ₑ ≤
      (‖ζ⁻¹ ^ (f/2)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R)))) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation := by
  classical
  let geom := nativePositionTrimGeometryT T R hR
  let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation
  let C := ENNReal.ofReal (1/R)
  have hSum (sign : (Fin f → List (Fin 2)) → ℂ) (hSign : ∀ d, ‖sign d‖ₑ ≤ 24) :
      ‖((trim.contactAmplitudes geom U).map fun (d, a) => sign d * a).sum‖ₑ ≤
        24 * (1 + 2*C) * M := by
    have hProd (d : Fin f → List (Fin 2)) (z : ℂ) (K : ℝ≥0∞) (hz : ‖z‖ₑ ≤ K) :
        ‖sign d * z‖ₑ ≤ 24 * K := by
      rw [enorm_mul]
      exact mul_le_mul' (hSign d) hz
    have hOne : 24 * M ≤ 24 * (1 + 2*C) * M := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (le_mul_of_one_le_left' (by simp))
    cases trim with
    | keep => simp [NativePositionTrim.contactAmplitudes]
    | quadratic hf hm _ =>
      subst f
      have hm' : m = 0 := Fin.ext hm
      subst m
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      calc
        _ ≤ 24 * M + (24 * (C*M) + 24 * (C*M)) :=
          (enorm_add_le _ _).trans (add_le_add
            (hProd _ _ M (nativePositionQuadraticContactT_enorm_le T κ R hR hκ.le U))
            ((enorm_add_le _ _).trans (add_le_add
              (hProd _ _ (C*M) (nativePositionQuadraticSlopeContactT_enorm_le T κ R hR hκ.le U 0))
              (hProd _ _ (C*M) (nativePositionQuadraticSlopeContactT_enorm_le T κ R hR hκ.le U 1)))))
        _ = 24 * (1 + 2*C) * M := by ring
    | slope hf hm _ =>
      subst f
      have hm' : m = 0 := Fin.ext hm
      subst m
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact (hProd _ _ M (nativePositionQuadraticContactT_enorm_le T κ R hR hκ.le U)).trans hOne
    | quartic hf _ _ =>
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact (hProd _ _ M (nativePositionFirstContactT_enorm_le T κ R hR hκ _ U)).trans hOne
    | marked _ hm _ =>
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact (hProd _ _ M (nativePositionFirstContactT_enorm_le T κ R hR hκ _ U)).trans hOne
  by_cases h : f = nativePositionLocalWordLabels.degree m l
  · simp only [nativePositionContactAmplitude, dite_eq_left h]
    let γ := fun k : Fin f => nativePositionLocalWordLabels.colors m l (Fin.cast h k)
    let store := fun k : Fin f => nativePositionLocalWordLabels.directions m l (Fin.cast h k)
    let sign (d : Fin f → List (Fin 2)) : ℂ :=
      if h₂ : f = 2 then
        let back := Fin.cast h₂.symm
        nativePositionQuadraticContactSign (β ∘ back) (γ ∘ back) (d ∘ back) (store ∘ back)
      else if h₄ : f = 4 then
        let back := Fin.cast h₄.symm
        nativePositionQuarticContactSign (β ∘ back) (γ ∘ back)
      else 0
    have hSign (d : Fin f → List (Fin 2)) : ‖sign d‖ₑ ≤ 24 := by
      unfold sign
      split
      · exact (nativePositionQuadraticContactSign_enorm_le _ _ _ _).trans (by norm_num)
      · split
        · exact nativePositionQuarticContactSign_enorm_le _ _
        · simp
    change ‖ζ⁻¹ ^ (f/2) * ((trim.contactAmplitudes geom U).map fun (d, a) => sign d * a).sum‖ₑ ≤ _
    rw [enorm_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hSum sign hSign)
  · simp [nativePositionContactAmplitude, h]

/-- The low contact degrees let the pretrim engineering weight pay the
contact extractor at a fixed depth, uniformly in the degree of the
incoming tuple and the torus period. -/
theorem nativePositionContactAmplitudeT_enorm_le_engineeringMass
    {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (T κ R a : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a) (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) (l : NativePositionLocalLabel m) :
    let p := min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R
    let z := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ
    ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ U l‖ₑ ≤
      (z * (24 * (1 + 2 * ENNReal.ofReal (1/R))) * ENNReal.ofReal p⁻¹) *
        (ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) := by
  classical
  intro p z
  have hp : 0 < p := by unfold p; positivity
  let C : ℝ≥0∞ := 24 * (1 + 2 * ENNReal.ofReal (1/R))
  let E : ℝ := (a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs)
  let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation
  have hLow (hf : f = 2 ∨ f = 4) (hD : ordinaryJetOrder dirs ≤ 1) :
      ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β ζ U l‖ₑ ≤
        (z * C * ENNReal.ofReal p⁻¹) * (ENNReal.ofReal E * M) := by
    have hZ : ‖ζ⁻¹ ^ (f/2)‖ₑ ≤ z := by
      rcases hf with h | h <;> rw [h]
      · simpa only [show 2 / 2 = (1 : ℕ) by decide, pow_one] using
          (le_max_left ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ)
      · exact le_max_right _ _
    have hE : p ≤ E := by
      dsimp only [p, E]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · rcases hf with h | h <;> rw [h]
        · exact min_le_left _ _
        · exact min_le_right _ _
      · have h : ordinaryJetOrder dirs = 0 ∨ ordinaryJetOrder dirs = 1 := by omega
        rcases h with h | h <;> rw [h]
        · simpa using min_le_left (1 : ℝ) R
        · simpa using min_le_right (1 : ℝ) R
    have hRecip : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p⁻¹ * ENNReal.ofReal E := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_inv_mul₀ hp).mpr hE)
    calc
      _ ≤ (‖ζ⁻¹ ^ (f/2)‖ₑ * C) * M :=
        nativePositionContactAmplitudeT_enorm_le trim T κ R hR hκ β ζ U l
      _ ≤ (z * C) * (1 * M) := by rw [one_mul]; exact mul_le_mul' (mul_le_mul' hZ le_rfl) le_rfl
      _ ≤ (z * C) * ((ENNReal.ofReal p⁻¹ * ENNReal.ofReal E) * M) :=
        mul_le_mul' le_rfl (mul_le_mul' hRecip le_rfl)
      _ = _ := by ac_rfl
  cases trim with
  | keep =>
    by_cases h : f = nativePositionLocalWordLabels.degree m l <;>
      simp [nativePositionContactAmplitude, h, NativePositionTrim.contactAmplitudes]
  | quadratic hf _ hD => exact hLow (Or.inl hf) (by omega)
  | slope hf _ hD => exact hLow (Or.inl hf) (by omega)
  | quartic hf _ hD => exact hLow (Or.inr hf) (by omega)
  | marked hf _ hD => exact hLow (Or.inl hf) (by omega)

/-- On a coincident contact label, variation charges the signed
amplitude difference before taking its modulus. The weight is
independent of the period. -/
theorem nativePositionContactAtoms_torus_differenceMass_eq
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C)
    (m : Fin 2) (T κ ρ R : ℝ) [Fact (0 < R*T)]
    (a b : ∀ n, C n → ℂ) :
    nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels a m - nativePositionContactAtoms labels b m) =
      ∑' l : C m, ENNReal.ofReal (nativeJetContactWeight m.val ρ R (labels.directions m l)) *
        ‖a m l - b m l‖ₑ := by
  unfold nativeJetFamilyMass
  refine tsum_congr fun l => ?_
  have hSub : nativePositionContactAtoms labels a m l - nativePositionContactAtoms labels b m l =
      VectorMeasure.dirac 0 (a m l - b m l) := by
    ext E hE
    by_cases h0 : 0 ∈ E <;> simp [nativePositionContactAtoms, hE, h0]
  rw [Pi.sub_apply, hSub, nativeJetMass_dirac_contact ⟨.inl ⟨0, labels.positive m l⟩⟩]
  rw [nativeJetContactWeight, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]

/-- A common bound on the coefficient differences controls the mass of
the finite contact block with a constant independent of the period. -/
theorem nativePositionContactAtoms_torus_differenceMass_le
    {C : Fin 2 → Type*} (labels : NativePositionWordLabels C)
    (m : Fin 2) [Fintype (C m)] (T κ ρ R : ℝ) [Fact (0 < R*T)]
    (a b : ∀ n, C n → ℂ) (M : ℝ≥0∞) (h : ∀ l : C m, ‖a m l - b m l‖ₑ ≤ M) :
    nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels a m - nativePositionContactAtoms labels b m) ≤
      ENNReal.ofReal (∑ l : C m, nativeJetContactWeight m.val ρ R (labels.directions m l)) * M := by
  rw [nativePositionContactAtoms_torus_differenceMass_eq, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg
      (f := fun l : C m => nativeJetContactWeight m.val ρ R (labels.directions m l))
      (fun _ _ => le_max_left _ _), Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => mul_le_mul' le_rfl (h l)

/-- A pretrim engineering budget on a batch of signed torus rows gives
absolute summability of their oriented local coefficient and charges
the difference to the summed pretrim mass of the signed differences. -/
theorem nativePositionContactSeries_difference_enorm_le_of_engineeringBudgets
    {I : Type*} (m : Fin 2) (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) m.val (dirs i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (T κ R a : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a) (ζ : ℂ)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (l : NativePositionLocalLabel m) :
    let E (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) (i : I) :=
      ENNReal.ofReal ((a * Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(W i).variation
    let C := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    let row (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) (i : I) :=
      nativePositionContactAmplitude (trim i) (nativePositionTrimGeometryT T R hR) (β i) ζ (W i) l
    (∑' i, E U i) < ⊤ → (∑' i, E V i) < ⊤ →
    (Summable fun i => ‖row U i‖) ∧ (Summable fun i => ‖row V i‖) ∧
      ‖(∑' i, row U i) - (∑' i, row V i)‖ₑ ≤ C * ∑' i, E (U - V) i := by
  intro E C row hU hV
  have hEstimate (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) (i : I) :
      ‖row W i‖ₑ ≤ C * E W i :=
    nativePositionContactAmplitudeT_enorm_le_engineeringMass (trim i) T κ R a hR hκ ha
      (β i) ζ (W i) l
  have hBound (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :
      (∑' i, ‖row W i‖ₑ) ≤ C * ∑' i, E W i := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (hEstimate W)
  have hC : C < ⊤ := by
    unfold C
    finiteness
  have hUSum := tsum_enorm_ne_top_iff_summable_norm.mp
    ((hBound U).trans_lt (ENNReal.mul_lt_top hC hU)).ne
  have hVSum := tsum_enorm_ne_top_iff_summable_norm.mp
    ((hBound V).trans_lt (ENNReal.mul_lt_top hC hV)).ne
  refine ⟨hUSum, hVSum, ?_⟩
  rw [← hUSum.of_norm.tsum_sub hVSum.of_norm]
  have hEq (i : I) : row U i - row V i = row (U - V) i :=
    (nativePositionContactAmplitudeT_sub (trim i) T R hR (β i) ζ (U i) (V i) l).symm
  simp_rw [hEq]
  exact enorm_tsum_le_tsum_enorm.trans (hBound (U - V))

end TiltedIsing.Impl.Reference.Packet7R1
