-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartCoherentLift
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticTrim
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
import TiltedIsing.Impl.Reference.LabelledTrimDifference
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledReadSmooth
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticMass
import Mathlib.Tactic

/-! # Common signed first-order Taylor branches at the working scale -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The first-order Taylor row uses the chosen relative lift for both
the displacement factor and the Taylor segment. The caller supplies the
image-signed measure on the torus and the original measure on the plane. -/
@[expose] noncomputable def nativePositionFirstTaylorRow {f m : ℕ}
    (u : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ((Fin f ⊕ Fin m) → ℝ × ℝ))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) (i : Fin f × Fin 2) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  referencePlanar_p115_taylorJetMeasure 0 U u
    (fun x => (![(u x (.inl i.1)).1, (u x (.inl i.1)).2] : Fin 2 → ℝ) i.2)

/-- Apply the image character of a relative lift before Taylor expansion. -/
@[expose] noncomputable def nativePositionFirstSigned {f m : ℕ} (T : ℝ) [Fact (0 < T)]
    (pin : Fin f ⊕ Fin m)
    (u : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ((Fin f ⊕ Fin m) → ℝ × ℝ)) :
    VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ →+
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ :=
  let S := {x | referenceUV_liftSign
    (fun i => referenceUV_liftImageIndex T (x i - x pin) (u x i)) = 1}
  VectorMeasure.restrictGm S - VectorMeasure.restrictGm Sᶜ

/-- The signed contact amplitude belongs to the coherent lift at the incoming
spatial radius. The lift is retained so that its contact can be compared
with the finite native probes. -/
@[expose] def Packet7R1SquareFirstTrimContact {f m : ℕ}
    (T r : ℝ) (pin : Fin f ⊕ Fin m)
    (b : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ →+ ℂ) : Prop :=
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  ∃ u : X → X, Measurable u ∧ (∀ x, u x pin = 0) ∧
        (∀ x i, referenceUV_toSquareTorus T (u x i) = referenceUV_relativeTorusPositions T pin x i) ∧
        (∀ x, referenceUV_steinerLength (Finset.univ.image (r • u x)) ≤
          referenceUV_steinerLength
            (Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))) + 1) ∧
        ∀ U, b U = (U.restrict {x | referenceUV_liftSign
          (fun i => referenceUV_liftImageIndex T (x i - x pin) (u x i)) = 1} -
          U.restrict {x | referenceUV_liftSign
            (fun i => referenceUV_liftImageIndex T (x i - x pin) (u x i)) = 1}ᶜ) univ

/-- Use one coherent lift for the first-order Taylor trim of both inputs.
The input variation includes the signed image character. The finite
contact and the derivative branches give the exact centered readout.
The lift also determines the image sign used in the contact amplitude.
A field pin covers the quartic, and a source pin covers the marked
bilinear. -/
theorem exists_nativeJetSquareFirstTrimBranches
    {f m : ℕ} (c L T r κ : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (pin : Fin f ⊕ Fin m) :
    let X := (Fin f ⊕ Fin m) → ℝ × ℝ
    let Win (A : VectorMeasure X ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂A.variation
    let Wout (A : VectorMeasure X ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*T) κ ((r/2) • x) ∂A.variation
    let C := ENNReal.ofReal (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ)))
    ∃ (b : VectorMeasure X ℂ →+ ℂ)
      (J : VectorMeasure X ℂ → Fin f × Fin 2 → VectorMeasure X ℂ),
      Packet7R1SquareFirstTrimContact T r pin b ∧
      (let u := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
       ∀ U, b U = (nativePositionFirstSigned T pin u U) univ ∧
         J U = nativePositionFirstTaylorRow u (nativePositionFirstSigned T pin u U)) ∧
      (∀ U, ‖b U‖ₑ ≤ Win U) ∧
      (∀ U [IsFiniteMeasure U.variation], ∀ i, Wout (J U i) ≤ C * Win U) ∧
      (∀ (U V : VectorMeasure X ℂ) [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
        Win U < ⊤ → Win V < ⊤ → ∀ i,
          J (U-V) i = J U i - J V i ∧ Wout (J U i - J V i) ≤ C * Win (U-V)) ∧
      ∀ (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation], Win U < ⊤ →
        ∀ (a : ℂ) (β : Fin f → Bool × Bool) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
          let F (y : X) := nativeCenteredRetainedRead c L T a read f β (y ∘ Sum.inl)
          let dirs (i : Fin f × Fin 2) (l : Fin f) : List (ℝ × ℝ) :=
            if l = i.1 then [(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i.2] else []
          (∫ᵛ x, F (fun l => x l - x pin) ∂[ContinuousLinearMap.mul ℝ ℂ; U]) - F 0 * b U =
            ∑ i, ∫ᵛ y, nativeOrdinaryLabelledRetainedRead c L T a read β (dirs i) (y ∘ Sum.inl)
              ∂[ContinuousLinearMap.mul ℝ ℂ; J U i] := by
  classical
  intro X Win Wout C
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨pin⟩
  let u := (exists_nativeJet_scaledCoherentLift T r hr pin).choose
  obtain ⟨hu, hpin, hq, hℓ⟩ := (exists_nativeJet_scaledCoherentLift T r hr pin).choose_spec
  let img (x : X) (i : Fin f ⊕ Fin m) := referenceUV_liftImageIndex T (x i - x pin) (u x i)
  let S := {x | referenceUV_liftSign (img x) = 1}
  let η (U : VectorMeasure X ℂ) := nativePositionFirstSigned T pin u U
  let b : VectorMeasure X ℂ →+ ℂ :=
    { toFun := fun U => η U univ
      map_zero' := by simp [η]
      map_add' := fun U V => by
        change (nativePositionFirstSigned T pin u (U + V)) univ =
          (nativePositionFirstSigned T pin u U) univ + (nativePositionFirstSigned T pin u V) univ
        rw [map_add, add_apply] }
  let mom (i : Fin f × Fin 2) (x : X) : ℝ := ![(u x (.inl i.1)).1,(u x (.inl i.1)).2] i.2
  let J (U : VectorMeasure X ℂ) (i : Fin f × Fin 2) :=
    nativePositionFirstTaylorRow u (η U) i
  have himg : Measurable img := Measurable.of_eval fun i =>
    (referenceUV_liftImageIndex_measurable T).comp
      (((measurable_pi_apply i).sub (measurable_pi_apply pin)).prodMk
        ((measurable_pi_apply i).comp hu))
  have hS : MeasurableSet S :=
    ((measurable_of_countable referenceUV_liftSign).comp himg) (measurableSet_singleton 1)
  have hvar (U : VectorMeasure X ℂ) : (η U).variation ≤ U.variation := by
    change (U.restrict S - U.restrict Sᶜ).variation ≤ U.variation
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [VectorMeasure.variation_restrict hS, VectorMeasure.variation_restrict hS.compl,
      Measure.restrict_add_restrict_compl hS]
  have hηsub (U V : VectorMeasure X ℂ) : η (U-V) = η U - η V :=
    map_sub (nativePositionFirstSigned T pin u) U V
  have hm (i : Fin f × Fin 2) : Measurable (mom i) := by
    have h := (measurable_pi_apply (Sum.inl i.1 : Fin f ⊕ Fin m)).comp hu
    obtain ⟨l,k⟩ := i
    fin_cases k
    · exact h.fst
    · exact h.snd
  have hmom (i : Fin f × Fin 2) (x : X) : ‖mom i x‖ ≤ ‖u x (.inl i.1)‖ := by
    obtain ⟨l,k⟩ := i
    fin_cases k
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hInt (U : VectorMeasure X ℂ) (hU : Win U < ⊤) (i : Fin f ⊕ Fin m) :
      Integrable (fun x => ‖u x i‖) (η U).variation := by
    refine ⟨((measurable_pi_apply i).comp hu).norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let W (x : X) := referenceUV_torusSteinerWeight (r*T) κ (r • x)
    have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable _ _).comp (measurable_const_smul _)
    have hbound (x : X) : ‖‖u x i‖‖ₑ ≤ C * W x := by
      let A := Finset.univ.image (referenceUV_relativeTorusPositions (r*T) pin (r • x))
      let N := referenceUV_steinerLength A
      have hN : 0 ≤ N := referenceUV_steinerLength_nonneg A (Finset.univ_nonempty.image _)
      have hpinScaled : (r • u x) pin = 0 := by
        rw [Pi.smul_apply, show u x pin = 0 from hpin x, smul_zero]
      have h := displacement_pow_mul_halfWeight_le κ hκ (r • u x) pin i hpinScaled
        N hN (hℓ x) 1
      have hOne : 1 ≤ referencePlanar_steinerWeight κ ((1/2 : ℝ) • (r • u x)) :=
        referencePlanar_steinerWeight_one_le κ hκ.le _
      have hnorm : ‖u x i‖ = r⁻¹ * ‖(r • u x) i‖ := by
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← mul_assoc,
          inv_mul_cancel₀ hr.ne', one_mul]
      rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), hnorm, ENNReal.ofReal_mul (by positivity)]
      have hle := (mul_le_mul' (a := ENNReal.ofReal ‖(r • u x) i‖) le_rfl hOne).trans
        (by simpa only [pow_one] using h)
      rw [mul_one] at hle
      refine (mul_le_mul' le_rfl hle).trans ?_
      change _ ≤ C * referenceUV_torusSteinerWeight (r*T) κ (r • x)
      rw [← referenceUV_torusSteinerWeight_wrap (r*T) κ pin (r • x)]
      have he : referenceUV_torusSteinerWeight (r*T) κ (referenceUV_wrapReanchor (r*T) pin (r • x)) =
          ENNReal.ofReal (referenceUV_steinerWeight κ A) := by
        unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
        simp only [A, referenceUV_wrapReanchor, Function.comp_apply, referenceUV_squareCellLift_quotient]
      rw [he]
      dsimp only [C]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      norm_num [Nat.factorial_succ]
      rw [show 2*κ*(N+1) = 2*κ + 2*κ*N by ring, Real.exp_add]
      calc
        _ = (r⁻¹ * (2880 / (κ/2)^6 * Real.exp (2*κ))) * Real.exp (2*κ*N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_steinerLength_le_weight κ A) (by positivity)
    refine ((lintegral_mono hbound).trans (lintegral_mono' (hvar U) le_rfl)).trans_lt ?_
    rw [lintegral_const_mul _ hW]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU
  have hMass (U : VectorMeasure X ℂ) [IsFiniteMeasure U.variation] (i : Fin f × Fin 2) :
      Wout (J U i) ≤ C * Win U := by
    let _ : IsFiniteMeasure (η U).variation := isFiniteMeasure_of_le _ (hvar U)
    have h := nativeJet_scaledCoherentBranch_weight_le T r κ hr hκ pin (.inl i.1) (η U)
      u hu hpin hℓ 0 1 (mom i) (hm i) (by simpa only [pow_one] using hmom i)
    dsimp only at h
    norm_num [Nat.factorial_succ] at h
    norm_num [C]
    exact h.trans (mul_le_mul' le_rfl (lintegral_mono' (hvar U) le_rfl))
  refine ⟨b, J, ⟨u, hu, hpin, hq, hℓ, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩,
    ?_, hMass, ?_, ?_⟩
  · intro U
    have hOne (x : X) : 1 ≤ referenceUV_torusSteinerWeight (r*T) κ (r • x) :=
      referenceUV_torusSteinerWeight_one_le (r*T) κ hκ.le (r • x)
    have hWin : U.variation univ ≤ Win U := by
      simpa only [lintegral_one] using lintegral_mono (μ := U.variation) hOne
    exact (VectorMeasure.enorm_measure_le_variation (η U) univ).trans
      ((Measure.le_iff.mp (hvar U) _ MeasurableSet.univ).trans hWin)
  · intro U V _ _ hU hV i
    let _ : IsFiniteMeasure (η U).variation := isFiniteMeasure_of_le _ (hvar U)
    let _ : IsFiniteMeasure (η V).variation := isFiniteMeasure_of_le _ (hvar V)
    let _ : IsFiniteMeasure (U-V).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have hJ : J (U-V) i = J U i - J V i := by
      unfold J nativePositionFirstTaylorRow
      rw [hηsub]
      apply nativeLabelledTaylorJetMeasure_sub 0 _ _ u hu _ (hm i)
      · exact (hInt U hU (.inl i.1)).mono' (hm i).aestronglyMeasurable
          (Filter.Eventually.of_forall (hmom i))
      · exact (hInt V hV (.inl i.1)).mono' (hm i).aestronglyMeasurable
          (Filter.Eventually.of_forall (hmom i))
    exact ⟨hJ, hJ ▸ hMass (U-V) i⟩
  · intro U _ hU a β read F dirs
    let _ : IsFiniteMeasure (η U).variation := isFiniteMeasure_of_le _ (hvar U)
    obtain ⟨hsmooth, K, hK⟩ := nativeJetRead_contDiff_derivBound (m := m) c L T a read β (fun _ => [])
    have hF : ContDiff ℝ 1 F := by
      simpa only [F, nativeCenteredRetainedRead, List.map_nil, nativeOrdinaryOccurrenceJet_nil, Function.comp_apply] using hsmooth
    have hD (y : X) : ‖fderiv ℝ F y‖ ≤ K := by
      simpa only [F, nativeCenteredRetainedRead, List.map_nil, nativeOrdinaryOccurrenceJet_nil, Function.comp_apply] using hK y
    have hp := (nativeRetainedRead_coherent_pair_atPin c L T a read β pin U u hu hq).2
    have ht := (nativeRetainedRead_coherent_taylor_of_contDiff c L T a read β (η U) pin u hu hpin
      (hInt U hU) hF K hD).1
    obtain ⟨_, K₀, hK₀⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a read f β
    have hFi : (η U).Integrable (fun x => F (u x)) :=
      Integrable.of_bound (hF.continuous.measurable.comp hu).aestronglyMeasurable K₀
        (Filter.Eventually.of_forall fun x => hK₀ (u x ∘ Sum.inl))
    rw [VectorMeasure.integral_fun_sub hFi (integrable_const (F 0)),
      VectorMeasure.integral_const, ContinuousLinearMap.mul_apply'] at ht
    rw [show (∫ᵛ x, F (fun l => x l - x pin) ∂[ContinuousLinearMap.mul ℝ ℂ; U]) =
      ∫ᵛ x, F (u x) ∂[ContinuousLinearMap.mul ℝ ℂ; η U] from hp]
    rw [show b U = η U univ from rfl]
    simpa only [nativeOrdinaryLabelledRetainedRead, J, nativePositionFirstTaylorRow, mom, dirs, Function.comp_apply] using ht

end TiltedIsing.Impl.Reference.Packet7R1
