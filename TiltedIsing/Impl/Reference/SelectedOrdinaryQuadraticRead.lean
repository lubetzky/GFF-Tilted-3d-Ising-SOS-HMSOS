-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticJet
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Signed quadratic Taylor subtraction on native retained words -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The degree-two native readout splits into the local Taylor jet
and the signed remainder on the reanchored coefficient. The same
fermion image sign is used on the quadratic word and on the measure. -/
theorem selectedOrdinaryQuadraticRead_pair_eq_jet_of_translate
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin 2 → Bool × Bool)
    (hshift : ∀ (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      nativeCenteredRetainedRead c L T a read 2 β (fun i => y i+z) =
        nativeCenteredRetainedRead c L T a read 2 β y)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let F (y : ℝ × ℝ) := nativeCenteredRetainedRead c L T a read 2 β ![0,y]
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let d (y : ℝ × ℝ) : Fin 2 → ℝ := ![y.1,y.2]
    let e : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let B := ContinuousLinearMap.mul ℝ ℂ
    ∀ (hF : ContDiff ℝ 2 F) (K : ℝ), (∀ y, ‖iteratedFDeriv ℝ 2 F y‖ ≤ K) →
      (∫ᵛ x, nativeCenteredRetainedRead c L T a read 2 β (x ∘ Sum.inl) ∂[B; μ]) =
        (∫ᵛ x, (F 0 + fderiv ℝ F 0 (u x)) ∂[B; η]) +
          ∑ i, ∑ j, ∫ᵛ y, iteratedFDeriv ℝ 2 F y ![e i,e j]
            ∂[B; referencePlanar_p115_taylorJetMeasure 1 η u (fun x => d (u x) i * d (u x) j)] := by
  classical
  intro F η u d e B hF K hK
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let J : Fin 2 ⊕ Fin 0 := .inl 0
  let G (x : X) := nativeCenteredRetainedRead c L T a read 2 β (x ∘ Sum.inl)
  have hT : 0 < T := Fact.out
  have hu : Measurable u :=
    (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
      (referenceUV_wrapReanchor_measurable T J)
  obtain ⟨_,B₀,hB₀⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a read 2 β
  have hFb (y : ℝ × ℝ) : ‖F y‖ ≤ B₀ := hB₀ _
  have hpin (x : X) : (referenceUV_wrapReanchor T J x ∘ Sum.inl : Fin 2 → ℝ × ℝ) =
      ![0,u x] := by
    funext i
    fin_cases i
    · change referenceUV_squareCellLift T (referenceUV_toSquareTorus T (x J-x J)) = 0
      rw [sub_self]
      exact referenceUV_squareCellLift_zero T
    · rfl
  have hup (x : X) : u (referenceUV_wrapReanchor T J x) = u x :=
    congrFun (referenceUV_wrapReanchor_wrapReanchor T J J x) (.inl 1)
  have hpair : (∫ᵛ x, G x ∂[B; μ]) = ∫ᵛ x, F (u x) ∂[B; η] := by
    change (∫ᵛ x, G x ∂[B; μ]) = ∫ᵛ x, (F ∘ u) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T J μ]
    rw [referenceUV_wrappedCoefficientReanchor_complexPair T J μ (F ∘ u)
      (hF.continuous.measurable.comp hu) B₀ (fun x => hFb (u x))]
    apply congrArg (fun H : X → ℂ => ∫ᵛ x, H x ∂[B; μ])
    funext x
    have hh := nativeCenteredRetainedRead_eq_wrap_of_translate c L T a read β hshift x J
    rw [hpin] at hh
    change G x = referenceUV_liftSign (referenceUV_wrapImages T J x) * F (u x) at hh
    rw [hh]
    rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages T J x) with hs | hs
    · have hx : x ∈ referenceUV_positiveWrap T J := hs
      simp [Set.piecewise_eq_of_mem _ _ _ hx, Function.comp_apply, hup, hs]
    · have hx : x ∉ referenceUV_positiveWrap T J := by
        change ¬ referenceUV_liftSign (referenceUV_wrapImages T J x) = 1
        rw [hs]
        norm_num
      simp [Set.piecewise_eq_of_notMem _ _ _ hx, Function.comp_apply, hup, hs]
  have : IsFiniteMeasure η.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T J μ)
  have hub (x : X) : ‖u x‖ ≤ T/2 := by
    let q := referenceUV_toSquareTorus T (x (.inl 1)-x J)
    change ‖referenceUV_squareCellLift T q‖ ≤ T/2
    rw [referenceUV_squareCellLift_norm T hT, Prod.norm_def]
    exact max_le
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.1))
      (by simpa only [abs_of_pos hT] using AddCircle.norm_le_half_period (p := T) hT.ne' (x := q.2))
  have hu₂ : Integrable (fun x => ‖u x‖^2) η.variation :=
    Integrable.of_bound (hu.norm.pow_const 2).aestronglyMeasurable ((T/2)^2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hub x) _)
  have hFi : η.Integrable (fun x => F (u x)) :=
    Integrable.of_bound (hF.continuous.measurable.comp hu).aestronglyMeasurable B₀
      (Filter.Eventually.of_forall fun x => hFb (u x))
  have hDi : η.Integrable (fun x => fderiv ℝ F 0 (u x)) :=
    Integrable.of_bound ((fderiv ℝ F 0).continuous.measurable.comp hu).aestronglyMeasurable
      (‖fderiv ℝ F 0‖ * (T/2)) (Filter.Eventually.of_forall fun x =>
        ((fderiv ℝ F 0).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_left (hub x) (norm_nonneg _)))
  have hR := referencePlanar_p115_quadraticRemainder_eq_jetPairings η u hu hu₂ F hF K hK
  dsimp only at hR
  simp_rw [sub_sub] at hR
  have hLocal : η.Integrable (fun x => F 0 + fderiv ℝ F 0 (u x)) :=
    (integrable_const (F 0)).add hDi
  rw [VectorMeasure.integral_fun_sub hFi hLocal] at hR
  change (∫ᵛ x, G x ∂[B; μ]) = _
  rw [hpair]
  exact (sub_eq_iff_eq_add.mp hR).trans (add_comm _ _)

/-- The weighted estimate applies to the same signed reanchored
coefficient as the native quadratic readout. The incoming budget is
measured on the original coefficient before wrapping. -/
theorem selectedOrdinaryQuadraticRead_halfRadius_mass_le
    (T κ : ℝ) [Fact (0 < T)] (hκ : 0 < κ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (i j : Fin 2) :
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let d (y : ℝ × ℝ) : Fin 2 → ℝ := ![y.1,y.2]
    let ν := referencePlanar_p115_taylorJetMeasure 1 η u (fun x => d (u x) i * d (u x) j)
    (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0) ∂ν.variation) ≤
      ENNReal.ofReal (24 / (κ/2)^4) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  intro η u d ν
  let b : Fin 2 ⊕ Fin 0 := .inl 0
  have : IsFiniteMeasure η.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T b μ)
  have huEq : (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => referenceUV_squareCellLift T
      (referenceUV_toSquareTorus T (x (.inl 1)) - referenceUV_toSquareTorus T (x b))) = u := by
    funext x
    apply congrArg (referenceUV_squareCellLift T)
    exact Prod.ext (AddCircle.coe_sub T (x (.inl 1)).1 (x b).1).symm
      (AddCircle.coe_sub T (x (.inl 1)).2 (x b).2).symm
  have hj := selectedOrdinaryQuadraticJet_halfRadius_mass_le (I := Fin 2 ⊕ Fin 0) T κ hκ
    (.inl 1) b η i j
  change (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0)
    ∂(referencePlanar_p115_taylorJetMeasure 1 η _ _).variation) ≤ _ at hj
  have hν : (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0) ∂ν.variation) ≤
      ENNReal.ofReal (24 / (κ/2)^4) * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂η.variation := by
    simpa only [ν, d, ← huEq] using hj
  refine hν.trans ?_
  refine mul_le_mul' le_rfl ?_
  have hW := referenceUV_torusSteinerWeight_measurable (I := Fin 2 ⊕ Fin 0) T κ
  calc
    _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(μ.variation.map (referenceUV_wrapReanchor T b)) :=
      lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le T b μ) le_rfl
    _ = _ := by
      rw [lintegral_map hW (referenceUV_wrapReanchor_measurable T b)]
      exact lintegral_congr (referenceUV_torusSteinerWeight_wrap T κ b)

end TiltedIsing.Impl.Reference.Packet7R1
