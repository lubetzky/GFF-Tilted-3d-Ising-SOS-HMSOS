-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledQuadraticDerivatives
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuadraticMass
import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderJetRealization
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
import TiltedIsing.Impl.RG.ReferenceUVTorusProductFourierPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # First-order trim of a native derivative-labelled bilinear -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Subtract the pinned contact of a bilinear which already carries a
field derivative. The remainder places one additional derivative on the
moving occurrence, so an input of total order one yields total order two.
The original labels and the signed wrap remain inside the test. -/
theorem nativeOrdinaryPinnedLabelledPair_firstOrderTrim
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin 2 → Bool × Bool)
    (d e : List (ℝ × ℝ))
    (hshift : ∀ (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      nativeOrdinaryLabelledRetainedRead c L T a read β ![d,e] (fun i => y i+z) =
        nativeOrdinaryLabelledRetainedRead c L T a read β ![d,e] y)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let coord (v : ℝ × ℝ) : Fin 2 → ℝ := ![v.1,v.2]
    let F (R : List (ℝ × ℝ)) (y : ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a read β ![d,R] ![0,y]
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, nativeOrdinaryLabelledRetainedRead c L T a read β ![d,e] (x ∘ Sum.inl) ∂[B; μ]) -
      (∫ᵛ _, F e 0 ∂[B; η]) =
        ∑ i, ∫ᵛ y, F (E i :: e) y
          ∂[B; referencePlanar_p115_taylorJetMeasure 0 η u (fun x => coord (u x) i)] := by
  classical
  intro η u E coord F B
  obtain ⟨hSmooth, hFirst, _⟩ :=
    nativeOrdinaryPinnedPair_fderiv_iteratedFDeriv c L T a read β d e
  change ContDiff ℝ 2 (F e) at hSmooth
  change ∀ y v, fderiv ℝ (F e) y v = F (v :: e) y at hFirst
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let J : Fin 2 ⊕ Fin 0 := .inl 0
  let G (x : X) := nativeOrdinaryLabelledRetainedRead c L T a read β ![d,e] (x ∘ Sum.inl)
  have hT : 0 < T := Fact.out
  have hu : Measurable u :=
    (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
      (referenceUV_wrapReanchor_measurable T J)
  obtain ⟨B₀,hB₀⟩ := (nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read β ![d,e]).2
  have hFb (y : ℝ × ℝ) : ‖F e y‖ ≤ B₀ := hB₀ _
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
  have hpair : (∫ᵛ x, G x ∂[B; μ]) = ∫ᵛ x, F e (u x) ∂[B; η] := by
    change (∫ᵛ x, G x ∂[B; μ]) = ∫ᵛ x, (F e ∘ u) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T J μ]
    rw [referenceUV_wrappedCoefficientReanchor_complexPair T J μ (F e ∘ u)
      (hSmooth.continuous.measurable.comp hu) B₀ (fun x => hFb (u x))]
    apply congrArg (fun H : X → ℂ => ∫ᵛ x, H x ∂[B; μ])
    funext x
    have hh := nativeOrdinaryLabelledRetainedRead_eq_wrap_of_translate c L T a read β ![d,e] hshift x J
    rw [hpin] at hh
    change G x = referenceUV_liftSign (referenceUV_wrapImages T J x) * F e (u x) at hh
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
  have hm (i : Fin 2) : Measurable (fun x => coord (u x) i) := by
    fin_cases i
    · exact hu.fst
    · exact hu.snd
  have hmnorm (x : X) (i : Fin 2) : ‖coord (u x) i‖ ≤ ‖u x‖ := by
    fin_cases i
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hmi (i : Fin 2) : Integrable (fun x => coord (u x) i) η.variation :=
    Integrable.of_bound (hm i).aestronglyMeasurable (T/2)
      (Filter.Eventually.of_forall fun x => (hmnorm x i).trans (hub x))
  have hcoords (x : X) : (∑ i, coord (u x) i • E i) = u x := by
    simp [Fin.sum_univ_two, coord, E]
  have hE (i : Fin 2) : ‖E i‖ ≤ 1 := by
    fin_cases i <;> norm_num [E, Prod.norm_def]
  choose B' hB' using fun i : Fin 2 =>
    (nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read β ![d,E i :: e]).2
  have hBound (y : ℝ × ℝ) :
      ‖fderiv ℝ (F e) y‖ ≤ max 0 (B' 0) + max 0 (B' 1) := by
    apply ContinuousLinearMap.opNorm_le_bound (fderiv ℝ (F e) y) (by positivity)
    intro z
    have hcoord : z.1 • E 0 + z.2 • E 1 = z := by simp [E]
    conv_lhs => rw [← hcoord]
    simp only [map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hFirst, hFirst, add_mul,
      mul_comm (max 0 (B' 0)) ‖z‖, mul_comm (max 0 (B' 1)) ‖z‖]
    exact add_le_add
      (mul_le_mul (norm_fst_le z) ((hB' 0 ![0,y]).trans (le_max_right _ _))
        (norm_nonneg _) (by positivity))
      (mul_le_mul (norm_snd_le z) ((hB' 1 ![0,y]).trans (le_max_right _ _))
        (norm_nonneg _) (by positivity))
  have hTrim := referencePlanar_p115_firstOrderRemainder_eq_jetPairings_of_coordinates
    η u hu E hE (fun i x => coord (u x) i) hm hmi hcoords (F e)
    (hSmooth.of_le (by norm_num)) _ hBound
  dsimp only at hTrim
  have hFi : η.Integrable (fun x => F e (u x)) :=
    Integrable.of_bound (hSmooth.continuous.measurable.comp hu).aestronglyMeasurable B₀
      (Filter.Eventually.of_forall fun x => hFb (u x))
  have hLocal : η.Integrable (fun _ => F e 0) := integrable_const _
  rw [VectorMeasure.integral_fun_sub hFi hLocal] at hTrim
  rw [hpair]
  simpa only [hFirst] using hTrim

/-- A single displacement in the first-order quadratic trim is paid
from the incoming spatial weight in incoming shell units. -/
theorem nativeOrdinaryPinnedLabelledPair_firstOrderMass_le
    (T κ : ℝ) [Fact (0 < T)] (hκ : 0 < κ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (i : Fin 2) :
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let d (y : ℝ × ℝ) : Fin 2 → ℝ := ![y.1,y.2]
    let ν := referencePlanar_p115_taylorJetMeasure 0 η u (fun x => d (u x) i)
    (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0) ∂ν.variation) ≤
      ENNReal.ofReal (2 / (κ/2)^2) *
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
  have hm : Measurable (fun x => d (u x) i) := by
    have hu : Measurable u :=
      (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
        (referenceUV_wrapReanchor_measurable T b)
    fin_cases i
    · exact hu.fst
    · exact hu.snd
  have hj := selectedOrdinaryQuadraticJet_halfRadius_moment_le
    (I := Fin 2 ⊕ Fin 0) T κ hκ (.inl 1) b η 0 1 (fun x => d (u x) i) hm
  simp only [huEq, pow_one] at hj
  specialize hj (fun x => by
    fin_cases i
    · exact norm_fst_le _
    · exact norm_snd_le _)
  have hν : (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0) ∂ν.variation) ≤
      ENNReal.ofReal (2 / (κ/2)^2) * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂η.variation := by
    norm_num [ν, d] at hj ⊢
    exact hj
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
