-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointDiagonalCorollary
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
import TiltedIsing.Impl.Transfer.PeriodicPositiveDensityLaw
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The mixing input for the interface orientation marginal -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter Topology Lozenge Transfer
open Dimers (translatePlaneMatching)
open scoped TiltedIsing.Impl TiltedIsing.Impl.Transfer

/-- Orientations at the black sites of a plane matching, the coordinates
of the interface base datum (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
@[expose] def interfaceSectorOrientationField (M : PlaneHoneycombMatching) :
    (ℤ × ℤ) → Fin 3 :=
  fun x => M.val (blackVertex x)

/-- The orientation encoder is measurable in the product sigma-algebra. -/
theorem measurable_interfaceSectorOrientationField : Measurable interfaceSectorOrientationField :=
  Measurable.of_eval fun x => (measurable_pi_apply (blackVertex x)).comp measurable_subtype_coe

/-- A mixing prescribed-sector lozenge law supplies the cylinder-covariance
mixing field of the joint diagonal limit on its orientation pushforward
(Theorem 5.44 [`thm:fixed-sector-limit`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceSectorOrientation_baseMixing_of_lozengeMixing
    (L : StationaryErgodicLozengeLaw) (hmix : HmsosMixingLozengeLaw L) :
    JointLimitBaseMixing (G := JointDiagonalShift)
      (L.measure.map interfaceSectorOrientationField) := by
  classical
  let : IsProbabilityMeasure L.measure := L.probability
  let o := interfaceSectorOrientationField
  have ho : Measurable o := measurable_interfaceSectorOrientationField
  intro f h
  let E (a : f.window → Fin 3) : Set PlaneHoneycombMatching :=
    (f.window.restrict ∘ o) ⁻¹' {a}
  let F (b : h.window → Fin 3) : Set PlaneHoneycombMatching :=
    (h.window.restrict ∘ o) ⁻¹' {b}
  have hE (a) : MeasurableSet (E a) :=
    ((Finset.measurable_restrict f.window).comp ho) (measurableSet_singleton _)
  have hF (b) : MeasurableSet (F b) :=
    ((Finset.measurable_restrict h.window).comp ho) (measurableSet_singleton _)
  let shift (z : JointDiagonalShift) := translatePlaneMatching (-z.toAdd)
  have hshift (z : JointDiagonalShift) (M : PlaneHoneycombMatching) :
      o M ∘ (fun i => i + z.toAdd) = o (shift z M) := by
    funext i
    change M.val (blackVertex (i + z.toAdd)) =
      M.val (translateHex (-(-z.toAdd)) (blackVertex i))
    rw [neg_neg]
    rfl
  let I (A : Set PlaneHoneycombMatching) := A.indicator (fun _ => (1 : ℝ))
  have hval (k : JointLimitCylinder (ℤ × ℤ) (Fin 3)) (M : PlaneHoneycombMatching) :
      k.eval (o M) = ∑ a : k.window → Fin 3,
        k.value a * I ((k.window.restrict ∘ o) ⁻¹' {a}) M := by
    rw [Finset.sum_eq_single (k.window.restrict (o M))]
    · simp [I, JointLimitCylinder.eval]
    · intro a _ ha
      simp [I, Ne.symm ha]
    · simp
  have hcov (z : JointDiagonalShift) :
      jointLimitCovariance (L.measure.map o) f.eval
        (fun s => h.eval (s ∘ fun i => i + z.toAdd)) =
      ∑ a : f.window → Fin 3, ∑ b : h.window → Fin 3,
        f.value a * h.value b *
          (L.measure.real (E a ∩ shift z ⁻¹' F b) -
            L.measure.real (E a) * L.measure.real (F b)) := by
    have hm : Measurable (fun s => h.eval (s ∘ fun i => i + z.toAdd)) := by
      convert (h.reindex (fun i => i + z.toAdd)).measurable_eval using 1
      funext s
      exact (h.reindex_eval _ _).symm
    rw [jointLimit_covariance_map L.measure o ho _ _ f.measurable_eval hm]
    have hf : (f.eval ∘ o) = fun M => ∑ a, f.value a * I (E a) M :=
      funext (hval f)
    have hh : (fun s => h.eval (s ∘ fun i => i + z.toAdd)) ∘ o =
        fun M => ∑ b, h.value b * I (shift z ⁻¹' F b) M := by
      funext M
      change h.eval (o M ∘ fun i => i + z.toAdd) = _
      rw [hshift]
      exact hval h (shift z M)
    have hFz (b) : MeasurableSet (shift z ⁻¹' F b) :=
      measurable_translatePlaneMatching _ (hF b)
    have hb (c : ℝ) (A : Set PlaneHoneycombMatching) (M : PlaneHoneycombMatching) :
        |c * I A M| ≤ |c| := by
      by_cases hA : M ∈ A <;> simp [I, hA]
    rw [hf, hh, jointLimit_covariance_finsetSum L.measure Finset.univ Finset.univ
      (fun a M => f.value a * I (E a) M) (fun b M => h.value b * I (shift z ⁻¹' F b) M)
      (fun a => ((measurable_const.indicator (hE a))).const_mul _)
      (fun b => ((measurable_const.indicator (hFz b))).const_mul _)
      f.bound_nonneg (fun a M => (hb _ _ _).trans (f.bounded a))
      (fun b M => (hb _ _ _).trans (h.bounded b))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hi : (fun M => I (E a) M * I (shift z ⁻¹' F b) M) =
        I (E a ∩ shift z ⁻¹' F b) := by
      funext M
      by_cases h₁ : M ∈ E a <;> by_cases h₂ : M ∈ shift z ⁻¹' F b <;>
        simp [I, h₁, h₂]
    have hp : (fun M => f.value a * I (E a) M * (h.value b * I (shift z ⁻¹' F b) M)) =
        fun M => (f.value a * h.value b) * I (E a ∩ shift z ⁻¹' F b) M := by
      funext M
      rw [← hi]
      ring
    have hpres : L.measure.real (shift z ⁻¹' F b) = L.measure.real (F b) :=
      congrArg ENNReal.toReal (L.stationary_set z.toAdd _ (hF b))
    have hI (A : Set PlaneHoneycombMatching) (hA : MeasurableSet A) :
        (∫ M, I A M ∂L.measure) = L.measure.real A := integral_indicator_one hA
    unfold jointLimitCovariance
    rw [hp, integral_const_mul, integral_const_mul, integral_const_mul,
      hI _ ((hE a).inter (hFz b)), hI _ (hE a), hI _ (hFz b), hpres]
    ring
  have hz (z : JointDiagonalShift) (i : ℤ × ℤ) :
      jointDiagonalSiteAction.smul z⁻¹ i = i + z.toAdd := by
    change i - (z⁻¹).toAdd = _
    simp [sub_eq_add_neg]
  change Tendsto (fun z : JointDiagonalShift => jointLimitCovariance (L.measure.map o)
    f.eval (fun s => h.eval (s ∘ fun i => jointDiagonalSiteAction.smul z⁻¹ i))) cofinite (𝓝 0)
  simp_rw [hz, hcov]
  have ht (a : f.window → Fin 3) (b : h.window → Fin 3) :
      Tendsto (fun z : JointDiagonalShift => f.value a * h.value b *
        (L.measure.real (E a ∩ shift z ⁻¹' F b) -
          L.measure.real (E a) * L.measure.real (F b))) cofinite (𝓝 0) := by
    have hc := (hmix (E a) (F b) (hE a) (hF b)).comp
      ((neg_injective.comp Multiplicative.toAdd.injective : Function.Injective
        (fun z : JointDiagonalShift => -z.toAdd)).tendsto_cofinite)
    have hsub := hc.sub
      (tendsto_const_nhds (x := L.measure.real (E a) * L.measure.real (F b)))
    have hmul := hsub.const_mul (f.value a * h.value b)
    simpa only [Function.comp_def, shift, sub_self, mul_zero] using hmul
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => ht a b)

/-- Weak matching convergence gives exactly the finite orientation-cylinder
probabilities used by the joint diagonal limit (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceSectorOrientation_baseConvergence_of_matchingConvergence
    {ι : Type*} {l : Filter ι} (P : ι → ProbabilityMeasure PlaneHoneycombMatching)
    (ν : ProbabilityMeasure PlaneHoneycombMatching) (h : Tendsto P l (𝓝 ν))
    (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → Fin 3) :
    Tendsto (fun k => ((P k : Measure PlaneHoneycombMatching).map interfaceSectorOrientationField)
      {φ | ∀ i ∈ C, φ i = η i}) l
      (𝓝 (((ν : Measure PlaneHoneycombMatching).map interfaceSectorOrientationField)
        {φ | ∀ i ∈ C, φ i = η i})) := by
  let S : Set ((ℤ × ℤ) → Fin 3) := {φ | ∀ i ∈ C, φ i = η i}
  have hS : IsClopen S := by
    have he : S = (C.restrict : ((ℤ × ℤ) → Fin 3) → C → Fin 3) ⁻¹' {C.restrict η} := by
      ext φ
      simp [S, funext_iff]
    rw [he]
    exact (isClopen_discrete _).preimage (continuous_pi fun i : C => continuous_apply i.1)
  have ho : Continuous interfaceSectorOrientationField :=
    continuous_pi fun i => (continuous_apply (blackVertex i)).comp continuous_subtype_val
  let : TopologicalSpace.PseudoMetrizableSpace PlaneHoneycombMatching :=
    hmsosRawMatchingObservation_isClosedEmbedding.isEmbedding.isInducing.pseudoMetrizableSpace
  let T := interfaceSectorOrientationField ⁻¹' S
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h
    (show IsClopen T from hS.preimage ho)
  have hcoe (μ : ProbabilityMeasure PlaneHoneycombMatching) : (↑(μ T) : ENNReal) =
      (μ : Measure PlaneHoneycombMatching) T :=
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _
  have hlim := (ENNReal.continuous_coe.tendsto (ν T)).comp ht
  change Tendsto (fun k => ((P k : Measure PlaneHoneycombMatching).map interfaceSectorOrientationField) S)
    l (𝓝 (((ν : Measure PlaneHoneycombMatching).map interfaceSectorOrientationField) S))
  simp only [Measure.map_apply ho.measurable hS.2.measurableSet]
  change Tendsto (fun k => (P k : Measure PlaneHoneycombMatching) T)
    l (𝓝 ((ν : Measure PlaneHoneycombMatching) T))
  rw [← hcoe ν]
  exact hlim.congr fun k => hcoe (P k)

/-! ## Statement

The probability measure in `interfaceSectorOrientation_baseMixing_of_lozengeMixing`
is the black-site orientation pushforward of the prescribed-sector limit.
The hypothesis is the source's mixing of the limiting tiling law, Theorem 5.44 [`thm:fixed-sector-limit`].
The conclusion is the bounded-cylinder mixing used at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`],
with translations in the same sign convention as the joint diagonal law.
-/

end TiltedIsing.Impl.RG
