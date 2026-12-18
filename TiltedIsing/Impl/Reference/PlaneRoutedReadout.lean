-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCenterTerms
public import TiltedIsing.Impl.Reference.PlaneVectorFubini
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import Mathlib.Tactic

/-! # Fubini against the incoming coefficients: the routed readout of one matching

Step (b3) of the plane readout, piece 7.  For a connected colour-matched matching `σ`, the integral
against the product of the incoming coefficient measures of the retained phase times the
vertex-translation integral of `σ` is the integral over the independent loop momenta of the
product of the routed spectra and of the readouts `planeLeafReadout` of the incoming blocks at
the slot momenta of `planeLegMomentum`.  The `y`-dependence of the routed integrand is a product of
unimodular phases, one per slot, which factors over the blocks. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

theorem measurable_placedBlack (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) :
    Measurable (fun y : PlacedBlocks f src => placedBlack pick y) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem measurable_placedWhite (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) :
    Measurable (fun y : PlacedBlocks f src => placedWhite pick y) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem measurable_placedRetained (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) :
    Measurable (fun y : PlacedBlocks f src => placedRetained pick keepSource y) := by
  refine Measurable.of_eval fun k => ?_
  cases k with
  | inl i =>
    show Measurable (fun y : PlacedBlocks f src =>
      y (pick (.inr (.inr i))).1 (.inl (pick (.inr (.inr i))).2))
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  | inr l =>
    show Measurable (fun y : PlacedBlocks f src => y (keepSource l).1 (.inr (keepSource l).2))
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem measurable_exp_planeLinePairing_comp {α : Type*} [MeasurableSpace α] (P : GMT20Parameters)
    {s : ℝ} (hs : 0 < s) {p : α → ReferenceSamplingPlane} {y : α → ℝ × ℝ}
    (hp : Measurable p) (hy : Measurable y) :
    Measurable (fun x => Complex.exp (planeLinePairing P hs (p x) (y x))) := by
  have h := measurable_planeLinePairing' P hs
  have h2 := hp.prodMk hy
  have h3 := h.comp h2
  exact h3

/-- The routed integrand of a matching `σ` over a generic incidence `G` and center charges `a`, with
line spectra `spec`. -/
@[expose] noncomputable def planeGenericRouted (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (G : DiracConnectedIncidence (Fin (r + 1)) q)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (spec : Fin q → ReferenceSamplingPlane → ℂ) (y : PlacedBlocks f src)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) : ℂ :=
  (∏ e : Fin q, Complex.exp (planeLinePairing P hs (G.routeMomenta a k e)
      (placedBlack pick y (σ e) - placedWhite pick y e))) *
    ∏ e : Fin q, spec e (G.routeMomenta a k e)

/-- The retained phase times the routed integrand is the product of the spectra and of the slot
phases of the blocks. -/
theorem retainedTest_mul_generic (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (G : DiracConnectedIncidence (Fin (r + 1)) q)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (spec : Fin q → ReferenceSamplingPlane → ℂ) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (y : PlacedBlocks f src)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
    planeRetainedTest P hs κ (placedRetained pick keepSource y) *
        planeGenericRouted P hs pick G a σ spec y k =
      (∏ e : Fin q, spec e (G.routeMomenta a k e)) *
        ∏ v, planeLeafPhase P hs (planeLegMomentum pick keepSource σ (G.routeMomenta a k) κ v) (y v) := by
  rw [← planeTotalPhase_eq P hs pick keepSource σ (G.routeMomenta a k) κ y]
  unfold planeGenericRouted
  ring

/-- The joint integrand of the incoming blocks and the loop momenta is measurable. -/
theorem measurable_generic_joint (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (G : DiracConnectedIncidence (Fin (r + 1)) q)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (spec : Fin q → ReferenceSamplingPlane → ℂ) (hspec : ∀ e, Continuous (spec e))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) :
    Measurable (fun p : PlacedBlocks f src ×
        ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
      planeRetainedTest P hs κ (placedRetained pick keepSource p.1) *
        planeGenericRouted P hs pick G a σ spec p.1 p.2) := by
  have hmm : ∀ e, Measurable (fun p : PlacedBlocks f src ×
      ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
        G.routeMomenta a p.2 e) := fun e => (continuous_routeMomenta G a e).measurable.comp measurable_snd
  have hT : Measurable (fun p : PlacedBlocks f src ×
      ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
      planeRetainedTest P hs κ (placedRetained pick keepSource p.1)) :=
    ((measurable_planeRetainedTest P hs κ).comp (measurable_placedRetained pick keepSource)).comp
      measurable_fst
  have hph : Measurable (fun p : PlacedBlocks f src ×
      ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
      ∏ e : Fin q, Complex.exp (planeLinePairing P hs (G.routeMomenta a p.2 e)
        (placedBlack pick p.1 (σ e) - placedWhite pick p.1 e))) := by
    refine Finset.measurable_prod _ fun e _ => ?_
    refine measurable_exp_planeLinePairing_comp P hs (hmm e) ?_
    have h1 : Measurable (fun p : PlacedBlocks f src ×
        ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
        placedBlack pick p.1 (σ e)) :=
      (measurable_pi_apply (σ e)).comp ((measurable_placedBlack pick).comp measurable_fst)
    have h2 : Measurable (fun p : PlacedBlocks f src ×
        ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
        placedWhite pick p.1 e) :=
      (measurable_pi_apply e).comp ((measurable_placedWhite pick).comp measurable_fst)
    exact h1.sub h2
  have hsp : Measurable (fun p : PlacedBlocks f src ×
      ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
      ∏ e : Fin q, spec e (G.routeMomenta a p.2 e)) :=
    Finset.measurable_prod _ fun e _ => (hspec e).measurable.comp (hmm e)
  exact hT.mul (hph.mul hsp)

/-- Fubini against the incoming coefficients: the readout of the integral over the loop momenta of
the retained phase times the routed integrand is the integral over the loop momenta of the product
of the spectra and of the block readouts. -/
theorem generic_readout (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (G : DiracConnectedIncidence (Fin (r + 1)) q)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (spec : Fin q → ReferenceSamplingPlane → ℂ) (hspec : ∀ e, Continuous (spec e))
    (hspecInt : Integrable (fun k : {e : Fin q // e ∉ Set.range G.parentLine} →
        ReferenceSamplingPlane => ∏ e : Fin q, spec e (G.routeMomenta a k e))
      (Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) :
    (referenceUV_coefficientProduct U).Integrable (fun y : PlacedBlocks f src =>
        ∫ k, planeRetainedTest P hs κ (placedRetained pick keepSource y) *
          planeGenericRouted P hs pick G a σ spec y k
          ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane))) ∧
      (∫ᵛ y, ∫ k, planeRetainedTest P hs κ (placedRetained pick keepSource y) *
          planeGenericRouted P hs pick G a σ spec y k
          ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U]) =
        ∫ k, (∏ e : Fin q, spec e (G.routeMomenta a k e)) *
          ∏ v, planeLeafReadout P hs (U v)
            (planeLegMomentum pick keepSource σ (G.routeMomenta a k) κ v)
          ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  set μ := referenceUV_coefficientProduct U with hμ
  set ν : Measure ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :=
    Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane) with hν
  have hgm := measurable_generic_joint P hs pick keepSource G a σ spec hspec κ
  have hg : Integrable (fun p : PlacedBlocks f src ×
      ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
      planeRetainedTest P hs κ (placedRetained pick keepSource p.1) *
        planeGenericRouted P hs pick G a σ spec p.1 p.2) (μ.variation.prod ν) := by
    have h1 : Integrable (fun p : PlacedBlocks f src ×
        ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) =>
        (1 : ℝ) * ‖∏ e : Fin q, spec e (G.routeMomenta a p.2 e)‖) (μ.variation.prod ν) :=
      (integrable_const (1 : ℝ)).mul_prod hspecInt.norm
    refine h1.mono' hgm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [retainedTest_mul_generic, norm_mul, norm_prod (s := Finset.univ)
      (f := fun v => planeLeafPhase P hs (planeLegMomentum pick keepSource σ (G.routeMomenta a p.2) κ v)
        (p.1 v))]
    simp only [norm_planeLeafPhase, Finset.prod_const_one, mul_one, one_mul, le_refl]
  refine ⟨hg.integral_prod_left, ?_⟩
  have hinnerM : Measurable (fun y : PlacedBlocks f src => ∫ k, planeRetainedTest P hs κ
      (placedRetained pick keepSource y) * planeGenericRouted P hs pick G a σ spec y k ∂ν) :=
    (hgm.stronglyMeasurable.integral_prod_right').measurable
  rw [vectorIntegral_integral_comm μ ν (fun y k => planeRetainedTest P hs κ
    (placedRetained pick keepSource y) * planeGenericRouted P hs pick G a σ spec y k) hgm hg]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp_rw [retainedTest_mul_generic]
  have hmeasP : Measurable (fun y : PlacedBlocks f src => ∏ v : Fin (r + 1),
      planeLeafPhase P hs (planeLegMomentum pick keepSource σ (G.routeMomenta a k) κ v) (y v)) :=
    Finset.measurable_prod _ fun v _ => (measurable_planeLeafPhase P hs _).comp (measurable_pi_apply v)
  have hintP : μ.Integrable (fun y : PlacedBlocks f src => ∏ v : Fin (r + 1),
      planeLeafPhase P hs (planeLegMomentum pick keepSource σ (G.routeMomenta a k) κ v) (y v)) :=
    Integrable.of_bound hmeasP.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [norm_prod]
      simp only [norm_planeLeafPhase, Finset.prod_const_one, le_refl])
  rw [vectorIntegral_const_mul μ _ _ hmeasP hintP]
  congr 1
  exact referenceUV_coefficientProduct_pair U
    (fun v yv => planeLeafPhase P hs (planeLegMomentum pick keepSource σ (G.routeMomenta a k) κ v) yv)
    (fun v => Integrable.of_bound (measurable_planeLeafPhase P hs _).aestronglyMeasurable 1
      (ae_of_all _ fun y => (norm_planeLeafPhase P hs _ y).le))

end

end TiltedIsing.Impl.Reference.Packet7R1
