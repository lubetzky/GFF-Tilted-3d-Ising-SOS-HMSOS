-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroJointEndpoint
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointSupport
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedF57

/-! # Support of setwise frame limits

The pinned support passes directly through setwise convergence, including at
zero coupling. No variation-convergence assumption is needed. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A setwise limit of vector measures supported on a measurable set remains
supported there in variation. -/
theorem referencePlanar_setwise_support
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (ν : VectorMeasure X ℂ) (E : Set X) (hE : MeasurableSet E)
    (hs : ∀ N, ∀ᵐ x ∂(μ N).variation, x ∈ E)
    (hl : ∀ S, MeasurableSet S → Tendsto (fun N => μ N S) atTop (nhds (ν S))) :
    ∀ᵐ x ∂ν.variation, x ∈ E := by
  rw [ae_iff]
  apply (VectorMeasure.variation_apply_eq_zero hE.compl).2
  intro T hTE hT
  have hz : ∀ N, μ N T = 0 := by
    intro N
    apply (VectorMeasure.variation_apply_eq_zero hE.compl).1 (ae_iff.mp (hs N)) T hTE hT
  have ht := hl T hT
  have ht0 : Tendsto (fun N : ℕ => μ N T) atTop (nhds 0) := by
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  exact tendsto_nhds_unique ht ht0

/-- Any setwise limit of the unshifted width-frame cutoff series is pinned at
its first field slot, for every coupling, including zero. -/
theorem referencePlanar_widthFrame_setwise_anchor
    (width : ℝ) (f : ℕ) (hf : 2 ≤ f ∧ Even f)
    (α : Fin f → Bool × Bool) (g : ℂ)
    (hu : ∀ N, (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (W : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hl : ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
          width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu N) S)
      atTop (nhds (W S))) :
    ∀ᵐ x ∂W.variation, x (Sum.inl ⟨0, by omega⟩) = 0 := by
  apply referencePlanar_setwise_support _ W
    {x | x (Sum.inl ⟨0, by omega⟩) = 0}
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const) _ hl
  intro N
  apply referenceTorus_sumCoefficients_ae
  intro n
  exact referencePlanar_widthCoefficient_anchor_ae width Fin.elim0 α 0 N _

/-- The converted frame endpoint is pinned whenever its retained sectors have
finite variation and are setwise limits of the cutoff series. -/
theorem referencePlanar_widthFrame_converted_support
    (width : ℝ) (g : ℂ)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hu : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (hfin : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) α, IsFiniteMeasure (W f α).variation)
    (hl : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
      MeasurableSet S → Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
            width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu f hf α N) S)
        atTop (nhds (W f α S))) :
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure W n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure W n α).variation, x 0 = 0) := by
  intro n α
  classical
  unfold referenceTorus_uvLimitMarkMeasure
  split_ifs with he
  · have hf : 2 ≤ n+2 ∧ Even (n+2) := ⟨by omega, he⟩
    haveI := hfin (n+2) hf (referenceTorus_jetToLabel ∘ α)
    constructor
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    · apply ae_mono VectorMeasure.variation_map_le
      change ∀ᵐ x ∂((W (n+2) (referenceTorus_jetToLabel ∘ α)).variation.map
        (referenceTorus_dropSources (n+2))), x 0 = 0
      rw [ae_map_iff (referenceTorus_dropSources_measurable _).aemeasurable
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
      exact referencePlanar_widthFrame_setwise_anchor width (n+2) hf _ g
        (hu (n+2) hf _) (W (n+2) _) (hl (n+2) hf _)
  · rw [VectorMeasure.variation_zero]
    exact ⟨inferInstance, ae_zero.symm ▸ Filter.eventually_bot⟩

/-- The frame fields of the adapted identification bundle supply converted
root support once finite variation of its retained sectors is established. -/
theorem AdaptedIdentificationInputs.converted_frame_support
    [JetSamplingKernel]
    {D : InfraredShellData} {p : Fin 2 → ℝ × ℝ} {C : JetFlowConstants}
    {s Δ : ℝ} {A : AdaptedInfraredCutoffData} {c : Bool → ℂ} {g : ℂ}
    {ν W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ} {budget : ℝ}
    (h : AdaptedIdentificationInputs D p C s Δ A c g ν W budget)
    (hfin : ∀ (f : ℕ), 2 ≤ f ∧ Even f → ∀ α, IsFiniteMeasure (W f α).variation) :
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure W n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure W n α).variation, x 0 = 0) :=
  referencePlanar_widthFrame_converted_support (s / Real.sqrt Δ)
    (g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true)) W h.frame_summable hfin h.frame_limit

end TiltedIsing.Impl.RG
