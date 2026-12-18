-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHoneycombProfile
public import TiltedIsing.Impl.RG.ReferencePlanarSubgroupPeriodization
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedMarkIdentification
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCommonMarks
import Mathlib.Tactic

/-! # Adapted reference marks: conditional interface

The marks have width `s / √Δ`. The finite-band identification is
`referencePlanar_adaptedCoefficient_transport`; passing to the endpoint and
obtaining the common-constants bound remain separate obligations below.
The physical endpoint supplied here must be identified with the limit of the
actual adapted coefficient series; the structure does not assert that result.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The sampled and trimmed mark associated with a physical adapted
endpoint family, expressed in the unit-frame coordinates. -/
@[expose] noncomputable def referencePlanar_physicalAdaptedMark
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : JetKernel p :=
  referencePlanar_initialMark D p
    (shellInverseFourierInterpolation (renormalizedExternalCutoff D 0))
    (referencePlanar_endpointMarks ν)

/-- Open analytic inputs for the physical endpoint. The first field is the
UV series passage, including the explicit coupling and external-leg factors;
the second is the remaining weighted bound at the chosen flow constants.
The width-family endpoint `W` is evaluated at the rescaled coupling. -/
structure AdaptedIdentificationInputs
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants)
    (s Δ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (ν W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (budget : ℝ) : Prop where
  scale_pos : 0 < s
  determinant_pos : 0 < Δ
  chiral_ne : ∀ ω, c ω ≠ 0
  physical_summable : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
    (∑' n, (g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
      s Δ 0 N Fin.elim0 α (Sum.inl ⟨0, by omega⟩) A c).variation Set.univ) ≠ ⊤
  physical_limit : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
      S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^(n+1) • referencePlanar_adaptedCoefficient (r := n+1)
          s Δ 0 N Fin.elim0 α (Sum.inl ⟨0, by omega⟩) A c)
        (physical_summable f hf α N) S) Filter.atTop (nhds (ν f α S))
  frame_summable : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
    (∑' n, (((g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
      (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
      (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation Set.univ) ≠ ⊤
  frame_limit : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
      S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => (g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
          (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
          (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
        (frame_summable f hf α N) S) Filter.atTop (nhds (W f α S))
  weighted_bound : (referencePlanar_physicalAdaptedMark D p ν).normAt
    C.κ C.ρ (infraredScale D 0) ≤ ENNReal.ofReal budget

/-- Sampling and trimming preserve an established endpoint identity. -/
theorem referencePlanar_adaptedMarkIdentification_of_inputs
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants)
    (s Δ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (ν W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (budget : ℝ)
    (h : AdaptedIdentificationInputs D p C s Δ A c g ν W budget) :
    referencePlanar_physicalAdaptedMark D p ν =
      referencePlanar_physicalAdaptedMark D p (fun f α =>
        (((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
          (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • W f α) := by
  unfold referencePlanar_physicalAdaptedMark
  congr 1
  apply referencePlanar_endpointMarks_eq_of_retained
  intro f hf he α
  exact referencePlanar_adaptedSeries_endpointIdentification_of_limits
    s Δ h.scale_pos h.determinant_pos α (Sum.inl ⟨0, by omega⟩) A c h.chiral_ne g
    (h.physical_summable f ⟨by omega, he⟩ α)
    (fun N => referencePlanar_adaptedSeries_transported_summable_of_physical
      s Δ h.scale_pos h.determinant_pos α (Sum.inl ⟨0, by omega⟩) A c h.chiral_ne g N
      (h.physical_summable f ⟨by omega, he⟩ α N))
    (h.frame_summable f ⟨by omega, he⟩ α) (ν f α) (W f α)
    (h.physical_limit f ⟨by omega, he⟩ α) (h.frame_limit f ⟨by omega, he⟩ α)

/-- Trimming makes every sampled adapted endpoint irrelevant, independently
of the endpoint identification and its convergence proof. -/
theorem referencePlanar_physicalAdaptedMark_isIrrelevant
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (referencePlanar_physicalAdaptedMark D p ν).IsIrrelevant :=
  referencePlanar_initialMark_isIrrelevant D p _ _

/-- Conditional mark budget at the supplied common flow constants.
The endpoint and weighted bound in `h` still need to be derived from the
physical finite-band series and the width-family estimates. -/
theorem referencePlanar_adapted_f57_of_inputs
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants)
    (s Δ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (ν W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (budget : ℝ)
    (h : AdaptedIdentificationInputs D p C s Δ A c g ν W budget) :
    let V := referencePlanar_physicalAdaptedMark D p ν
    V.IsIrrelevant ∧
    (∑' _ : Unit, V.normAt C.κ C.ρ (infraredScale D 0)) ≤ ENNReal.ofReal budget ∧
    ∃ hV : V.FiniteAt C.κ C.ρ (infraredScale D 0),
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (χ : AddChar Γ ℂ) (hχ : ∀ x, ‖χ x‖ = 1),
      ∃ (ω : AddChar (ℤ × ℤ) ℂ) (hω : ∀ x, ‖ω x‖ = 1),
      (∀ x : Γ, ω x = χ x) ∧
      ENNReal.ofReal ‖referencePlanar_periodize V Γ ω hω C.κ C.ρ
        (infraredScale D 0) C.κ_pos.le (by linarith [C.rho_ge_one])
        (div_pos D.dStar.property (by positivity)) hV‖ ≤ ENNReal.ofReal budget := by
  intro V
  have hb : V.normAt C.κ C.ρ (infraredScale D 0) ≤ ENNReal.ofReal budget := h.weighted_bound
  have hV : V.FiniteAt C.κ C.ρ (infraredScale D 0) :=
    hb.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
  refine ⟨referencePlanar_initialMark_isIrrelevant _ _ _ _, ?_, hV, ?_⟩
  · simpa using hb
  intro Γ inst χ hχ
  obtain ⟨ω, hω, he, hn⟩ := referencePlanar_periodize_subgroup_character_norm_le V Γ χ hχ
    C.κ C.ρ _ C.κ_pos.le (by linarith [C.rho_ge_one])
    (div_pos D.dStar.property (by positivity)) hV
  exact ⟨ω, hω, he, hn.trans hb⟩

/-- Absolute convergence is preserved by the fixed scalar produced by the
coupling rescaling, including the case of zero coupling. -/
theorem referencePlanar_adaptedCoupling_summable_of_frame
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (J cm cp g d : ℂ)
    (hf : (∑' n, ((g*J^2*(cm*cp))^n • μ n).variation Set.univ) ≠ ⊤) :
    (∑' n, (g^(n+1) • (J^(2*(n+1)-1) •
      ((cm*cp)^(n+1) • (d • μ n)))).variation Set.univ) ≠ ⊤ := by
  have hle : (∑' n, (g^(n+1) • (J^(2*(n+1)-1) •
      ((cm*cp)^(n+1) • (d • μ n)))).variation Set.univ) ≤
      ‖J*g*(cm*cp)*d‖ₑ * ∑' n, ((g*J^2*(cm*cp))^n • μ n).variation Set.univ := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    have he : g^(n+1) • (J^(2*(n+1)-1) • ((cm*cp)^(n+1) • (d • μ n))) =
        (J*g*(cm*cp)*d) • ((g*J^2*(cm*cp))^n • μ n) := by
      simp only [← smul_assoc]
      congr 1
      simp only [smul_eq_mul]
      rw [referencePlanar_adaptedCoupling_order_factor]
      ring
    rw [he]
    exact referencePlanar_variation_smul_univ_le _ _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (enorm_ne_top : ‖J*g*(cm*cp)*d‖ₑ ≠ ⊤) hf) hle

/-- The physical endpoint and its convergence follow from the transported
series and the width endpoint. The remaining hypotheses are precisely the
frame summability, the frame limit, and the weighted bound. -/
theorem referencePlanar_adaptedInputs_of_frame
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants)
    (s Δ : ℝ) (A : AdaptedInfraredCutoffData) (c : Bool → ℂ) (g : ℂ)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (budget : ℝ)
    (hs : 0 < s) (hΔ : 0 < Δ) (hc : ∀ ω, c ω ≠ 0)
    (hframe : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, (((g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
        (c false * c true))^n) • referencePlanar_widthCoefficient (r := n+1)
        (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation Set.univ) ≠ ⊤)
    (hlimit : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
      MeasurableSet S → Filter.Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => (g * ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)^2 *
            (c false * c true))^n • referencePlanar_widthCoefficient (r := n+1)
            (s / Real.sqrt Δ) Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
          (hframe f hf α N) S) Filter.atTop (nhds (W f α S)))
    (hb : (referencePlanar_physicalAdaptedMark D p (fun f α =>
      (((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
        (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • W f α)).normAt
      C.κ C.ρ (infraredScale D 0) ≤ ENNReal.ofReal budget) :
    AdaptedIdentificationInputs D p C s Δ A c g (fun f α =>
      (((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) * g *
        (c false * c true) * (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • W f α)
      W budget := by
  have ht : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, (g^(n+1) •
        ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap|) ^ (2*(n+1)-1)) •
        (((c false * c true)^(n+1) /
          (∏ i, if (α i).2 then c (α i).1 else 1)) •
        referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
          Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))).variation Set.univ) ≠ ⊤ := by
    intro f hf α N
    have H := referencePlanar_adaptedCoupling_summable_of_frame
      (fun n => referencePlanar_widthCoefficient (r := n+1) (s / Real.sqrt Δ)
        Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
      ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
      (c false) (c true) g (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹
      (hframe f hf α N)
    simpa only [div_eq_mul_inv, ← smul_assoc, Complex.real_smul,
      Complex.ofReal_pow, smul_eq_mul, mul_assoc] using H
  let hp := fun f hf α N => referencePlanar_adaptedSeries_physical_summable_of_transported
    s Δ hs hΔ α (Sum.inl ⟨0, by omega⟩) A c hc g N (ht f hf α N)
  refine ⟨hs, hΔ, hc, hp, ?_, hframe, hlimit, hb⟩
  intro f hf α S hS
  simpa only [VectorMeasure.smul_apply, smul_eq_mul] using
    (referencePlanar_adaptedSeries_tendsto_of_frame_summable s Δ hs hΔ α
      (Sum.inl ⟨0, by omega⟩) A c hc g (hp f hf α) (hframe f hf α) (W f α)
      (hlimit f hf α) S hS)

/-- A degree-dependent external-leg rescaling is paid by enlarging the
fermion fugacity. This is the weighted-variation step needed to transfer the
width-frame endpoint estimate to the adapted endpoint. -/
theorem referencePlanar_adapted_weightedDegree_le
    (κ : ℝ) (a K L : ℝ≥0∞)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (z : ∀ f : ℕ, (Fin f → Bool × Bool) → ℂ)
    (hz : ∀ f α, ‖z f α‖ₑ ≤ K * L^f) :
    (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(z f α • ν f α).variation) ≤
      K * ∑' f, (a*L)^f * ∑ α : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro f
  calc
    _ ≤ a^f * ∑ α : Fin f → Bool × Bool,
        ((K * L^f) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro α hα
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      exact mul_le_mul' (hz f α) le_rfl
    _ = _ := by
      rw [Finset.mul_sum]
      simp only [mul_pow]
      ring_nf
      rw [Finset.mul_sum]

/-- Apply the degree reserve to a known width-frame variation budget. -/
theorem referencePlanar_adapted_weightedDegree_bound_of_frame
    (κ : ℝ) (a K L B : ℝ≥0∞)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (z : ∀ f : ℕ, (Fin f → Bool × Bool) → ℂ)
    (hz : ∀ f α, ‖z f α‖ₑ ≤ K * L^f)
    (hB : (∑' f, (a*L)^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤ B) :
    (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(z f α • ν f α).variation) ≤ K * B :=
  (referencePlanar_adapted_weightedDegree_le κ a K L ν z hz).trans
    (mul_le_mul' le_rfl hB)

end TiltedIsing.Impl.RG
