-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceBaseLozengeLaw
public import TiltedIsing.Impl.Transfer.InterfaceDecoderLocalInterface
public import TiltedIsing.Impl.Transfer.InterfaceDecoderMeasurable

/-! # Local determination of the decoder for the actual joint limit

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]; cf. "By `lem:positive-density-proper-lift`, finitely many physical reference faces are found in an almost surely finite diagonal patch" in the proof of `lem:physical-reconstruction`) and Lemma 6.15 [`lem:physical-reconstruction`].  The deterministic local determination of the decoder
(`interfaceDecoderLocalDetermination_of_witness`) needed one probabilistic input, the almost sure
existence of a horizontal-face witness over every column.  This file derives it for every local limit `μJ`
of the actual joint laws that is stationary and mixing, at an admissible winding sequence with positive
slopes, with no further hypothesis:

* the base field of `μJ` is almost surely valid (`interfaceBaseValid_ae_of_convergesLocally`);
* the three orientation densities of `μJ` are positive (`interfaceBaseDensity_limit`: the contract gap);
* hence the base marginal is a stationary ergodic lozenge law (`interfaceLozengeLaw`), and by the proper-lift
  theorem the matching surface is almost surely a graph (`interfaceBase_graph_ae`);
* for a graph, every column has a horizontal face (`interfaceDecAnchorWitness_exists_of_graph`).

Source: the proof of Theorem 6.3 [`thm:interface-gff-complete`] §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], Lemma 6.15 [`lem:physical-reconstruction`].
Lean: `interfaceDecoderLocalDetermination_of_limit`: for every perturbation `U` there is `β₀` such that for
`β ≥ β₀`, slopes `θ₁, θ₂ > 0`, every admissible winding sequence `Θ` and every local limit `μJ` of
`interfaceJointLaw U β θ₁ θ₂ Θ n` which is stationary and mixing, `InterfaceDecoderLocalDetermination μJ
interfaceDecode` holds.  Premises: local convergence and stationary mixing (premises of the decoding
contract).  Constants: `β₀` depends on `U` only.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- **Almost sure existence of a horizontal-face witness over every column**, for a probability measure
on the joint carrier with almost surely valid base field, stationary and mixing, with positive orientation
densities. -/
theorem interfaceDecAnchorWitness_ae (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration),
      ∀ v : ℤ × ℤ, ∃ k : ℤ, InterfaceDecAnchorWitness c.2 v k := by
  filter_upwards [hvalid, interfaceBase_graph_ae μ hvalid hstat hpos] with c hc hg v
  have h := interfaceDecAnchorWitness_exists_of_graph (interfaceInv c.2) hg v
  have e : (fun x => (interfaceInv c.2).val (blackVertex x)) = c.2 :=
    interfaceBlackOrientationField_interfaceInv hc
  rw [e] at h
  exact h

/-- The same almost sure statement under the horizontal-face-conditioned law. -/
theorem interfaceDecAnchorWitness_ae_cond (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    ∀ᵐ c ∂((μ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
      ∀ v : ℤ × ℤ, ∃ k : ℤ, InterfaceDecAnchorWitness c.2 v k :=
  ProbabilityTheory.cond_absolutelyContinuous (interfaceDecAnchorWitness_ae μ hvalid hstat hpos)

/-- **The hypotheses of the base-field analysis hold for a local limit of the actual joint laws**: a local
limit `μJ` of `interfaceJointLaw U β θ₁ θ₂ Θ n` has almost surely valid base field and positive orientation
densities. -/
theorem interfaceLimit_base_hypotheses {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (μJ : Measure InterfaceJointLimitConfiguration) →
        (∀ᵐ c ∂(μJ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2) ∧
          ∀ i : Fin 3,
            0 < (μJ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i) := by
  obtain ⟨β₁, h₁⟩ := interfaceJointLaw_not_valid_null U
  obtain ⟨β₂, h₂⟩ := interfaceBaseDensity_limit U
  refine ⟨max β₁ β₂, fun β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv => ⟨?_, fun i => ?_⟩⟩
  · refine interfaceBaseValid_ae_of_convergesLocally hconv ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ+)] with n hn
    exact h₁ β ((le_max_left _ _).trans hβ) θ₁ θ₂ Θ n (by exact_mod_cast hn)
  · rw [h₂ β ((le_max_right _ _).trans hβ) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv i]
    exact physicalFaceDensities_pos hθ₁ hθ₂ i

/-- **The clause `InterfaceDecoderLocalDetermination` for the actual joint limit** (the premise `hw` of
`interfaceDecoderLocalDetermination_of_witness`, discharged): `PROVEN`. -/
theorem interfaceDecoderLocalDetermination_of_limit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (μJ : Measure InterfaceJointLimitConfiguration) →
        InterfaceJointStationaryMixing μJ →
        InterfaceDecoderLocalDetermination μJ interfaceDecode := by
  obtain ⟨β₀, h⟩ := interfaceLimit_base_hypotheses U
  refine ⟨β₀, fun β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hstat => ?_⟩
  obtain ⟨hvalid, hpos⟩ := h β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
  exact interfaceDecoderLocalDetermination_of_witness μJ
    (interfaceDecAnchorWitness_ae_cond μJ hvalid hstat hpos)

end

end TiltedIsing.Impl.Transfer

end
