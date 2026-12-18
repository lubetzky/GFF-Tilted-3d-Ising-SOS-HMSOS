-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderLocalLimit
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionTransportSlopes

/-! # The reference-surface and rooting clauses of the decoder for the actual joint limit

Lemma 6.15 [`lem:physical-reconstruction`], §6.1 [`sec:quantitative-coordinate-change`]
(Proposition 6.6 [`prop:physical-height-transfer`]: the reference surface rooted by the horizontal face) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].

For a local limit `μJ` of the actual joint laws that is stationary and mixing, almost every base field
`x.2` is the black orientation field of a plane matching `M = interfaceInv x.2` whose matching surface is a
graph with fiber ends (`interfaceBase_graph_ae`, the proper-lift theorem).  The decoded reference is the
matching surface translated by `(1,1,1)` (`interfaceDecRef_blackOrientationField`), whose column heights are
the Palm reference heights `physicalPalmReferenceHeight M` (`columnHeight_translate_one`), and under the
horizontal face `x.2 0 = 2` the Palm reference height at the origin is `0` (rooting `φ(0) = 0`).

* `columnHeight_translate_one`: the column height of a field with ends translated by `(1,1,1)`.
* `interfaceDecoderReferenceSurface_of_limit`: the clause `InterfaceDecoderReferenceSurface`.
* `interfaceDecoderRooted_of_limit`: almost surely under the conditioned law the decoded history is rooted.

Source: Lemma 6.15 [`lem:physical-reconstruction`], Proposition 6.6 [`prop:physical-height-transfer`]
§6.1 [`sec:quantitative-coordinate-change`].  Lean: `interfaceDecoderReferenceSurface_of_limit` and `interfaceDecoderRooted_of_limit`:
for every perturbation `U` there is `β₀` such that for `β ≥ β₀`, slopes `θ₁, θ₂ > 0`, every admissible
winding sequence and every stationary mixing local limit `μJ` of the actual joint laws, the clause holds.
Premises: local convergence and stationary mixing of `μJ`.  Constants: `β₀` depends on `U` only.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- The column height of a field with fiber ends, translated by `(1,1,1)`. -/
theorem columnHeight_translate_one (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ) (v : ℤ × ℤ) :
    TiltedIsing.columnHeight (fun c => σ (c + (1, 1, 1))) v =
      TiltedIsing.columnHeight σ (v + (1, 1)) - 1 := by
  rw [← charge_column_eq_columnHeight _ v, ← charge_column_eq_columnHeight σ (v + (1, 1))]
  have he := charge_shift (fiber 2 σ ((v + (1, 1)).1, (v + (1, 1)).2, 0)) (hσ _) (-1)
  have e : fiber 2 (fun c => σ (c + (1, 1, 1))) (v.1, v.2, 0) =
      fun z => (fiber 2 σ ((v + (1, 1)).1, (v + (1, 1)).2, 0)) (z - -1) := by
    funext z
    simp [fiber, setCubeCoord]
  rw [e, he]
  ring

/-- **The proper-lift conclusions for the matching of the base field**: almost surely the matching surface
is a graph with fiber ends in every direction. -/
theorem interfaceBase_proper_ae (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration),
      IsGraphConfiguration (matchingSurface (interfaceInv c.2)) ∧
        ∀ i : Fin 3, HasFiberEnds i (matchingSurface (interfaceInv c.2)) := by
  have h := positive_density_proper_lift_unconditional (interfaceLozengeLaw μ hvalid hstat hpos)
  have h2 : ∀ᵐ M ∂(interfaceBaseMatchingLaw (μ : Measure InterfaceJointLimitConfiguration)),
      IsGraphConfiguration (matchingSurface M) ∧ ∀ i : Fin 3, HasFiberEnds i (matchingSurface M) := by
    filter_upwards [h] with M hM
    exact ⟨hM.2.1.2.2.1, hM.2.1.1⟩
  exact ae_of_ae_map measurable_interfaceInvConfig.aemeasurable h2

/-- **Reference surface and rooting, almost surely, for a measure with valid base field and positive
densities**: the base field is the black orientation field of a plane matching, the decoded reference has
the Palm reference heights, and (on the horizontal face) the origin column height is `0`. -/
theorem interfaceDecoderReference_ae (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration),
      ∃ M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching, interfaceBlackOrientationField M = c.2 ∧
        (∀ v : ℤ × ℤ, TiltedIsing.columnHeight (interfaceDecode c).reference v =
          physicalPalmReferenceHeight M v) ∧
        (c.2 0 = 2 → TiltedIsing.columnHeight (interfaceDecode c).reference (0, 0) = 0) := by
  filter_upwards [hvalid, interfaceBase_proper_ae μ hvalid hstat hpos] with c hc hp
  refine ⟨interfaceInv c.2, interfaceBlackOrientationField_interfaceInv hc, ?_, ?_⟩
  · intro v
    have href : (interfaceDecode c).reference =
        fun x => matchingSurface (interfaceInv c.2) (x + (1, 1, 1)) := by
      funext x
      have e : (fun y => (interfaceInv c.2).val (blackVertex y)) = c.2 :=
        interfaceBlackOrientationField_interfaceInv hc
      have h := interfaceDecRef_blackOrientationField (interfaceInv c.2) x
      rw [e] at h
      exact h
    rw [href, columnHeight_translate_one _ (hp.2 2) v]
    rfl
  · intro h2
    have hroot : (interfaceInv c.2).val (blackVertex 0) = 2 := by
      have := congrFun (interfaceBlackOrientationField_interfaceInv hc) 0
      exact this.trans h2
    have href : (interfaceDecode c).reference =
        fun x => matchingSurface (interfaceInv c.2) (x + (1, 1, 1)) := by
      funext x
      have e : (fun y => (interfaceInv c.2).val (blackVertex y)) = c.2 :=
        interfaceBlackOrientationField_interfaceInv hc
      have h := interfaceDecRef_blackOrientationField (interfaceInv c.2) x
      rw [e] at h
      exact h
    rw [href, columnHeight_translate_one _ (hp.2 2) (0, 0)]
    have := physicalPalmReferenceHeight_zero (interfaceInv c.2) hp.1 hroot
    exact this

/-- **The clause `InterfaceDecoderReferenceSurface` and the rooting `φ(0) = 0` for the actual joint limit**
(`PROVEN`): for every perturbation `U` there is `β₀` such that, for `β ≥ β₀`, slopes `θ₁, θ₂ > 0`, every
admissible winding sequence and every stationary mixing local limit `μJ` of the actual joint laws, the
decoded reference of almost every configuration is the Palm reference surface of the plane matching of the
base field, and is rooted under the horizontal-face conditioning. -/
theorem interfaceDecoderReferenceSurface_of_limit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (μJ : Measure InterfaceJointLimitConfiguration) →
        InterfaceJointStationaryMixing μJ →
        InterfaceDecoderReferenceSurface μJ interfaceDecode ∧
          ∀ᵐ x ∂((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
            InterfacePhysicalHistoryRooted (interfaceDecode x) := by
  obtain ⟨β₀, h⟩ := interfaceLimit_base_hypotheses U
  refine ⟨β₀, fun β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hstat => ?_⟩
  obtain ⟨hvalid, hpos⟩ := h β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
  have hae := interfaceDecoderReference_ae μJ hvalid hstat hpos
  have hcond : ∀ᵐ x ∂((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
      (∃ M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching, interfaceBlackOrientationField M = x.2 ∧
        (∀ v : ℤ × ℤ, TiltedIsing.columnHeight (interfaceDecode x).reference v =
          physicalPalmReferenceHeight M v) ∧
        (x.2 0 = 2 → TiltedIsing.columnHeight (interfaceDecode x).reference (0, 0) = 0)) ∧
      x ∈ interfaceJointHorizontalFace := by
    refine (ProbabilityTheory.ae_cond_mem measurableSet_interfaceJointHorizontalFace).and ?_ |>.mono
      fun x hx => ⟨hx.2, hx.1⟩
    exact ProbabilityTheory.cond_absolutelyContinuous hae
  refine ⟨?_, ?_⟩
  · filter_upwards [hcond] with x hx
    obtain ⟨M, hM1, hM2, -⟩ := hx.1
    exact ⟨M, hM1, hM2⟩
  · filter_upwards [hcond] with x hx
    obtain ⟨M, -, -, hM3⟩ := hx.1
    exact hM3 hx.2

end

end TiltedIsing.Impl.Transfer

end
