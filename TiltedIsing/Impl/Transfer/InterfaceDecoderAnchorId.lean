-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderLimitClauses

/-! # Identification of the decoder's anchor with the horizontal face of the reference

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]: the column of `I` over a physical column
is read from the third-stage defect of the geometric group that contains the reference face over the
column) and Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`] (translation covariance of the
decoding: the horizontal face over the physical column `v` is at the diagonal site
`(v₁ - φ(v), v₂ - φ(v))`).

For a plane matching `M` whose matching surface is a graph, the witness of a horizontal face over the column
`v` read by the decoder (`InterfaceDecAnchorWitness`) is unique and equals
`columnHeight (matchingSurface M) (v + (1,1)) - 1`, the Palm reference height `physicalPalmReferenceHeight`
(`interfaceDecAnchorParam_eq_of_graph`).  Hence, for the actual joint limit, almost surely the anchor site
of the decoder is `interfaceColumnAnchorSite (columnHeight (decode x).reference) v` and the orientation there
is `2` (the first conjunct of `InterfaceDecoderTranslationCovariant`,
`interfaceDecoderAnchorOrientation_of_limit`).

Source: `lem:physical-reconstruction` the proof of Lemma 6.15 [`lem:physical-reconstruction`] and the proof of Theorem 6.3 [`thm:interface-gff-complete`]
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  Lean: `interfaceDecAnchorWitness_unique_of_graph`, `interfaceDecAnchorParam_eq_of_graph`
(deterministic: a plane matching with graph matching surface, every column `v`), and
`interfaceDecoderAnchorOrientation_of_limit` (the almost sure statement for the actual joint limit, same
premises as `interfaceDecoderReferenceSurface_of_limit`).  Only the FIRST conjunct of the covariance clause
is proved here; the equivariance `decode (shift w x) = interfacePhysicalHistoryShift v (decode x)` is not.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- **The horizontal-face witness over a column is unique** for a plane matching with graph surface. -/
theorem interfaceDecAnchorWitness_unique_of_graph (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (v : ℤ × ℤ) (k : ℤ)
    (hk : InterfaceDecAnchorWitness (fun x => M.val (blackVertex x)) v k) :
    k = TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1 := by
  obtain ⟨h1, h2⟩ := hk
  rw [interfaceDecHeight_blackOrientationField] at h2
  obtain ⟨z, hz⟩ := physicalHorizontalAnchor_surjective M hgraph (v - (k, k)) h1
  have hmh := physicalHorizontalAnchor_matchingHeight M hgraph z
  rw [hz, h2] at hmh
  have hc : TiltedIsing.columnHeight (matchingSurface M) z = k + 1 := by omega
  have hz1 := congrArg Prod.fst hz
  have hz2 := congrArg Prod.snd hz
  simp only [physicalHorizontalAnchor, hc, Prod.fst_sub, Prod.snd_sub] at hz1 hz2
  have hzv : z = v + (1, 1) := by
    ext
    · simp only [Prod.fst_add]; omega
    · simp only [Prod.snd_add]; omega
  rw [hzv] at hc
  omega

/-- **The anchor parameter of the decoder is the Palm reference height** for a plane matching with graph
surface. -/
theorem interfaceDecAnchorParam_eq_of_graph (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (v : ℤ × ℤ) :
    interfaceDecAnchorParam (fun x => M.val (blackVertex x)) v =
      TiltedIsing.columnHeight (matchingSurface M) (v + (1, 1)) - 1 := by
  obtain ⟨k, hk⟩ := interfaceDecAnchorWitness_exists_of_graph M hgraph v
  have hw : ∃ n : ℕ, InterfaceDecAnchorWitness (fun x => M.val (blackVertex x)) v
      (Equiv.intEquivNat.symm n) := ⟨Equiv.intEquivNat k, by simpa using hk⟩
  unfold interfaceDecAnchorParam
  rw [dif_pos hw]
  exact interfaceDecAnchorWitness_unique_of_graph M hgraph v _ (Nat.find_spec hw)

/-- **The first conjunct of translation covariance, and the anchor identification, almost surely**: for a
measure with valid base field, stationary and mixing, with positive orientation densities, almost surely
the anchor parameter of every column is the column height of the decoded reference and the orientation at
the anchor site is `2`. -/
theorem interfaceDecoderAnchor_ae (μ : ProbabilityMeasure InterfaceJointLimitConfiguration)
    (hvalid : ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), InterfaceBaseValid c.2)
    (hstat : InterfaceJointStationaryMixing μ)
    (hpos : ∀ i : Fin 3,
      0 < (μ : Measure InterfaceJointLimitConfiguration).real (interfaceBaseEvent 0 i)) :
    ∀ᵐ c ∂(μ : Measure InterfaceJointLimitConfiguration), ∀ v : ℤ × ℤ,
      interfaceDecAnchorParam c.2 v = TiltedIsing.columnHeight (interfaceDecode c).reference v ∧
        c.2 (interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceDecode c).reference) v) = 2 := by
  filter_upwards [hvalid, interfaceBase_proper_ae μ hvalid hstat hpos,
    interfaceDecoderReference_ae μ hvalid hstat hpos] with c hc hp hr v
  obtain ⟨M, hM1, hM2, -⟩ := hr
  have hMM : M = interfaceInv c.2 := by
    rw [← hM1]
    exact (interfaceInv_field M).symm
  subst hMM
  have e : (fun y => (interfaceInv c.2).val (blackVertex y)) = c.2 :=
    interfaceBlackOrientationField_interfaceInv hc
  have hcol : TiltedIsing.columnHeight (interfaceDecode c).reference v =
      TiltedIsing.columnHeight (matchingSurface (interfaceInv c.2)) (v + (1, 1)) - 1 := hM2 v
  refine ⟨?_, ?_⟩
  · have h := interfaceDecAnchorParam_eq_of_graph (interfaceInv c.2) hp.1 v
    rw [e] at h
    rw [h, hcol]
  · have hor := physicalHorizontalAnchor_orientation (interfaceInv c.2) hp.1 (v + (1, 1))
    have hsite : interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceDecode c).reference) v =
        physicalHorizontalAnchor (interfaceInv c.2) (v + (1, 1)) := by
      unfold interfaceColumnAnchorSite physicalHorizontalAnchor
      rw [hcol]
      ext <;> simp <;> ring
    rw [hsite]
    have := congrFun e (physicalHorizontalAnchor (interfaceInv c.2) (v + (1, 1)))
    rw [← this]
    exact hor

/-- **The first conjunct of `InterfaceDecoderTranslationCovariant` for the actual joint limit**
(`PROVEN`; the equivariance conjunct is not proved here). -/
theorem interfaceDecoderAnchorOrientation_of_limit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
      ∀ Θ : ℕ+ → ℕ+ × ℕ+, TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ μJ : ProbabilityMeasure InterfaceJointLimitConfiguration,
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (μJ : Measure InterfaceJointLimitConfiguration) →
        InterfaceJointStationaryMixing μJ →
        ∀ᵐ x ∂((μJ : Measure InterfaceJointLimitConfiguration)[|interfaceJointHorizontalFace]),
          ∀ v : ℤ × ℤ,
            x.2 (interfaceColumnAnchorSite
              (TiltedIsing.columnHeight (interfaceDecode x).reference) v) = 2 := by
  obtain ⟨β₀, h⟩ := interfaceLimit_base_hypotheses U
  refine ⟨β₀, fun β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv hstat => ?_⟩
  obtain ⟨hvalid, hpos⟩ := h β hβ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ μJ hconv
  have hae := interfaceDecoderAnchor_ae μJ hvalid hstat hpos
  have hc := ProbabilityTheory.cond_absolutelyContinuous
    (μ := (μJ : Measure InterfaceJointLimitConfiguration)) (s := interfaceJointHorizontalFace) hae
  filter_upwards [hc] with x hx v
  exact (hx v).2

end

end TiltedIsing.Impl.Transfer

end
