-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularLift
public import TiltedIsing.Impl.RG.BulkFirstStepCoefficientTranslation
public import TiltedIsing.Impl.RG.FirstTreesAdmissiblePatternSeries
import TiltedIsing.Impl.RG.BulkFirstStepRates
import all TiltedIsing.Impl.RG.TorusFirstStepImagePatternFibre

/-! # Anchoring the regular ultraviolet inputs for the pattern count -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter
open scoped Classical ENNReal

/-- At a given physical root, shift the canonical lift of every small
torus input by a period to place a vertex over that root at the specified
planar vertex. This reindexing is injective. It preserves pattern size
and the actual split coefficients, so a bound on the active fat
envelope can use the planar rooted count after shifting (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_rootedLift_injective
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (x : HexVertex) :
    let G := rgPeriodLattice T.basis
    let Rooted := {P : TorusFirstTreesSmallPattern A T // quotientHex G x ∈ rgTorusPatternSupport P.val}
    let p (P : Rooted) := A.planarLift T hT P.val.val P.val.property
    ∃ f : Rooted → RGPlanarPattern, Function.Injective f ∧
      ∀ P : Rooted, x ∈ rgPlanarPatternSupportFinset (f P) ∧
        rgPlanarPatternSize (f P) = rgTorusPatternSize P.val.val ∧
        ∃ γ : G, f P = firstBulkTranslatePattern γ.val (p P) := by
  intro G Rooted p
  let Γ := torusFirstStepModePeriodLattice T
  let mode (v : QuotientHexVertex G) : QuotientHexVertex Γ :=
    (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
  have hmode : Function.Injective mode := by
    intro v w he
    exact Prod.ext (neg_injective ((torusFirstStepModeQuotientEquiv T).injective (congrArg Prod.fst he)))
      (congrArg (fun u : QuotientHexVertex Γ => u.2) he)
  have hpos (P : Rooted) :
      ∃ v ∈ rgPlanarPatternSupportFinset (p P), quotientHex G v = quotientHex G x := by
    have hp := lastMode_movingVacuum_projectedSupport T (p P)
      (torusFirstTrees_canonicalLift_injective A T hT P.val)
    dsimp only at hp
    rw [torusFirstTrees_project_canonicalLift A T hT P.val] at hp
    have hm : mode (quotientHex G x) ∈ (rgTorusPatternSupport P.val.val).image mode :=
      Finset.mem_image_of_mem _ P.property
    rw [← hp] at hm
    obtain ⟨v', hv', hq⟩ := Finset.mem_image.mp hm
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    refine ⟨v, hv, hmode ?_⟩
    rw [← hq]
    apply Prod.ext
    · change torusFirstStepModeQuotientEquiv T (-(v.1 : HexCoord ⧸ G)) =
        ((firstTreePatchVertexEquiv v).1 : HexCoord ⧸ Γ)
      rw [← QuotientAddGroup.mk_neg, torusFirstStepModeQuotientEquiv_mk]
      rfl
    · rfl
  choose v hv hvq using hpos
  let shift (P : Rooted) : G :=
    ⟨x.1 - (v P).1, ((quotientHex_eq_iff G x (v P)).mp (hvq P).symm).1⟩
  let f (P : Rooted) := firstBulkTranslatePattern (shift P).val (p P)
  have htranslate (P : Rooted) : rgPlanarPatternEdges (f P) =
      (rgPlanarPatternEdges (p P)).image (rgTranslatePlanarEdge (shift P).val) :=
    firstBulkTranslatePattern_edges (shift P).val (p P)
  have he (P : Rooted) :
      (rgPlanarPatternEdges (f P)).image (rgPlanarEdgeOrbit T) = P.val.val.val := by
    rw [htranslate P, Finset.image_image, ← torusFirstTrees_canonicalLift_edges A T hT P.val]
    apply Finset.image_congr
    intro e he
    exact periodTranslate_edgeProjection T (shift P) e
      ((p P).blackFirst e ((p P).2.1.mem_toFinset.mp he))
  refine ⟨f, ?_, ?_⟩
  · intro P Q h
    exact Subtype.ext (Subtype.ext (Subtype.ext ((he P).symm.trans
      ((congrArg (fun R => (rgPlanarPatternEdges R).image (rgPlanarEdgeOrbit T)) h).trans (he Q)))))
  · intro P
    have hend : translateHex (shift P).val (v P) = x := by
      apply Prod.ext
      · change (v P).1 + (x.1 - (v P).1) = x.1
        abel
      · exact ((quotientHex_eq_iff G (v P) x).mp (hvq P)).2
    have hroot : x ∈ rgPlanarPatternSupportFinset (f P) := by
      rw [firstBulkPlanarSupport_translate (p P) (f P) (shift P).val
        (firstBulkTranslatePattern_set (shift P).val (p P))]
      exact Finset.mem_image.mpr ⟨v P, hv P, hend⟩
    refine ⟨hroot, ?_, shift P, rfl⟩
    rw [← rgPlanarPatternEdges_card (f P), htranslate P,
      Finset.card_image_of_injective _ (firstBulkTranslatePlanarEdge_injective _), rgPlanarPatternEdges_card]
    exact (A.planarLift_size T hT P.val.val P.val.property).symm

/-- The fat part of the regular comparison uses only labels with
nonzero signed fat coefficient. This condition is invariant under the
root-dependent period shift of the planar lift. -/
@[expose] noncomputable def lastMode_movingVacuumActiveActivity
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (K pressure : ℝ)
    (P : RGPlanarPattern) : ℝ≥0∞ :=
  firstTreeThinPatternActivity A β K P +
    if Q.planarFatPart P = 0 then 0
      else ENNReal.ofReal (Real.exp ((-pressure / 2) * (rgPlanarPatternSize P : ℝ)))

/-- The regular torus inputs have the same anchored temperature rate
as the planar size activities. The proof translates each representative
through its actual quotient root and counts the resulting distinct planar
patterns (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularRootedActivity_rate
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (K pressure : ℝ) (hp : 0 < pressure) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori) (x : HexVertex),
    let G := rgPeriodLattice T.basis
    let Rooted := {P : TorusFirstTreesSmallPattern A T // quotientHex G x ∈ rgTorusPatternSupport P.val}
    let p (P : Rooted) := A.planarLift T hT P.val.val P.val.property
    (∑' P : Rooted, lastMode_movingVacuumActiveActivity Q K pressure (p P) *
      ENNReal.ofReal (Real.exp ((pressure / 16) * (2 * (rgTorusPatternSize P.val.val : ℝ))))) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, hcount⟩ := firstTreeInputSupportActivity_rate A K pressure hp
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hcount] with β hcount
  intro hβ ξ hξ Q T hT x G Rooted p
  obtain ⟨f, hf, hroot⟩ := lastMode_movingVacuum_rootedLift_injective A hT x
  let weight P := TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure / 16))
    (rgPlanarPatternSupportFinset P)
  let term (P : RGPlanarPattern) := if x ∈ rgPlanarPatternSupportFinset P then
    firstTreeInputPatternActivity A β K ξ pressure P * weight P else 0
  have hplanar : (∑' P, term P) ≤ ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
    have h := hcount hβ ξ hξ x
    rw [← firstTreeInputPatternActivity_pushforward A β K ξ pressure,
      firstTreeSupportActivity_rooted_sum] at h
    convert h using 1
    apply tsum_congr
    intro P
    by_cases hx : x ∈ rgPlanarPatternSupportFinset P <;>
      simp only [term, weight, hx, ite_true, ite_false]
  refine ((ENNReal.tsum_le_tsum fun P => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective hf term)).trans hplanar
  obtain ⟨hx, hsize, γ, hγ⟩ := hroot P
  have hpSize : rgPlanarPatternSize (p P) = rgPlanarPatternSize (f P) :=
    (A.planarLift_size T hT P.val.val P.val.property).symm.trans hsize.symm
  have hweight : weight (f P) =
      ENNReal.ofReal (Real.exp ((pressure / 16) * (2 * (rgTorusPatternSize P.val.val : ℝ)))) := by
    unfold weight
    rw [firstTreeExpWeight_ofReal _ (by positivity), rgPlanarPatternSupportFinset_card, hsize]
    push_cast
    rfl
  rw [show term (f P) = firstTreeInputPatternActivity A β K ξ pressure (f P) * weight (f P)
    from ite_eq_left hx, hweight]
  apply mul_le_mul_of_nonneg_right _ bot_le
  unfold lastMode_movingVacuumActiveActivity firstTreeInputPatternActivity
  have ht : firstTreeThinPatternActivity A β K (p P) = firstTreeThinPatternActivity A β K (f P) := by
    unfold firstTreeThinPatternActivity
    rw [hpSize]
  rw [ht]
  apply add_le_add_right
  by_cases hz : Q.planarFatPart (p P) = 0
  · rw [ite_eq_left hz]
    exact bot_le
  · have hrelated : rgPlanarTranslationRelated (p P) (f P) := by
      refine ⟨γ.val, ?_⟩
      rw [hγ]
      exact firstBulkTranslatePattern_set _ _
    have hne : Q.planarFatPart (f P) ≠ 0 := by
      rw [← (firstBulkPlanarSplit_eq_of_translation Q (p P) (f P) hrelated).2]
      exact hz
    rw [ite_eq_right hz, hpSize, firstTreeFatPatternActivity, ite_eq_left (Q.planar_fat_support _ hne)]

end TiltedIsing.Impl.Transfer
