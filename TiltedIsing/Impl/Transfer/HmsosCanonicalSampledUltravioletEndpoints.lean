-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedHistories
public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
public import TiltedIsing.Impl.RG.TorusFirstTreesCommonIndexLimit
public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarSplit
import TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # Source and coefficient transport on regular sampled ultraviolet inputs -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical

private noncomputable def sampledUVSourceReindex (E : Finset CoefficientRgEdge) :
    E ≃ E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding :=
  Finset.equivMap _ E

private theorem sampledUVSourceReindex_edge (E : Finset CoefficientRgEdge) (e : E) :
    ((sampledUVSourceReindex E e).val : TorusFirstTreesPlanarSourceEdge).val =
      torusFirstStepSourceEdge e.val := by
  rfl

private theorem sampledUVSourceReindex_project (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    torusFirstTreesProjectedSource T _ (A ∘ (sampledUVSourceReindex E).symm) =
      torusFirstStepProjectSources T E A := by
  funext orbit
  unfold torusFirstTreesProjectedSource torusFirstStepProjectSources
  refine (Fintype.sum_equiv (sampledUVSourceReindex E) _ _ ?_).symm
  intro e
  rw [sampledUVSourceReindex_edge, Function.comp_apply, Equiv.symm_apply_apply]

private theorem sampledUV_project_sourceFactor
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (V : Finset HexVertex)
    (hE : ∀ e ∈ E, (torusFirstStepSourceEdge e).1 ∈ V ∧ (torusFirstStepSourceEdge e).2 ∈ V)
    (hV : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (V : Set HexVertex))
    (p : TorusFirstTreesPlanarInput) (hp : p.support ⊆ V) :
    (p.project T (hV.mono hp)).elim
      (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E A))
      (fun e => Complex.exp (torusFirstStepProjectSources T E A e) - 1) =
      p.sourceFactor _ (A ∘ (sampledUVSourceReindex E).symm) := by
  have hsrc (f) (hf : f ∈ E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding) :
      f.val.1 ∈ V ∧ f.val.2 ∈ V := by
    let e := (sampledUVSourceReindex E).symm ⟨f, hf⟩
    have he : (sampledUVSourceReindex E e).val = f :=
      congrArg Subtype.val ((sampledUVSourceReindex E).apply_symm_apply ⟨f, hf⟩)
    rw [← he, sampledUVSourceReindex_edge]
    exact hE e e.property
  simpa only [sampledUVSourceReindex_project] using
    p.project_sourceFactor_eq T _ (A ∘ (sampledUVSourceReindex E).symm) V hp hsrc hV

private theorem sampledUV_project_inputBaseScalar
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (S : Finset (RGTorusEdgeOrbit T)) (p : TorusFirstTreesPlanarInput)
    (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = q.elim Sum.inl (fun e => Sum.inr e.val))
    (hcoef : ∀ P, p = Sum.inl P →
      ∀ hP : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset P : Set HexVertex),
        F.torusCoefficient β ξ T hT (torusFirstTrees_projectPlanarPattern T P hP) =
          F.planarCoefficient β ξ P) :
    torusFirstTreesInputBaseScalar F β ξ hT w y q =
      p.bareCoefficient F β ξ * ∏ e ∈ p.edges, rgPlanarBerezinEdgeCoefficient w y e := by
  cases p with
  | inl P =>
    cases q with
    | inl Q =>
      have hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset P : Set HexVertex) := hi
      have hproj : torusFirstTrees_projectPlanarPattern T P hi' = Q := Sum.inl.inj hq
      have hc := hcoef P rfl hi'
      rw [hproj] at hc
      change rgTorusLabelledCoefficient F β ξ hT w y Q =
        (F.planarCoefficient β ξ P : ℂ) *
          ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e
      unfold rgTorusLabelledCoefficient
      rw [hc, ← hproj, torusFirstStep_projectPlanarPattern_edges T P hi',
        Finset.prod_image (torusFirstStep_planarEdgeOrbit_injOn T P hi')]
      rfl
    | inr e => cases hq
  | inr f =>
    cases q with
    | inl Q => cases hq
    | inr e =>
      have hproj : rgPlanarEdgeOrbit T f.val = e.val := Sum.inr.inj hq
      change rgBerezinEdgeCoefficient T w y e.val =
        1 * ∏ z ∈ ({f.val} : Finset (HexVertex × HexVertex)), rgPlanarBerezinEdgeCoefficient w y z
      rw [← hproj, Finset.prod_singleton, one_mul]
      rfl

/-- On a common injective lift of the ordered inputs and the physical sources,
the sampled UV tuple's signed scalar is the original planar scalar. The
same small-pattern threshold works for every amplitude, torus and twist.
It fixes the bare coefficients of the interaction labels, while the
separate free-source labels retain their quadratic edge factors. The
explicit twists in the planar edge factors are the ones used by the lifted
covariances (Definition 4.3 [`def:rg-admissible`]; Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVMarkedTuple_scalar_eq_of_regularLift
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (β : ℝ) (_hβ : β ∈ F.betaRange) (ξ : Ξ) (_hξ : ξ ∈ F.parameterRange)
        (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
        (y : Fin 3 → ℂ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
        (V : Finset HexVertex)
        (_hE : ∀ e ∈ E, (torusFirstStepSourceEdge e).1 ∈ V ∧ (torusFirstStepSourceEdge e).2 ∈ V)
        (hV : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (V : Set HexVertex)),
        let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
        ∀ (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
          (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput)
          (hp : ∀ v, (p v).support ⊆ V),
          (∀ v, (p v).project T (hV.mono (hp v)) =
            (i.2 v).elim Sum.inl (fun e => Sum.inr e.val)) →
          (∀ v P, p v = Sum.inl P → (rgPlanarPatternSize P : ℝ) < a * (T.scale : ℝ)) →
          let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
          let Aₚ : Eₚ → ℂ := A ∘ (Finset.equivMap _ E).symm
          let source (B : Eₚ → ℂ) := ∏ v, (p v).sourceFactor Eₚ B
          let base := ∏ v, ((p v).bareCoefficient F β ξ *
            ∏ e ∈ (p v).edges, rgPlanarBerezinEdgeCoefficient w y e)
          (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
            hmsosSampledUVTupleSource i.2 0) *
              (((i.1 + 1).factorial : ℂ)⁻¹ *
                ∏ v, torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)) =
            (source Aₚ - source 0) * (((i.1 + 1).factorial : ℂ)⁻¹ * base) := by
  obtain ⟨a, ha, -, hcommon⟩ := torusFirstStep_exceptionalInitial_commonSizeThreshold F
  refine ⟨a, ha, ?_⟩
  intro β hβ ξ hξ T hT w y E A V hE hV S i p hp hproj hsmall Eₚ Aₚ source base
  have hfactor (B : CoefficientRgFiniteSource E) :
      hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E B) =
        source (B ∘ (sampledUVSourceReindex E).symm) := by
    apply Finset.prod_congr rfl
    intro v _
    have h := sampledUV_project_sourceFactor T E B V hE hV (p v) (hp v)
    rw [hproj v] at h
    cases hv : i.2 v <;> simpa only [hv, Sum.elim_inl, Sum.elim_inr,
      torusFirstTreesInputSourceFactor] using h
  have hzeroₜ : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  have hzero := hfactor 0
  rw [hzeroₜ] at hzero
  change hmsosSampledUVTupleSource i.2 0 = source 0 at hzero
  have hbase :
      (∏ v, torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)) = base := by
    apply Finset.prod_congr rfl
    intro v _
    apply sampledUV_project_inputBaseScalar F T hT β ξ w y S (p v) (i.2 v)
      (hV.mono (hp v)) (hproj v)
    intro P hP _
    obtain ⟨hi, he⟩ := hcommon T hT β hβ ξ hξ P (hsmall v P hP)
    exact he
  rw [hfactor A, hzero, hbase]
  rfl

private theorem sampledUVWord_mem_projectedEdgeWord
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesPlanarInput) (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = q.elim Sum.inl (fun e => Sum.inr e.val))
    {l : Fin (torusFirstStepSiteCount T) × Fin 2} (hl : l ∈ hmsosSampledUVInputWord q) :
    ∃ e ∈ p.edges, l ∈ torusFirstTreesPatternEdgeWord (rgPlanarEdgeOrbit T e) := by
  cases p with
  | inl P =>
    cases q with
    | inl Q =>
      have hproj : torusFirstTrees_projectPlanarPattern T P hi = Q := Sum.inl.inj hq
      change l ∈ Q.val.toList.flatMap torusFirstTreesPatternEdgeWord at hl
      obtain ⟨e, he, hl⟩ := List.mem_flatMap.mp hl
      have hE : e ∈ (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) := by
        rw [← torusFirstStep_projectPlanarPattern_edges T P hi, hproj]
        exact Finset.mem_toList.mp he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hE
      exact ⟨e', he', hl⟩
    | inr e => cases hq
  | inr e =>
    cases q with
    | inl Q => cases hq
    | inr f =>
      have hproj : rgPlanarEdgeOrbit T e.val = f.val := Sum.inr.inj hq
      exact ⟨e.val, Finset.mem_singleton_self _, hproj.symm ▸ hl⟩

private theorem sampledUVWord_modeIndices
    (T : RGTorusShape) (e : HexVertex × HexVertex) (he : honeycomb.Adj e.1 e.2)
    (hb : e.1.2 = true) :
    torusFirstStepBlackModeIndex T
        (torusFirstStepModeCoordinates e.1.1 : HexCoord ⧸ torusFirstStepModePeriodLattice T) =
      (rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint (rgPlanarEdgeOrbit T e)).1 ∧
    torusFirstStepWhiteModeIndex T
        (torusFirstStepModeCoordinates e.2.1 : HexCoord ⧸ torusFirstStepModePeriodLattice T) =
      (rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint (rgPlanarEdgeOrbit T e)).1 := by
  let L := rgPeriodLattice T.basis
  have hblack : (rgBerezinBlackEndpoint (rgPlanarEdgeOrbit T e)).1 = (e.1.1 : HexCoord ⧸ L) := by
    simp [rgBerezinBlackEndpoint, rgPlanarEdgeOrbit, hb, quotientHex, L]
  have hwhite : (rgBerezinWhiteEndpoint (rgPlanarEdgeOrbit T e)).1 = (e.2.1 : HexCoord ⧸ L) := by
    have h : rgTorusEdgeWhiteEndpoint (rgPlanarEdgeOrbit T e) = quotientHex L e.2 := by
      have hblack' : (rgPlanarEdgeOrbit T e).1.val = quotientHex L e.1 := by
        simp [rgPlanarEdgeOrbit, hb, L]
      unfold rgTorusEdgeWhiteEndpoint
      rw [hblack', quotientNeighbor_mk]
      change quotientHex L (lozengeNeighbor e.1 (edgeOrientation e.1 e.2)) = _
      rw [lozengeNeighbor_edgeOrientation he]
    exact congrArg Prod.fst h
  constructor
  · rw [hblack, ← torusFirstStepModeQuotientEquiv_mk]
    simp [torusFirstStepBlackModeIndex]
    rfl
  · rw [hwhite, ← torusFirstStepModeQuotientEquiv_mk]
    have hzero : honeycombOffset (2 : Fin 3) = 0 := rfl
    simp [torusFirstStepWhiteModeIndex, torusFirstStepTranslateEquiv, hzero]
    rfl

/-- Lift the actual black and white occurrence list of a regular sampled
UV tuple to the common planar input words. The lift takes each occurrence
from its own original edge, preserves its colour, and uses the reflected
mode coordinates of the moving covariance (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularLift_exists_slotCoordinates
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
    (p : Fin (i.1 + 1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (hq : ∀ v, (p v).project T (hi v) = (i.2 v).elim Sum.inl (fun e => Sum.inr e.val)) :
    let words := hmsosSampledUVInputWord ∘ i.2
    let lab := firstTreeInputSlotLabel words
    let owner := (firstTreeInputWordFamily words).owner
    let Γ := torusFirstStepModePeriodLattice T
    ∃ x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord,
      ∀ j, ∃ e ∈ (p (owner j)).edges,
        ((lab j).2 = 0 → x j = torusFirstStepModeCoordinates e.1.1 ∧
          torusFirstStepBlackModeIndex T (x j : HexCoord ⧸ Γ) = (lab j).1) ∧
        ((lab j).2 ≠ 0 → x j = torusFirstStepModeCoordinates e.2.1 ∧
          torusFirstStepWhiteModeIndex T (x j : HexCoord ⧸ Γ) = (lab j).1) := by
  intro words lab owner Γ
  have hex (j : Fin (Fintype.card (FirstTreeInputSlot words))) :
      ∃ e ∈ (p (owner j)).edges,
        lab j ∈ torusFirstTreesPatternEdgeWord (rgPlanarEdgeOrbit T e) := by
    apply sampledUVWord_mem_projectedEdgeWord (p (owner j)) (i.2 (owner j)) (hi _) (hq _)
    exact List.get_mem _ _
  choose edge he hword using hex
  refine ⟨fun j => torusFirstStepModeCoordinates
    (if (lab j).2 = 0 then (edge j).1.1 else (edge j).2.1), ?_⟩
  intro j
  refine ⟨edge j, he j, ?_⟩
  have hs := (p (owner j)).edges_spec (he j)
  have hidx := sampledUVWord_modeIndices T (edge j) hs.1 hs.2.1
  let o := rgPlanarEdgeOrbit T (edge j)
  have hw : lab j = ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint o).1, 0) ∨
      lab j = ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint o).1, 1) := by
    simpa [torusFirstTreesPatternEdgeWord, o] using hword j
  constructor
  · intro h
    have heq := hw.resolve_right (fun hz => one_ne_zero ((congrArg Prod.snd hz).symm.trans h))
    exact ⟨by simp [h], by simpa only [ite_eq_left h, congrArg Prod.fst heq] using hidx.1⟩
  · intro h
    have heq := hw.resolve_left (fun hz => h (congrArg Prod.snd hz))
    exact ⟨by simp [h], by simpa only [ite_eq_right h, congrArg Prod.fst heq] using hidx.2⟩

end TiltedIsing.Impl.Transfer

end
