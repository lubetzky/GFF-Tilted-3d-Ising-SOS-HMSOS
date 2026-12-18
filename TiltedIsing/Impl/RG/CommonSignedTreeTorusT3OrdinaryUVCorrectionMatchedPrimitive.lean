-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedPhysicalInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterPrincipal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarAmplitude
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowPartition
import TiltedIsing.Impl.RG.TorusFirstStepImageSourceWord
import TiltedIsing.Impl.RG.TorusFirstTreesProjectedSiteCumulant
import Mathlib.Tactic

/-! # Original primitive input on a lifted finite UV section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The site map on a common finite lift. The native white Grassmann
vector is the first field of the black-first physical pair. -/
@[expose] noncomputable def physicalT3MatchedPrimitiveLift {T : RGTorusShape} {n : ℕ}
    (y : Fin 3 → ℂ) (o : Q[T] → HexCoord) (loc : HexVertex → Fin n) :
    GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace n :=
  firstStepGaussianLinearGeneratorMap
    (fun i j => if j = loc (whiteVertex (o (rgBerezinCoordinateIndex T i))) then
      torusFirstTreesWhiteSiteGauge y (o (rgBerezinCoordinateIndex T i)) else 0)
    (fun i j => if j = loc (blackVertex (o (rgBerezinCoordinateIndex T i))) then
      torusFirstTreesBlackSiteGauge y (o (rgBerezinCoordinateIndex T i)) else 0)

private theorem matchedPrimitiveLift_vertex {T : RGTorusShape} {n : ℕ}
    (y : Fin 3 → ℂ) (o : Q[T] → HexCoord) (loc : HexVertex → Fin n) (x : HexVertex)
    (hx : o (x.1 : Q[T]) = x.1) :
    physicalT3MatchedPrimitiveLift y o loc (physicalTorusOuterWordVector
      (torusFirstStepImageTorusLabel T (quotientHex (rgPeriodLattice T.basis) x))) =
      (if x.2 then torusFirstTreesBlackSiteGauge y x.1 else torusFirstTreesWhiteSiteGauge y x.1) •
        (if x.2 then whiteVector (loc x) else blackVector (loc x)) := by
  obtain ⟨z, b⟩ := x
  cases b <;>
    simp [physicalT3MatchedPrimitiveLift, physicalTorusOuterWordVector,
      torusFirstStepImageTorusLabel, quotientHex, whiteVertex, blackVertex, hx, ite_smul]

private theorem matchedPrimitive_projectedEdges {T : RGTorusShape}
    {J : Finset (RGTorusEdgeOrbit T)} (q : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hq : q.map id Subtype.val = P.project T hi) :
    (P.edges.toList.map (rgPlanarEdgeOrbit T)).Perm (torusFirstTreesInputPattern q).val.toList := by
  have he : P.edges.image (rgPlanarEdgeOrbit T) = (torusFirstTreesInputPattern q).val := by
    have h := congrArg (fun p => p.elim id torusFirstTreesFreeSourcePattern) hq
    cases P <;> cases q <;> exact congrArg Subtype.val h.symm
  have hinj : Set.InjOn (rgPlanarEdgeOrbit T) (P.edges : Set (HexVertex × HexVertex)) := by
    intro e he' f hf' h
    obtain ⟨heA, heB, he₁, he₂⟩ := P.edges_spec he'
    obtain ⟨hfA, hfB, hf₁, hf₂⟩ := P.edges_spec hf'
    obtain ⟨h₁, h₂⟩ := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T heA hfA heB hfB h
    exact Prod.ext (hi he₁ hf₁ h₁) (hi he₂ hf₂ h₂)
  have hn : (P.edges.toList.map (rgPlanarEdgeOrbit T)).Nodup := by
    apply List.Nodup.map_on _ (Finset.nodup_toList _)
    intro e he' f hf'
    exact hinj (Finset.mem_toList.mp he') (Finset.mem_toList.mp hf')
  apply (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
  intro e
  rw [Finset.mem_toList, ← he, Finset.mem_image, List.mem_map]
  simp only [Finset.mem_toList]

private theorem matchedPrimitive_listScale {α : Type*} {n : ℕ}
    (l : List α) (c : α → ℂ) (a : α → Algebra n) :
    (l.map (fun i => c i • a i)).prod = (l.map c).prod • (l.map a).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- A short lifted input has exactly the original plane primitive after
the site gauges are applied. This holds before the Gaussian moment and
preserves the physical pair order up to a permutation of complete pairs. -/
theorem physicalT3_matchedPrimitiveLift_map_input
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (q : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hchart : ∀ p, P = .inl p →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset p) : Set HexCoord))
    (hq : q.map id Subtype.val = P.project T hi)
    (hsmall : P.isLeft → (rgTorusPatternSize (torusFirstTreesInputPattern q) : ℝ) <
      D.cstar * (T.scale : ℝ))
    {n : ℕ} (o : Q[T] → HexCoord) (loc : HexVertex → Fin n)
    (ho : ∀ x ∈ P.support, o (x.1 : Q[T]) = x.1) :
    ExteriorAlgebra.map (physicalT3MatchedPrimitiveLift y o loc)
      (physicalTorusOuterSiteInput D β ξ hT cut y X q) =
      vacuumPlanarWindowInput loc (physicalTorusOuterPlanarAmplitude D β ξ T cut X) P := by
  let L := physicalT3MatchedPrimitiveLift y o loc
  let lab := torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)
  let v := physicalTorusOuterWordVector (n := Fintype.card Q[T])
  let g (x : HexVertex) :=
    if x.2 then torusFirstTreesBlackSiteGauge y x.1 else torusFirstTreesWhiteSiteGauge y x.1
  let w (x : HexVertex) := if x.2 then whiteVector (loc x) else blackVector (loc x)
  let edges := P.edges.toList
  let word := torusFirstTreesPatternWord (torusFirstTreesInputPattern q)
  have hword :
      (word.map (fun i => ExteriorAlgebra.ι ℂ (L (v i)))).prod =
        (edges.map (fun e => ExteriorAlgebra.ι ℂ (L (v (lab e.1))) *
          ExteriorAlgebra.ι ℂ (L (v (lab e.2))))).prod := by
    have hp := matchedPrimitive_projectedEdges q P hi hq
    let b (e : RGTorusEdgeOrbit T) := L (v ((rgBerezinCoordinateIndex T).symm
      (rgBerezinBlackEndpoint e).1, 0))
    let w' (e : RGTorusEdgeOrbit T) := L (v ((rgBerezinCoordinateIndex T).symm
      (rgBerezinWhiteEndpoint e).1, 1))
    unfold word torusFirstTreesPatternWord
    rw [show torusFirstTreesPatternEdgeWord (T := T) =
        fun e => [((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1, 0),
          ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1, 1)] from rfl,
      torusFirstStep_flatMap_pair_prod]
    refine (torusFirstTrees_paired_list_perm b w' hp.symm).trans ?_
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    obtain ⟨ha, hb, _, _⟩ := P.edges_spec (Finset.mem_toList.mp he)
    have h := congrArg (fun l => (l.map fun i => ExteriorAlgebra.ι ℂ (L (v i))).prod)
      (torusFirstStep_planarEdgeOrbit_word T e ha hb)
    simpa [b, w', lab, torusFirstTreesPatternEdgeWord] using h
  have hg : (edges.map (fun e => g e.1 * g e.2)).prod =
      ∏ e ∈ P.edges, torusFirstTreesBlackSiteGauge y e.1.1 *
        torusFirstTreesWhiteSiteGauge y e.2.1 := by
    rw [← Finset.prod_map_toList]
    apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    obtain ⟨ha, hb, _, _⟩ := P.edges_spec (Finset.mem_toList.mp he)
    have ha' : honeycomb.Adj (blackVertex e.1.1) e.2 := by
      rwa [show blackVertex e.1.1 = e.1 from Prod.ext rfl hb.symm]
    obtain ⟨j, hj⟩ := (honeycomb_adj_black_iff e.1.1 e.2).mp ha'
    have hw : e.2.2 = false := congrArg Prod.snd hj
    simp [g, hb, hw]
  have hpair (e : HexVertex × HexVertex) (he : e ∈ edges) :
      ExteriorAlgebra.ι ℂ (L (v (lab e.1))) * ExteriorAlgebra.ι ℂ (L (v (lab e.2))) =
        (g e.1 * g e.2) • (ExteriorAlgebra.ι ℂ (w e.1) * ExteriorAlgebra.ι ℂ (w e.2)) := by
    obtain ⟨_, _, h₁, h₂⟩ := P.edges_spec (Finset.mem_toList.mp he)
    change ExteriorAlgebra.ι ℂ (physicalT3MatchedPrimitiveLift y o loc
        (physicalTorusOuterWordVector (lab e.1))) *
      ExteriorAlgebra.ι ℂ (physicalT3MatchedPrimitiveLift y o loc
        (physicalTorusOuterWordVector (lab e.2))) = _
    unfold lab Function.comp at *
    rw [matchedPrimitiveLift_vertex y o loc e.1 (ho _ h₁),
      matchedPrimitiveLift_vertex y o loc e.2 (ho _ h₂), map_smul, map_smul, smul_mul_smul_comm]
  change ExteriorAlgebra.map L ((physicalTorusOuterAmplitude D β ξ hT cut y X q) •
    (word.map fun i => ExteriorAlgebra.ι ℂ (v i)).prod) = _
  rw [map_smul, map_list_prod, List.map_map]
  change _ • (word.map (fun i => ExteriorAlgebra.map L (ExteriorAlgebra.ι ℂ (v i)))).prod = _
  simp_rw [ExteriorAlgebra.map_apply_ι]
  rw [hword, List.map_congr_left hpair, matchedPrimitive_listScale, hg, smul_smul,
    physicalTorusOuterAmplitude_mul_liftedGauges D β hβ ξ hξ hT cut y hy₀ hy₁ hy₂ X
      P hi hchart q hq hsmall]
  change _ = physicalTorusOuterPlanarAmplitude D β ξ T cut X P •
    ((edges.flatMap fun e => [e.1,e.2]).map fun x => ExteriorAlgebra.ι ℂ (w x)).prod
  rw [torusFirstStep_flatMap_pair_prod]
  rfl

/-- At the empty source word the lifted amplitude is the separately
defined plane amplitude, including its zero free-edge branch. -/
theorem physicalT3_matchedPlanarAmplitude_zero_eq_allocated
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape)
    (cut : TorusFirstStepCutoff) (P : TorusFirstTreesPlanarInput) :
    physicalTorusOuterPlanarAmplitude D β ξ T cut 0 P =
      vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights P [] := by
  cases P <;> simp [physicalTorusOuterPlanarAmplitude, physicalTorusOuterLiftedSourceFactor,
    vacuumPlanarAllocatedAmplitude, rgPlanarPatternSourceMultiplier]

end TiltedIsing.Impl.RG.Packet3
