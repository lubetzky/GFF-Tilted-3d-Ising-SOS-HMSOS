-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarPrimitiveExit
import TiltedIsing.Impl.RG.TorusFirstTreesProjectedSiteCumulant

/-! # Gauge transport of primitive inputs before the section Gaussian -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvField_torusPairWord {T : RGTorusShape} {m : ℕ}
    (f : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (es : List (RGTorusEdgeOrbit T)) :
    (((es.flatMap torusFirstTreesPatternEdgeWord).map fun q =>
      ExteriorAlgebra.ι ℂ (f (physicalTorusOuterWordVector q))).prod) =
      (es.map fun e =>
        ExteriorAlgebra.ι ℂ (f (whiteVector
          ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1))) *
        ExteriorAlgebra.ι ℂ (f (blackVector
          ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)))).prod := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append,
      torusFirstTreesPatternEdgeWord, physicalTorusOuterWordVector, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, ite_true, one_ne_zero,
      ite_false, mul_one]
    exact congrArg (_ * ·) ih

private theorem uvField_planarPairWord {m : ℕ} (loc : HexVertex → Fin m)
    (es : List (HexVertex × HexVertex)) (hcolour : ∀ e ∈ es, e.1.2 = true ∧ e.2.2 = false) :
    (((es.flatMap fun e => [e.1, e.2]).map fun z =>
      ExteriorAlgebra.ι ℂ (if z.2 then whiteVector (loc z) else blackVector (loc z))).prod) =
      (es.map fun e => ExteriorAlgebra.ι ℂ (whiteVector (loc e.1)) *
        ExteriorAlgebra.ι ℂ (blackVector (loc e.2))).prod := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hb, hw⟩ := hcolour e (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.map_append, List.prod_append,
      ih (fun a ha => hcolour a (List.mem_cons_of_mem _ ha))]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      hb, hw, Bool.false_eq_true, ite_false, ite_true, mul_one]

private theorem uvField_pairProduct_scale {ι A : Type*} [Ring A] [Algebra ℂ A]
    (g : ι → ℂ) (v : ι → A) (es : List ι) :
    (es.map fun e => g e • v e).prod = (es.map g).prod • (es.map v).prod := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- Transport one embedded zero-source primitive through its oriented
site lift. The two generator equations carry the site gauges. Adjacent
black-white pairs are permuted as even blocks and their gauge product
is absorbed by the exact projected activity. -/
theorem physicalT3_uvPrimitiveInput_map_eq_planar_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (e : Fin 2 → CoefficientRgEdge)
    (p : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hp : ∀ Q, p = .inl Q →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset Q) : Set HexCoord))
    (q : UVNativeFieldEndpoint T) (hq : q.map id Subtype.val = p.project T hi)
    (hsmall : p.isLeft → (rgTorusPatternSize (torusFirstTreesInputPattern q) : ℝ) <
      F.cstar * (T.scale : ℝ))
    {m : ℕ} (loc : HexVertex → Fin m)
    (f : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m) :
    let idx (x : HexCoord) := (rgBerezinCoordinateIndex T).symm (↑x : X[T])
    (∀ x ∈ p.support, x.2 = true → f (whiteVector (idx x.1)) =
      torusFirstTreesBlackSiteGauge y x.1 • whiteVector (loc x)) →
    (∀ x ∈ p.support, x.2 = false → f (blackVector (idx x.1)) =
      torusFirstTreesWhiteSiteGauge y x.1 • blackVector (loc x)) →
    ExteriorAlgebra.map f (physicalTorusOuterSiteInput F β ξ hT (P.cut i) y
      (torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0) q) =
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude F β ξ (P.K i).weights e 0) p := by
  classical
  intro idx hb hw
  let orbit := rgPlanarEdgeOrbit T
  let A := torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0
  let Q := torusFirstTreesInputPattern q
  let gb (z : RGTorusEdgeOrbit T) :=
    f (whiteVector ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint z).1))
  let gw (z : RGTorusEdgeOrbit T) :=
    f (blackVector ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint z).1))
  let g (z : HexVertex × HexVertex) :=
    torusFirstTreesBlackSiteGauge y z.1.1 * torusFirstTreesWhiteSiteGauge y z.2.1
  let v (z : HexVertex × HexVertex) :=
    ExteriorAlgebra.ι ℂ (whiteVector (loc z.1)) * ExteriorAlgebra.ι ℂ (blackVector (loc z.2))
  have hproj : (p.edges.toList.map orbit).Perm Q.val.toList := by
    let S := p.support.image Prod.fst
    have h := p.edgesInChart_project_perm S (Finset.Subset.refl _) T hi
    have h' : ((p.edgesInChart S (Finset.Subset.refl _)).map (fun z =>
        (blackVertex (torusFirstTreesChartCoordinate S z.1),
         whiteVertex (torusFirstTreesChartCoordinate S z.2)))).map orbit =
        p.edges.toList.map orbit := congrArg (List.map orbit) (p.edgesInChart_recover S (Finset.Subset.refl _))
    rw [List.map_map] at h'
    change (p.edges.toList.map orbit).Perm Q.val.toList
    have hQ : Q = (q.map id Subtype.val).elim id torusFirstTreesFreeSourcePattern := by
      cases q <;> rfl
    rw [hQ, hq]
    rw [← h']
    exact h
  have hcolour (z : HexVertex × HexVertex) (hz : z ∈ p.edges) :
      z.1.2 = true ∧ z.2.2 = false := by
    have hs := p.edges_spec hz
    refine ⟨hs.2.1, ?_⟩
    rcases hs.1 with hl | hr
    · exact hl.2.1
    · exact False.elim (Bool.false_ne_true (hr.2.1.symm.trans hs.2.1))
  have hpair (z : HexVertex × HexVertex) (hz : z ∈ p.edges.toList) :
      ExteriorAlgebra.ι ℂ (gb (orbit z)) * ExteriorAlgebra.ι ℂ (gw (orbit z)) =
        g z • v z := by
    have hmem := Finset.mem_toList.mp hz
    obtain ⟨hB, hW⟩ := hcolour z hmem
    obtain ⟨hadj, _, hBmem, hWmem⟩ := p.edges_spec hmem
    have hBlack : rgBerezinBlackEndpoint (orbit z) = quotientHex (rgPeriodLattice T.basis) z.1 := by
      rcases z with ⟨⟨x, c⟩, w⟩
      cases c <;> simp_all [orbit, rgBerezinBlackEndpoint, rgPlanarEdgeOrbit, quotientHex]
    have hWhite : rgBerezinWhiteEndpoint (orbit z) = quotientHex (rgPeriodLattice T.basis) z.2 := by
      rcases z with ⟨⟨x, c⟩, w⟩
      cases c
      · cases hB
      · change quotientNeighbor _ (quotientHex _ (blackVertex x)) _ = _
        rw [quotientNeighbor_mk]
        change quotientHex _ (lozengeNeighbor (blackVertex x)
          (edgeOrientation (blackVertex x) w)) = quotientHex _ w
        exact congrArg (quotientHex _) (lozengeNeighbor_edgeOrientation
          (show honeycomb.Adj (blackVertex x) w from hadj))
    dsimp only [gb, gw, g, v]
    rw [hBlack, hWhite]
    change ExteriorAlgebra.ι ℂ (f (whiteVector (idx z.1.1))) *
      ExteriorAlgebra.ι ℂ (f (blackVector (idx z.2.1))) = _
    rw [hb _ hBmem hB, hw _ hWmem hW, map_smul, map_smul, smul_mul_smul_comm]
  have hAmp := physicalTorusOuterAmplitude_mul_liftedGauges F β hβ ξ hξ hT
    (P.cut i) y hy₀ hy₁ hy₂ A p hi hp q hq hsmall
  have hAmp' : physicalTorusOuterAmplitude F β ξ hT (P.cut i) y A q *
      (p.edges.toList.map g).prod = vacuumPlanarWindowAmplitude F β ξ (P.K i).weights e 0 p := by
    rw [Finset.prod_map_toList]
    exact hAmp.trans (physicalT3_uvPlanarPrimitiveAmplitude_eq_on_member F β ξ P i T e p)
  change ExteriorAlgebra.map f (physicalTorusOuterAmplitude F β ξ hT (P.cut i) y A q •
    ((torusFirstTreesPatternWord Q).map fun q =>
      ExteriorAlgebra.ι ℂ (physicalTorusOuterWordVector q)).prod) = _
  rw [map_smul, map_list_prod]
  simp only [List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι]
  rw [torusFirstTreesPatternWord, uvField_torusPairWord,
    ← torusFirstTrees_paired_list_perm gb gw hproj, List.map_map]
  change _ • (p.edges.toList.map (fun z =>
    ExteriorAlgebra.ι ℂ (gb (orbit z)) * ExteriorAlgebra.ι ℂ (gw (orbit z)))).prod = _
  rw [List.map_congr_left hpair, uvField_pairProduct_scale, smul_smul, hAmp']
  simp only [vacuumPlanarWindowInput, vacuumBarePlanarWords,
    uvField_planarPairWord loc p.edges.toList (fun z hz => hcolour z (Finset.mem_toList.mp hz)), v]

end TiltedIsing.Impl.RG.Packet3
