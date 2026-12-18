-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingCommonChart
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingActiveMark
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkKernelTerms

/-! # The physical moving coefficient on the common rooted index

The inputs here use the actual admissible torus coefficient and the
complete all-edge source carrier. On a fixed common lift the bare
activities eventually agree with the planar ones (Definition 4.3 [`def:rg-admissible`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann Filter Topology
open scoped Classical

/-- The signed moving coefficient of an actual projected tuple converges
with the planar vertex activities and planar edge factors. The finite
patch-input sign cancels the reversal of each paired word. -/
theorem torusFirstTrees_movingRootedCoefficient_tendsto_combined
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (H : Finset HexVertex)
    (hi : ∀ m, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T m).basis))
      (i.positions H : Set HexCoord))
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (y : ℕ → Fin 3 → ℂ)
    (hy₀ : ∀ m, y m 0 = 1) (hy₁ : ∀ m, ‖y m 1‖ = 1) (hy₂ : ∀ m, ‖y m 2‖ = 1)
    {d : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (site : Fin d → HexCoord) (U : Finset (Fin (2*d))) :
    let out := torusFirstTreesMovingPhysicalOutput site
    let mf := movingFastCovarianceSymbol (sourceFastSetup F q)
    let ms := K.externalMultiplier q
    let rB := c / Real.sqrt C.scale
    let rW := c * Real.sqrt C.scale
    let p (m : ℕ) : Fin (i.inputs.1 + 1) → TorusFirstTreesInput (T m) Finset.univ :=
      (i.projectFullInputs H (T m) (hi m)).2
    let a v := (i.inputs.2 v).bareCoefficient A β ξ *
      ∏ e ∈ (i.inputs.2 v).edges, rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) e
    Tendsto (fun m => (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
      ((∏ j ∈ U, torusFirstTreesLocalOutputGauge (y m) (out j))⁻¹ *
        (monomialBasis d).coord U
          (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance (T m) (y m) mf)
            (fun v => torusFirstTreesMovingSiteInput K.weights (y m) ms rB rW
              (quotientHex (rgPeriodLattice (T m).basis) ∘ out)
              (torusFirstTreesInputPattern (p m v))
              (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (p m v)) *
                torusFirstTreesMovingInputActivity A β ξ (hT m) (p m v)))))) atTop
      (𝓝 ((monomialBasis d).coord U (movingFirstSourceCombinedCumulant L M K q c site
        (fun v => (i.inputs.2 v).combined false) a))) := by
  intro out mf ms rB rW p a
  let S := i.positions H
  let P (m : ℕ) (v : Fin (i.inputs.1 + 1)) :=
    ((i.projectInputs H (T m) (hi m)).2 v).elim id torusFirstTreesFreeSourcePattern
  have hs v : ((i.inputs.2 v).support.image Prod.fst) ⊆ S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨x, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩)), rfl⟩
  have hproj (m : ℕ) (v : Fin (i.inputs.1 + 1)) :
      (((i.inputs.2 v).edgesInChart S (hs v)).map (fun e =>
        rgPlanarEdgeOrbit (T m) (blackVertex (torusFirstTreesChartCoordinate S e.1),
          whiteVertex (torusFirstTreesChartCoordinate S e.2)))).Perm (P m v).val.toList :=
    (i.inputs.2 v).edgesInChart_project_perm S (hs v) (T m) _
  let sign (v : Fin (i.inputs.1 + 1)) : ℂ := (-1 : ℂ) ^ (i.inputs.2 v).edges.card
  have hsign (m : ℕ) (v : Fin (i.inputs.1 + 1)) :
      torusFirstTreesPatchInputSign (P m v) = sign v := by
    have h := (hproj m v).length_eq
    rw [List.length_map, Finset.length_toList] at h
    have he := congrArg List.length ((i.inputs.2 v).edgesInChart_recover S (hs v))
    rw [List.length_map, Finset.length_toList] at he
    change (-1 : ℂ) ^ (P m v).val.card = _
    rw [← h, he]
  have h := torusFirstTrees_movingProjectedCoefficient_tendsto_combined
    A T hT hscale F K q hfast hsmall hprofile y hy₀ hy₁ hy₂ L M c site S i.inputs.2 (fun _ => false)
    hs P (Filter.Eventually.of_forall hproj)
    (fun v => sign v * (i.inputs.2 v).bareCoefficient A β ξ) U
  have hcoeff v :
      (-1 : ℂ) ^ ((i.inputs.2 v).edgesInChart S (hs v)).length *
      (sign v * (i.inputs.2 v).bareCoefficient A β ξ *
        (((i.inputs.2 v).edgesInChart S (hs v)).map (fun e =>
          rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1)
            (blackVertex (torusFirstTreesChartCoordinate S e.1),
              whiteVertex (torusFirstTreesChartCoordinate S e.2)))).prod) = a v := by
    have hr := (i.inputs.2 v).edgesInChart_recover S (hs v)
    have hn := congrArg List.length hr
    rw [List.length_map, Finset.length_toList] at hn
    dsimp only [a]
    have hprod := congrArg (fun es => (es.map (fun e =>
      rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) e)).prod) hr
    simp only [List.map_map, Function.comp_def, Finset.prod_map_toList] at hprod
    rw [hn, hprod]
    have hsquare : (-1 : ℂ) ^ (i.inputs.2 v).edges.card * sign v = 1 := by
      dsimp only [sign]
      rw [← mul_pow]
      simp
    rw [← mul_assoc, ← mul_assoc, hsquare, one_mul]
  dsimp only at h
  simp_rw [hcoeff] at h
  apply h.congr'
  filter_upwards [i.eventually_bareCoefficient_eq A T hT hscale β hβ ξ hξ H hi] with m hm
  have hp v : torusFirstTreesInputPattern (p m v) = P m v := by
    dsimp [p, P, TorusFirstTreesPlanarRootedIndex.projectFullInputs]
    cases (i.projectInputs H (T m) (hi m)).2 v <;> rfl
  have ha v : torusFirstTreesMovingInputActivity A β ξ (hT m) (p m v) =
      (i.inputs.2 v).bareCoefficient A β ξ := by
    rw [← hm v]
    dsimp [p, TorusFirstTreesPlanarRootedIndex.projectFullInputs]
    cases (i.projectInputs H (T m) (hi m)).2 v <;> rfl
  simp_rw [hp, ha, hsign]
  rfl

end TiltedIsing.Impl.RG
