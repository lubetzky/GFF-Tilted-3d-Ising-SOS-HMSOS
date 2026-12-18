-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedLimit

/-! # The marked edge on the common rooted index

Projection identifies the active slots in the actual finite derivative
with those of the planar rooted tuple. The finite chart includes the
marked edge (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann Filter Topology
open scoped Classical

/-- On the all-edge projection, the admissible ordinary slots and
the selected edge incidence are those of the planar tuple. -/
theorem TorusFirstTreesPlanarRootedIndex.projectFullInputs_activeMarkSlots
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (T : RGTorusShape) (e : TorusFirstTreesPlanarSourceEdge) (H : Finset HexVertex)
    (he₁ : e.val.1 ∈ H) (he₂ : e.val.2 ∈ H)
    (hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (i.positions H : Set HexCoord)) :
    let q : Fin (i.inputs.1 + 1) → TorusFirstTreesInput T Finset.univ :=
      (i.projectFullInputs H T hi).2
    let E := rgPlanarEdgeOrbit T e.val
    (Finset.univ.filter fun v => E ∈ torusFirstTreesInputSourceEdges (q v) ∧
      ∀ j ≠ v, (q j).isLeft) =
    Finset.univ.filter fun v => e.val ∈ (i.inputs.2 v).edges ∧
      ∀ j ≠ v, (i.inputs.2 j).isLeft := by
  intro q E
  let V : Set HexVertex := {x | x.1 ∈ i.positions H}
  have hV : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) V := by
    intro x hx y hy hxy
    exact Prod.ext (hi hx hy (congrArg Prod.fst hxy))
      ((quotientHex_eq_iff _ _ _).mp hxy).2
  have he {x : HexVertex} (hx : x ∈ H) : x ∈ V :=
    Finset.mem_image.mpr ⟨x, Finset.mem_union_right _ hx, rfl⟩
  have hp (v : Fin (i.inputs.1 + 1)) {x : HexVertex} (hx : x ∈ (i.inputs.2 v).support) :
      x ∈ V := Finset.mem_image.mpr ⟨x, Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩)), rfl⟩
  have hproj (v : Fin (i.inputs.1 + 1)) :
      torusFirstTreesInputSourceEdges (q v) = (i.inputs.2 v).edges.image (rgPlanarEdgeOrbit T) ∧
        ((q v).isLeft ↔ (i.inputs.2 v).isLeft) := by
    have hcases (p : TorusFirstTreesPlanarInput)
        (h : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)) :
        let u : TorusFirstTreesInput T Finset.univ :=
          (p.project T h).map id (fun f => ⟨f, Finset.mem_univ _⟩)
        torusFirstTreesInputSourceEdges u = p.edges.image (rgPlanarEdgeOrbit T) ∧
          (u.isLeft ↔ p.isLeft) := by
      cases p with
      | inl P => exact ⟨rfl, Iff.rfl⟩
      | inr f =>
        exact ⟨(Finset.image_singleton (rgPlanarEdgeOrbit T) f.val).symm, Iff.rfl⟩
    exact hcases (i.inputs.2 v) (i.inputSupport_injective H _ hi v)
  have hmem (v : Fin (i.inputs.1 + 1)) :
      E ∈ torusFirstTreesInputSourceEdges (q v) ↔ e.val ∈ (i.inputs.2 v).edges := by
    rw [(hproj v).1]
    constructor
    · intro hf
      obtain ⟨f, hf, hE⟩ := Finset.mem_image.mp hf
      obtain ⟨ha, hb, hf₁, hf₂⟩ := (i.inputs.2 v).edges_spec hf
      obtain ⟨hbw, hww⟩ := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T
        ha e.property.1 hb e.property.2 hE
      exact (Prod.ext (hV (hp v hf₁) (he he₁) hbw) (hV (hp v hf₂) (he he₂) hww)) ▸ hf
    · intro hf
      exact Finset.mem_image.mpr ⟨e.val, hf, rfl⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  simp_rw [fun j => (hproj j).2]

/-- The actual derivative on a single rooted lift converges with its
logarithmic factorial. Multiple occurrences of the marked edge in
ordinary interaction slots each contribute their own derivative. -/
theorem torusFirstTrees_movingRootedMark_tendsto_of_movingClass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (e : TorusFirstTreesPlanarSourceEdge) (H : Finset HexVertex)
    (he₁ : e.val.1 ∈ H) (he₂ : e.val.2 ∈ H)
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
    let E m := rgPlanarEdgeOrbit (T m) e.val
    let V m (x : ℂ) := (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance (T m) (y m) mf)
        (fun v => torusFirstTreesMovingSiteInput K.weights (y m) ms rB rW
          (quotientHex (rgPeriodLattice (T m).basis) ∘ out) (torusFirstTreesInputPattern (p m v))
          ((torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (p m v)) *
            torusFirstTreesMovingInputActivity A β ξ (hT m) (p m v)) *
            torusFirstTreesInputSourceFactor (fun f => if f = E m then x else 0) (p m v))))
    let a v := (i.inputs.2 v).bareCoefficient A β ξ *
      ∏ e' ∈ (i.inputs.2 v).edges, rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) e'
    let active : Finset (Fin (i.inputs.1 + 1)) := Finset.univ.filter fun v =>
      e.val ∈ (i.inputs.2 v).edges ∧ ∀ j ≠ v, (i.inputs.2 j).isLeft
    Tendsto (fun m => (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
      ((∏ j ∈ U, torusFirstTreesLocalOutputGauge (y m) (out j))⁻¹ * deriv (V m) 0) /
        ((i.inputs.1 + 1).factorial : ℂ)) atTop
      (𝓝 ((active.card : ℂ) *
        (monomialBasis d).coord U (movingFirstSourceCombinedCumulant L M K q c site
          (fun v => (i.inputs.2 v).combined false) a) / ((i.inputs.1 + 1).factorial : ℂ))) := by
  intro out mf ms rB rW p E V a active
  have h := torusFirstTrees_movingRootedCoefficient_tendsto_combined A T hT hscale
    β hβ ξ hξ i H hi F K q hfast hsmall hprofile y hy₀ hy₁ hy₂ L M c site U
  dsimp only at h
  apply ((h.const_mul (active.card : ℂ)).div_const ((i.inputs.1 + 1).factorial : ℂ)).congr
  intro m
  let z := (monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (torusFirstTreesMovingSiteCovariance (T m) (y m) mf) (fun v =>
      torusFirstTreesMovingSiteInput K.weights (y m) ms rB rW
        (quotientHex (rgPeriodLattice (T m).basis) ∘ out) (torusFirstTreesInputPattern (p m v))
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (p m v)) *
          torusFirstTreesMovingInputActivity A β ξ (hT m) (p m v))))
  have hd := (torusFirstTreesMovingSiteTuple_hasDerivAt_singleMark K.weights (y m)
    mf ms rB rW (quotientHex (rgPeriodLattice (T m).basis) ∘ out) (p m)
    (fun v => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (p m v)) *
      torusFirstTreesMovingInputActivity A β ξ (hT m) (p m v)) (E m) U).deriv
  change deriv (V m) 0 = ∑ v, if E m ∈ torusFirstTreesInputSourceEdges (p m v) ∧
    ∀ j ≠ v, (p m j).isLeft then z else 0 at hd
  rw [← Finset.sum_filter, i.projectFullInputs_activeMarkSlots (T m) e H he₁ he₂ (hi m),
    Finset.sum_const, nsmul_eq_mul] at hd
  rw [hd]
  change (active.card : ℂ) * ((∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
      ((∏ j ∈ U, torusFirstTreesLocalOutputGauge (y m) (out j))⁻¹ * z)) / _ = _
  ring

end TiltedIsing.Impl.RG
