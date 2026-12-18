-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkCommonEnvelope
public import TiltedIsing.Impl.RG.FirstSourcesCombinedSeries
import Mathlib.Tactic

/-! # The actual connected terms used in the bulk limit -/

@[expose] public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The common planar input carries the full admissible scalar and its
original planar edge and source factors. -/
noncomputable def TorusFirstTreesPlanarInput.fullCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (F : Finset TorusFirstTreesPlanarSourceEdge)
    (source : F → ℂ) (p : TorusFirstTreesPlanarInput) : ℂ :=
  p.bareCoefficient A β ξ *
    (∏ e ∈ p.edges, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e) *
      p.sourceFactor F source

/-- A reference planar connected term, with its actual logarithmic
factor and no auxiliary choice of an entropy patch in its value. -/
noncomputable def torusFirstTreesPlanarKernelTerm {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (source : F → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) : ℂ :=
  firstSourceCombinedLogCoefficient L M D.cutoff D.profile.toFun D.cutoff.d.1 c site
    (fun p => p.combined false) (TorusFirstTreesPlanarInput.fullCoefficient A β ξ D.cutoff.weights F source)
    i U

/-- An actual torus connected term in the signed spatial coordinates.
The factor depends only on the order of the input tuple. -/
noncomputable def torusFirstTreesTorusKernelTerm {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {F : Finset (RGTorusEdgeOrbit T)} (source : RGTorusEdgeOrbit T → ℂ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2*d))) (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) : ℂ :=
  torusFirstTreesActualSiteTupleCoefficient cut y c out i.2
    (fun p => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p) source U /
      ((i.1+1).factorial : ℂ)

/-- Numbered source edges on the whole quotient. Edges outside the
specified source polydisc contribute zero through their source factor. -/
noncomputable def TorusFirstTreesPlanarRootedIndex.projectFullInputs
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord) (H : Finset HexVertex)
    (T : RGTorusShape)
    (hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (i.positions H : Set HexCoord)) :
    FirstTreeInputTupleIndex (TorusFirstTreesInput T Finset.univ) :=
  ⟨i.inputs.1,fun j => ((i.projectInputs H T hi).2 j).map id (fun e => ⟨e,Finset.mem_univ _⟩)⟩

/-- The all-edge carrier uses the original logarithmic factor and is
related to the source chart formula by the literal two input cases. -/
private theorem fullInput_scalar {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (p : RGTorusPattern T ⊕ RGTorusEdgeOrbit T) :
    let q : TorusFirstTreesInput T Finset.univ := p.map id (fun e => ⟨e,Finset.mem_univ _⟩)
    let P := p.elim id torusFirstTreesFreeSourcePattern
    let b := p.elim (fun P => (D.torusCoefficient β ξ T hT P : ℂ)) (fun _ => 1)
    let s := p.elim (fun P => rgTorusPatternSourceMultiplier P A) (fun e => Complex.exp (A e)-1)
    torusFirstTreesInputPattern q = P ∧
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern q) *
        torusFirstTreesInputBaseScalar D β ξ hT w y q) * torusFirstTreesInputSourceFactor A q =
      torusFirstTreesPatchInputSign P * b * (∏ e ∈ P.val, rgBerezinEdgeCoefficient T w y e) * s := by
  cases p with
  | inl P => simp [torusFirstTreesInputPattern,torusFirstTreesInputBaseScalar,
      torusFirstTreesInputSourceFactor,rgTorusLabelledCoefficient,mul_assoc]
  | inr e => simp [torusFirstTreesInputPattern,torusFirstTreesInputBaseScalar,
      torusFirstTreesInputSourceFactor,torusFirstTreesFreeSourcePattern]

/-- The actual Taylor-normalized terms converge on the common index
uniformly both in the twist and on each fixed source polydisc. -/
theorem torusFirstTrees_commonKernelTerm_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (D : TorusFirstStepCutoff) (hprofile : D.profile = firstParametersProfile)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (hi : let H := F.biUnion (fun e => {e.val.1,e.val.2})
      ∀ m, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T m).basis))
        (i.positions H : Set HexCoord))
    (ε : ℝ) (hε : 0 < ε) :
    let H := F.biUnion (fun e => {e.val.1,e.val.2})
    let R := torusFirstStepModeCoordinates
    let out (j : Fin (2*d)) := let z := torusFirstTreesPlanarChartOutput site j
      (R.symm z.1,z.2)
    ∃ N : ℕ, ∀ m ≥ N, ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ source : F → ℂ, (∀ f, ‖source f‖ ≤ ρ) →
      let Γ := rgPeriodLattice (T m).basis
      let phase := (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
        (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j))⁻¹
      ‖phase * torusFirstTreesTorusKernelTerm A β ξ (hT m) D y c
          (torusFirstTreesProjectedSource (T m) F source) (quotientHex Γ ∘ out) U
          (i.projectFullInputs H (T m) (hi m)) -
        torusFirstTreesPlanarKernelTerm A β ξ D L M F source c site U i.inputs‖ < ε := by
  intro H R out
  obtain ⟨N,hN⟩ := torusFirstTrees_actualCommonPiece_uniform A T hT hscale β hβ ξ hξ
    i F ρ hρ D hprofile L M c site U (fun _ => false) hi ε hε
  refine ⟨N,?_⟩
  intro m hm y hy₀ hy₁ hy₂ source hsource Γ phase
  let p v := (i.projectInputs H (T m) (hi m)).2 v
  let P v := (p v).elim id torusFirstTreesFreeSourcePattern
  let b v := (p v).elim (fun Q => (A.torusCoefficient β ξ (T m) (hT m) Q : ℂ))
    (fun _ => 1)
  let src := torusFirstTreesProjectedSource (T m) F source
  let q v := (p v).elim (fun Q => rgTorusPatternSourceMultiplier Q src)
    (fun e => Complex.exp (src e)-1)
  let X v := torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1)
    (c*Real.sqrt D.cutoff.d.1) (quotientHex Γ ∘ out) (P v)
    (torusFirstTreesPatchInputSign (P v) * b v *
      (∏ e ∈ (P v).val, rgBerezinEdgeCoefficient (T m) D.cutoff.weights y e) * q v)
  let G := torusFirstTreesPhysicalSiteCovariance (T m) D.cutoff y
  let a := (monomialBasis d).coord U (gaussianCovarianceJointCumulant G X)
  let z := (monomialBasis d).coord U (firstSourceCombinedCumulant L M D.cutoff D.profile.toFun
    D.cutoff.d.1 c site (fun v => (i.inputs.2 v).combined false)
    (fun v => (i.inputs.2 v).fullCoefficient A β ξ D.cutoff.weights F source))
  have hl : ‖phase*a-z‖ < ε := hN m hm y hy₀ hy₁ hy₂ source hsource
  have hTorus : torusFirstTreesTorusKernelTerm A β ξ (hT m) D y c src (quotientHex Γ ∘ out) U
      (i.projectFullInputs H (T m) (hi m)) = a / ((i.inputs.1+1).factorial : ℂ) := by
    unfold torusFirstTreesTorusKernelTerm torusFirstTreesActualSiteTupleCoefficient
      TorusFirstTreesPlanarRootedIndex.projectFullInputs
    change (monomialBasis d).coord U (gaussianCovarianceJointCumulant G _) /
      ((i.inputs.1+1).factorial : ℂ) = a / ((i.inputs.1+1).factorial : ℂ)
    apply congrArg (fun x : ℂ => x / ((i.inputs.1+1).factorial : ℂ))
    apply congrArg ((monomialBasis d).coord U)
    apply congrArg (gaussianCovarianceJointCumulant G)
    funext v
    obtain ⟨hp,hscalar⟩ := fullInput_scalar A β ξ (hT m) D.cutoff.weights y src (p v)
    change torusFirstTreesPhysicalSiteInput D y _ _ _ _ _ = X v
    rw [hp,hscalar]
  have hPlane : torusFirstTreesPlanarKernelTerm A β ξ D L M F source c site U i.inputs =
      z / ((i.inputs.1+1).factorial : ℂ) := rfl
  rw [hTorus,hPlane,← mul_div_assoc,← sub_div,norm_div,Complex.norm_natCast]
  have hfac : (1 : ℝ) ≤ (i.inputs.1+1).factorial := by
    exact_mod_cast Nat.factorial_pos (i.inputs.1+1)
  exact (div_le_self (norm_nonneg _) hfac).trans_lt hl

end TiltedIsing.Impl.RG
