-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedSiteCumulant
import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
import TiltedIsing.Impl.RG.FirstTreesVertexWeights

/-! # Uniform local limits on the common connected-expansion index -/

@[expose] public section
open Classical Filter
open scoped Topology BigOperators
namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Dimers

/-- Ignore the numerical edge factors in an input scalar temporarily:
they are restored with the chart's original edges in the local
Gaussian coefficient. The free source has bare coefficient one. -/
def TorusFirstTreesPlanarInput.bareCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) :
    TorusFirstTreesPlanarInput → ℂ :=
  fun p => p.elim (fun P => (D.planarCoefficient β ξ P : ℂ)) (fun _ => 1)

/-- The eventual equality of the raw torus coefficients extends to the
interaction/free-source carrier, retaining the unit coefficient in
the separate free-source branch. -/
theorem TorusFirstTreesPlanarRootedIndex.eventually_bareCoefficient_eq
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (source : Finset HexVertex)
    (hi : ∀ m, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T m).basis))
      (i.positions source : Set HexCoord)) :
    ∀ᶠ m : ℕ in atTop, ∀ v : Fin (i.inputs.1+1),
      ((i.projectInputs source (T m) (hi m)).2 v).elim
        (fun P => (A.torusCoefficient β ξ (T m) (hT m) P : ℂ)) (fun _ => 1) =
      (i.inputs.2 v).bareCoefficient A β ξ := by
  filter_upwards [i.eventually_projectedCoefficients A T hT hscale β hβ ξ hξ source] with m hm
  obtain ⟨hI, hv⟩ := hm
  intro v
  specialize hv v
  have transport (p : TorusFirstTreesPlanarInput)
      (hp : Set.InjOn (quotientHex (rgPeriodLattice (T m).basis)) (p.support : Set HexVertex))
      (he : (p.project (T m) hp).elim (A.torusCoefficient β ξ (T m) (hT m)) (fun _ => 0) =
        p.elim (A.planarCoefficient β ξ) (fun _ => 0)) :
      (p.project (T m) hp).elim
        (fun P => (A.torusCoefficient β ξ (T m) (hT m) P : ℂ)) (fun _ => 1) =
        p.bareCoefficient A β ξ := by
    cases p with
    | inl P => exact congrArg Complex.ofReal he
    | inr e => rfl
  exact transport (i.inputs.2 v)
    (i.inputSupport_injective source (rgPeriodLattice (T m).basis) (hi m) v) hv

/-- On a fixed common planar index, the actual projected edge lists
and admissible bare coefficients give a local Gaussian piece whose
gauge-removed torus coefficient converges uniformly over twists
(the proof of Theorem 5.15 [`thm:torus-first-step`]). The scalar factor `s` can record signs and fixed
source values on that index. -/
theorem torusFirstTrees_commonIndex_localUniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ m, T m ∈ A.tori)
    (hscale : Tendsto (fun m => ((T m).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root rootCoord)
    (source : Finset HexVertex)
    (hi : ∀ m, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T m).basis))
      (i.positions source : Set HexCoord))
    {d : ℕ} (D : TorusFirstStepCutoff) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (s : Fin (i.inputs.1+1) → ℂ) (U : Finset (Fin (2*d)))
    (ε : ℝ) (hε : 0 < ε) :
    let S := i.positions source
    let R := torusFirstStepModeCoordinates
    let site := torusFirstTreesChartCoordinate S
    let edges v := (i.inputs.2 v).edgesInChart S (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨x, Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hx⟩)), rfl⟩)
    let word v := (edges v).flatMap fun e => [(e.1,true),(e.2,false)]
    let K v := ((edges v).map fun e =>
      (planeEdgeWeight D.cutoff.weights (site e.1) (site e.2) : ℂ)).prod
    let g := firstIntegrationFastKernel D.cutoff
    let E := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) 0
    ∃ N : ℕ, ∀ m ≥ N, ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let Γ := rgPeriodLattice (T m).basis
      let P v := ((i.projectInputs source (T m) (hi m)).2 v).elim id torusFirstTreesFreeSourcePattern
      let a v := ((i.projectInputs source (T m) (hi m)).2 v).elim
        (fun P => (A.torusCoefficient β ξ (T m) (hT m) P : ℂ)) (fun _ => 1)
      let C := torusFirstTreesPhysicalSiteCovariance (T m) D.cutoff y
      let X v := torusFirstTreesPhysicalSiteInput D y rB rW (quotientHex Γ ∘ out) (P v)
        ((s v * a v) * ∏ e ∈ (P v).val, rgBerezinEdgeCoefficient (T m) D.cutoff.weights y e)
      let phase := ∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j)
      ‖phase⁻¹ * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X) -
        torusFirstTreesLocalConnectedPiece (R ∘ site) (fun j => (R (out j).1,(out j).2))
          rB rW word (fun v => (s v * (i.inputs.2 v).bareCoefficient A β ξ) * K v) g E U‖ < ε := by
  intro S R site edges word K g E
  let Q (m : ℕ) := (i.projectInputs source (T m) (hi m)).2
  let P m v := (Q m v).elim id torusFirstTreesFreeSourcePattern
  let a m v := (Q m v).elim
    (fun P => (A.torusCoefficient β ξ (T m) (hT m) P : ℂ)) (fun _ => 1)
  have ha : ∀ᶠ m : ℕ in atTop, (fun v => s v * a m v) =
      fun v => s v * (i.inputs.2 v).bareCoefficient A β ξ :=
    (i.eventually_bareCoefficient_eq A T hT hscale β hβ ξ hξ source hi).mono fun _ h =>
      funext fun v => congrArg (s v * ·) (h v)
  have hadj v e (he : e ∈ edges v) :
      honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)) :=
    (i.inputs.2 v).edgesInChart_adj S _ e he
  have hproj : ∀ᶠ m : ℕ in atTop, ∀ v,
      (List.map (fun e => rgPlanarEdgeOrbit (T m)
        (blackVertex (site e.1),whiteVertex (site e.2))) (edges v)).Perm (P m v).val.toList := by
    apply Filter.Eventually.of_forall
    intro m v
    exact (i.inputs.2 v).edgesInChart_project_perm S _ (T m) _
  exact torusFirstTrees_projectedPairedCumulant_uniform_of_localChart A T hT hscale
    D site out rB rW P edges (fun m v => s v * a m v)
    (fun v => s v * (i.inputs.2 v).bareCoefficient A β ξ) ha hadj hproj U ε hε

/-- Uniformity over a bounded family of vertex scalars follows from
the labelled cumulant's exact multilinearity. This is used for all
source assignments in a fixed polydisc. -/
theorem torusFirstTrees_scaledConnectedDifference_le
    {V : Type*} [Fintype V] [LinearOrder V] {m n d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (C' : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra m d) (Y : V → GaussianExternalAlgebra n d)
    (phase : ℂ) (s : V → ℂ) (U : Finset (Fin (2*d))) (M : ℝ)
    (hs : ‖∏ v, s v‖ ≤ M) :
    ‖phase * (monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C (fun v => s v • X v)) -
        (monomialBasis d).coord U
          (gaussianCovarianceJointCumulant C' (fun v => s v • Y v))‖ ≤
      M * ‖phase * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C X) -
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant C' Y)‖ := by
  simp only [firstTreeCovarianceCumulant_smul_inputs,map_smul,smul_eq_mul]
  rw [mul_left_comm phase,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end TiltedIsing.Impl.RG
