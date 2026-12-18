-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutputCover

/-! # The common-lift limit of the single bare ultraviolet source -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
/-- The unique bare term in the torus derivative converges to the
unique bare term on the plane, uniformly in the normalized twist.
The embedded source edge is the same one used in the marked
connected series (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingFreeTerm_tendstoUniformly
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (hsmall : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ}
    (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (root : HexVertex) (hroot : root ∈ U.image (torusFirstTreesMovingPhysicalOutput site)) :
    let torusEdge (n : ℕ) := rgPlanarEdgeOrbit (T n) E.val
    let i₀ (n : ℕ) : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ) :=
      ⟨0, fun _ => .inr ⟨torusEdge n, Finset.mem_univ _⟩⟩
    let j₀ : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput := ⟨0, fun _ => .inr E⟩
    let torus (n : ℕ) (y : TorusFirstTreesMovingTwist) :=
      torusFirstTreesMovingMarkedTorusTerm K.weights y.val
        (movingFastCovarianceSymbol (sourceFastSetup F q)) (K.externalMultiplier q)
        (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) (torusFirstTreesMovingPhysicalOutput site) U
        (fun v => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
          torusFirstTreesMovingInputActivity A β ξ (hT n) v)
        (torusEdge n) (i₀ n)
    TendstoUniformly torus
      (fun _ => torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U j₀) atTop := by
  intro torusEdge i₀ j₀ torus
  let Z := U.image (torusFirstTreesMovingPhysicalOutput site)
  let H : Finset HexVertex := {E.val.1, E.val.2}
  let i := torusFirstTreesFixedOutputIndex (z := root.1) (b := root.2) Z hroot j₀
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [torusFirstTrees_movingMarkedTerm_eventually_uniform A T hT hscale β hβ ξ hξ
    i E H (by simp [H]) (by simp [H]) F K q hfast hsmall hprofile L M c site U ε hε] with n hn
  obtain ⟨hi, h⟩ := hn
  intro y
  have he : i.projectFullInputs H (T n) hi = i₀ n := by
    rfl
  rw [he] at h
  rw [dist_comm, dist_eq_norm]
  exact h y

end TiltedIsing.Impl.RG
