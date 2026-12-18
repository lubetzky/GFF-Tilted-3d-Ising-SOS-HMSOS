-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedMark
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass

/-! # One common moving derivative term, uniformly in the torus twist -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Grassmann
open scoped Topology

/-- A normalized twist in the actual finite torus grid convention. -/
abbrev TorusFirstTreesMovingTwist :=
  {y : Fin 3 → ℂ // y 0 = 1 ∧ ‖y 1‖ = 1 ∧ ‖y 2‖ = 1}

/-- The signed moving torus term on a fixed lifted ordered output. The
local unit gauge is removed before comparing with the planar term. -/
@[expose] noncomputable def torusFirstTreesMovingMarkedTorusTerm
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → HexVertex) (U : Finset (Fin (2*d)))
    (base : TorusFirstTreesInput T J → ℂ) (E : RGTorusEdgeOrbit T)
    (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T J)) : ℂ :=
  (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
    ((∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j))⁻¹ *
      deriv (fun x : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW
        (quotientHex (rgPeriodLattice T.basis) ∘ out) i.2 base (fun f => if f = E then x else 0) U) 0) /
    ((i.1 + 1).factorial : ℂ)

/-- The planar one-edge term. The active-slot count retains exactly one
marked source occurrence, including multiple eligible ordinary slots. -/
@[expose] noncomputable def torusFirstTreesMovingMarkedPlanarTerm
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (p : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) : ℂ :=
  let a v := (i.2 v).bareCoefficient A β ξ *
    ∏ e' ∈ (i.2 v).edges, rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) e'
  let active : Finset (Fin (i.1 + 1)) := Finset.univ.filter fun v =>
    E.val ∈ (i.2 v).edges ∧ ∀ j ≠ v, (i.2 j).isLeft
  (active.card : ℂ) *
    (monomialBasis d).coord U
      (movingFirstSourceCombinedCumulant L M K p c site (fun v => (i.2 v).combined false) a) /
    ((i.1 + 1).factorial : ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- A projected derivative tuple converges uniformly over normalized
twists as soon as its common chart embeds. The local convergence for
an arbitrary twist sequence supplies the common threshold.
See the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem torusFirstTrees_movingMarkedTerm_eventually_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {root : Bool} {z : HexCoord} (i : TorusFirstTreesPlanarRootedIndex root z)
    (E : TorusFirstTreesPlanarSourceEdge) (H : Finset HexVertex)
    (hE₁ : E.val.1 ∈ H) (hE₂ : E.val.2 ∈ H)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hsmall : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T n).basis))
        (i.positions H : Set HexCoord),
      ∀ y : TorusFirstTreesMovingTwist,
        let base (v : TorusFirstTreesInput (T n) Finset.univ) :=
          torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
            torusFirstTreesMovingInputActivity A β ξ (hT n) v
        ‖torusFirstTreesMovingMarkedTorusTerm K.weights y.val
          (movingFastCovarianceSymbol (sourceFastSetup F p)) (K.externalMultiplier p)
          (c / Real.sqrt C.scale) (c * Real.sqrt C.scale)
          (torusFirstTreesMovingPhysicalOutput site) U base (rgPlanarEdgeOrbit (T n) E.val)
          (i.projectFullInputs H (T n) hi) -
          torusFirstTreesMovingMarkedPlanarTerm A β ξ K p L M c E site U i.inputs‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (torusFirstTrees_planarRootedIndex_eventually_embeds
    (torusFirstTreesAdmissibleTorusFamily A T hT hscale) i H)
  let T' (n : ℕ) := T (n+N)
  let hT' (n : ℕ) : T' n ∈ A.tori := hT (n+N)
  let hi (n : ℕ) : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T' n).basis))
      (i.positions H : Set HexCoord) := hN _ (by omega)
  let term (n : ℕ) (y : TorusFirstTreesMovingTwist) :=
    torusFirstTreesMovingMarkedTorusTerm K.weights y.val
      (movingFastCovarianceSymbol (sourceFastSetup F p)) (K.externalMultiplier p)
      (c / Real.sqrt C.scale) (c * Real.sqrt C.scale)
      (torusFirstTreesMovingPhysicalOutput site) U
      (fun v => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
        torusFirstTreesMovingInputActivity A β ξ (hT' n) v)
      (rgPlanarEdgeOrbit (T' n) E.val) (i.projectFullInputs H (T' n) (hi n))
  let limit := torusFirstTreesMovingMarkedPlanarTerm A β ξ K p L M c E site U i.inputs
  let select (n : ℕ) : TorusFirstTreesMovingTwist :=
    if bad : ∃ y : TorusFirstTreesMovingTwist, ε ≤ ‖term n y - limit‖ then Classical.choose bad
    else ⟨fun _ => 1, by simp⟩
  have ht : Tendsto (fun n => term n (select n)) atTop (𝓝 limit) := by
    have h := torusFirstTrees_movingRootedMark_tendsto_of_movingClass A T' hT'
      (hscale.comp (tendsto_add_atTop_nat N)) β hβ ξ hξ i E H hE₁ hE₂ hi F K p hfast hsmall hprofile
      (fun n => (select n).val) (fun n => (select n).property.1)
      (fun n => (select n).property.2.1) (fun n => (select n).property.2.2) L M c site U
    simpa only [term, limit, torusFirstTreesMovingMarkedTorusTerm, torusFirstTreesMovingMarkedPlanarTerm,
      torusFirstTreesMovingSiteTupleCoefficient, TorusFirstTreesPlanarRootedIndex.projectFullInputs,
      TorusFirstTreesPlanarRootedIndex.projectInputs] using h
  have htε := (Metric.tendsto_nhds.1 ht) ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp htε
  refine eventually_atTop.mpr ⟨K₀+N, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+N := ⟨n-N, by omega⟩
  refine ⟨hi m, ?_⟩
  change ∀ y, ‖term m y - limit‖ < ε
  intro y
  by_contra! hbad
  have hex : ∃ y : TorusFirstTreesMovingTwist, ε ≤ ‖term m y - limit‖ := ⟨y, hbad⟩
  have hchosen : ε ≤ ‖term m (select m) - limit‖ := by
    simpa only [select, dite_eq_left hex] using Classical.choose_spec hex
  have hm := hK₀ m (by omega)
  rw [dist_eq_norm] at hm
  exact (not_lt_of_ge hchosen) hm

end TiltedIsing.Impl.RG
