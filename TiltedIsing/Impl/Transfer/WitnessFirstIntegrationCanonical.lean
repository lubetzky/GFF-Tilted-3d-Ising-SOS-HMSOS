-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEqualDegree
import Mathlib.Tactic

/-! # `eq:witness-insertion-smallness` for the exact kernel; the compositions without equal degree

`prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]) bounds `Q_{x,s}` in the torus norm `eq:single-insertion-norm`, taken "with the first-step kernel convention, summed field flavors and the reserve for two spatial moments of `lem:source-endpoints-localization`" (§5.6 [`sec:interacting-witnesses`]). The first step produces a definite kernel:
`witnessUnitSpatialKernel` (`Q_{x,s} = S_1 K₁`, `witnessFirstIntegrationQ_eq_unitSpatialOutput`).

* `WitnessFirstIntegrationCanonicalBound`: `eq:witness-insertion-smallness` (Proposition 5.46 [`prop:witness-first-integration`]) for that
  kernel, `‖K₁‖_{a,c;x} ≤ C e^{-c₁ max(s,B_β)}`, uniformly in the unit character, the torus, the
  generator labelling `out`, the triangle `x` and `s ≥ 1`. NOT proved here (the marked-node tree
  estimate, the proof of Proposition 5.46 [`prop:witness-first-integration`]).
* `WitnessSpatialPartitionUnit`: `E_C(e^Z)` is a unit for large `β`, `N` (discharged torus by torus from
  the finite first step by `witnessSpatialPartition_isUnit_of_finiteConclusion`).
* `witnessFirstIntegrationBalancedBound_of_canonical`: the canonical bound gives the balanced
  representative bound; the equal-degree hypothesis of Lemma 5.47 [`lem:one-insertion-rg`] is proved by
  `witnessUnitSpatialKernel_colourBalanced`.
* `witnessInsertionUniformBoundPinned_of_canonical`: the composition with `lem:one-insertion-rg`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-- `eq:witness-insertion-smallness` (Proposition 5.46 [`prop:witness-first-integration`]) for the exact first-step kernel `K₁` of
`Q_{x,s}`, with norm parameters `a, c` (the degree weight `c` is also the generator weight of the first
step, as in `torusFirstStep_actualKernelBound_of_finiteConclusion`). NOT proved here. -/
def WitnessFirstIntegrationCanonicalBound {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight) (cutOf : RgCutoffFamily Ξ)
    (a c : ℝ) : Prop :=
  ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
        ∀ (d : ℕ) (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          singleInsertionNorm out a c x
              (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs
                (cutOf β ξ T w.toLiquidHoneycombWeights y) y c out) ≤
            C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β))

/-- `eq:witness-insertion-smallness` in the source's form: "for some `a,c,c₁>0`, `‖Q_{x,s}‖_{a,c;x} ≤ Ce^{-c₁m₀}`" (Proposition 5.46 [`prop:witness-first-integration`]), the norm parameters existential. NOT proved here. -/
def WitnessFirstIntegrationCanonicalStatement {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight) (cutOf : RgCutoffFamily Ξ) :
    Prop :=
  ∃ a c : ℝ, 0 ≤ a ∧ 0 < c ∧ WitnessFirstIntegrationCanonicalBound D marked K cutOf a c

set_option backward.isDefEq.respectTransparency false in
/-- The spatial partition function `E_C(e^Z)` of the cutoff family is a unit for large `β` and `N`. -/
def WitnessSpatialPartitionUnit {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (cutOf : RgCutoffFamily Ξ) (c : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ), N ≤ (T.scale : ℕ) → IsUnitTwist y →
      ∀ (d : ℕ) (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        IsUnit (externalCovarianceFunctional
          (torusFirstTreesPhysicalSiteCovariance T (cutOf β ξ T w y).cutoff y)
          (NormedSpace.exp (witnessSpatialInteraction D β ξ hT (cutOf β ξ T w y) y c out)))

/-- Every torus admits a labelling of its vertices by `Fin (2d)`, `d` the number of cells. -/
theorem exists_quotientHexVertex_equiv (T : RGTorusShape) :
    ∃ d : ℕ, Nonempty (Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :=
  ⟨Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis),
    ⟨(Fintype.equivFinOfCardEq (by
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      change Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) = _
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm])).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical bound gives the balanced-representative bound: the representative is the exact
kernel `K₁`, which is colour balanced (`witnessUnitSpatialKernel_colourBalanced`). This proves
the equal-degree hypothesis of Lemma 5.47 [`lem:one-insertion-rg`]. Conditional helper: `h` (the source estimate),
`hunit` (invertibility of `E_C(e^Z)`), `hsep` (the cutoff separation of the first step). -/
theorem witnessFirstIntegrationBalancedBound_of_canonical {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight)
    (cutOf : RgCutoffFamily Ξ) (a c : ℝ) (hc : c ≠ 0)
    (hsep : ∀ β ξ T w y, 6 * (cutOf β ξ T w y).cutoff.d.1 <
      ‖liquidRootPlus (cutOf β ξ T w y).cutoff.weights -
        liquidRootMinus (cutOf β ξ T w y).cutoff.weights‖)
    (hunit : WitnessSpatialPartitionUnit D cutOf c)
    (h : WitnessFirstIntegrationCanonicalBound D marked K cutOf a c) :
    WitnessFirstIntegrationBalancedBound D marked K cutOf a c := by
  obtain ⟨C, c₁, hC, hc₁, hev⟩ := h
  refine ⟨C, c₁, hC, hc₁, ?_⟩
  filter_upwards [hev, hunit] with β hβW hβU hβ
  obtain ⟨N₁, hN₁⟩ := hβW hβ
  obtain ⟨N₂, hN₂⟩ := hβU
  refine ⟨max N₁ N₂, fun ξ hξ T hT hNT w hw y hy x s hs => ?_⟩
  obtain ⟨d, ⟨out⟩⟩ := exists_quotientHexVertex_equiv T
  set cut := cutOf β ξ T w.toLiquidHoneycombWeights y with hcut
  have hu := hN₂ ξ T hT w.toLiquidHoneycombWeights y ((le_max_right _ _).trans hNT) hy d out
  refine ⟨d, out, witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out, ?_, ?_, ?_⟩
  · exact (witnessFirstIntegrationQ_eq_unitSpatialOutput D marked β hβ ξ hξ T hT x s hs cut y c hc
      out (hsep _ _ _ _ _) hu).symm
  · exact witnessUnitSpatialKernel_colourBalanced D marked β hβ ξ hξ T hT x s hs cut y c out
  · exact hN₁ ξ hξ T hT ((le_max_left _ _).trans hNT) w hw y hy d out x s hs

set_option backward.isDefEq.respectTransparency false in
/-- The composition of the two source nodes with the exact kernel (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]): the canonical
`eq:witness-insertion-smallness` and `lem:one-insertion-rg` give the pinned composite
`WitnessInsertionUniformBoundPinned`, with `#equal-degree` discharged. CONDITIONAL helper: `hW`, `hO`
(the two source nodes), `hunit`, `hsep`, `hcutw` (the cutoff carries the weights). -/
theorem witnessInsertionUniformBoundPinned_of_canonical {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ) (cutOf : RgCutoffFamily Ξ)
    (hcutw : ∀ β ξ T w y, (cutOf β ξ T w y).cutoff.weights = w)
    (a c : ℝ) (hc : c ≠ 0)
    (hsep : ∀ β ξ T w y, 6 * (cutOf β ξ T w y).cutoff.d.1 <
      ‖liquidRootPlus (cutOf β ξ T w y).cutoff.weights -
        liquidRootMinus (cutOf β ξ T w y).cutoff.weights‖)
    (hunit : WitnessSpatialPartitionUnit D cutOf c)
    (hW : WitnessFirstIntegrationCanonicalBound D marked K cutOf a c)
    (hO : OneInsertionRgBound D K Dsp Δ cutOf a c) :
    WitnessInsertionUniformBoundPinned D marked K Dsp Δ := by
  refine witnessInsertionUniformBoundPinned_of_firstIntegration D marked K Dsp Δ cutOf hcutw ?_ a c
    (witnessFirstIntegrationBalancedBound_of_canonical D marked K cutOf a c hc hsep hunit hW) hO
  filter_upwards [hunit] with β hβ
  obtain ⟨N, hN⟩ := hβ
  refine ⟨N, fun ξ T hT w y hNT hy => ?_⟩
  obtain ⟨d, ⟨out⟩⟩ := exists_quotientHexVertex_equiv T
  rw [witnessZeroSourceOutput_eq_map D β ξ hT (cutOf β ξ T w y) y c hc out (hsep _ _ _ _ _)]
  exact (hN ξ T hT w y hNT hy d out).map (ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained
    (cutOf β ξ T w y) y (c / Real.sqrt (cutOf β ξ T w y).cutoff.d.1)
    (c * Real.sqrt (cutOf β ξ T w y).cutoff.d.1) out))

end

end TiltedIsing.Impl.Transfer
