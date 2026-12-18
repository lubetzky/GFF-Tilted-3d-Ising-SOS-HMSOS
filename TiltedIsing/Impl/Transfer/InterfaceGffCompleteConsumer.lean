-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecodedRerootingHeights

/-! # The consumer of `InterfaceGffCompleteStatement`: rerooting by the decoded integer

Lemma 6.15 [`lem:physical-reconstruction`] ("a further vertical rerooting
by a decoded integer preserves local convergence to the correspondingly rerooted limit"),
Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`] (the finite-volume interface law is rooted by `S(0) = (T₃ I)(0) = 0`),
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`] (rerooting by the decoded integer `S(0)` instead of `φ(0)` gives
the original interface rooting).

From `InterfaceGffCompleteStatement` (local convergence of the `φ(0)=0`-rooted histories to `μ`,
jointly with the decoded integer) this file derives, for the same parameters, the local convergence
of the `S(0)=0`-rooted histories `interfacePhysicalHistoryLawSequence` to the rerooting `μS` of `μ`
by the decoded integer, and the local convergence of the `S(0)=0`-rooted height laws
`interfaceCanonicalRootedHeightLawSequence` to the sorting height of `μS`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge

/-- The canonical rooted height laws of the original interface model are the sorting heights of the
`S(0)=0`-rooted history laws: sorting preserves column heights and the root fixes `S(0)=0`. -/
theorem interfaceCanonicalRootedHeightLawSequence_eq_map {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) :
    interfaceCanonicalRootedHeightLawSequence U β Θ n =
      (interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n).map (interfacePhysicalHistoryHeight 0) := by
  have key : ∀ {n' Θ₁ Θ₂ : ℕ+} (E : PhysicalInterfaceRoot n' Θ₁ Θ₂ → ℝ),
      TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n' Θ₁ Θ₂)) E
        (fun I x => TiltedIsing.columnHeight I.1.1 x - TiltedIsing.columnHeight I.1.1 (0, 0)) β =
      (TiltedIsing.gibbsLaw (Set.univ : Set (PhysicalInterfaceRoot n' Θ₁ Θ₂)) E
        interfacePhysicalHistoryOfRoot β).map (interfacePhysicalHistoryHeight 0) := by
    intro n' Θ₁ Θ₂ E
    rw [gibbsLaw_map_of_measurable _ _ _ _ (measurable_interfacePhysicalHistoryHeight 0)]
    refine gibbsLaw_congr_obs _ _ β fun I _ => ?_
    obtain ⟨N, hN, _⟩ := I.1.2
    have hends2 : HasFiberEnds 2 I.1.1 := hasFiberEnds_of_tiltedConfigs n' Θ₁ Θ₂ N I.1.1 hN 2
    have h0 : TiltedIsing.columnHeight I.1.1 (0, 0) = 0 := I.2
    funext x
    simp only [Function.comp, interfacePhysicalHistoryHeight, interfacePhysicalHistoryOfRoot]
    simp only [Fin.val_zero, if_true]
    rw [interfaceColumnHeight_tetris_two hends2 x, h0]
    simp
  unfold interfaceCanonicalRootedHeightLawSequence interfacePhysicalHistoryLawSequence
  split_ifs with hn
  · exact key _
  · exact key _

/-- The body of `InterfaceGffCompleteStatement` at one perturbation `U` (for consumers that quantify
over `U` themselves, e.g. the Ising contour correction). -/
def InterfaceGffCompleteAt {C₀ : ℕ} (U : InterfacePerturbation C₀) : Prop :=
  ∀ K : Set (ℝ × ℝ), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
          ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
            ∃! μ : ProbabilityMeasure InterfacePhysicalHistory,
              InterfacePhysicalHistoryConvergesLocally
                (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n)
                (μ : Measure _) ∧
              InterfaceDecodedIntegerJointConvergence
                (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n)
                (μ : Measure _) ∧
              InterfacePhysicalHistoryStationaryErgodic μ ∧
              (∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory),
                InterfacePhysicalHistorySourceValid h ∧
                InterfacePhysicalHistoryRooted h ∧
                InterfaceTwoPhaseInfiniteEnds h.interface) ∧
              InterfacePhysicalHistoryMeanSlopes μ θ₁ θ₂ ∧
              ∃ (aU : ℝ) (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
                InterfaceDiagonalGffStatement aU AD Ld
                  (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)) ∧
                (∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
                  (∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), A x i = x i -
                    (physicalFaceDensities θ₁ θ₂ 0 * x 0 + physicalFaceDensities θ₁ θ₂ 1 * x 1)) ∧
                  TiltedIsing.HasGFFScalingLimit
                    (μ.map (interfacePhysicalHistoryHeight 0))
                    (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|) /
                      physicalFaceDensities θ₁ θ₂ 2)
                    (A.symm.trans Ld)) ∧
                ∀ M : ℕ+ → ℕ,
                  Tendsto (fun n : ℕ+ => (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
                  InterfacePhysicalHistoryConvergesLocally
                    (fun n => interfaceReferenceRootedHistoryBandLawSequence U β θ₁ θ₂ Θ M n)
                    (μ : Measure _)

/-- `InterfaceGffCompleteStatement` is `InterfaceGffCompleteAt` at every perturbation. -/
theorem interfaceGffCompleteStatement_iff_at :
    InterfaceGffCompleteStatement ↔ ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀),
      InterfaceGffCompleteAt U := Iff.rfl

/-- CONSUMER of `InterfaceGffCompleteStatement` (eq. (6.19) [`eq:palm-reference-slopes`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Theorem 6.4 [`thm:ising-gff-complete`]).  PROVEN UNDER FURTHER ASSUMPTIONS: the hypothesis is the Prop
`InterfaceGffCompleteStatement` (an open source contract), whose limit `μ` is rooted by `φ(0) = 0`.
Conclusion: for the same `β₀`, parameters and winding, with the same unique `μ`, its rerooting `μS`
by the decoded integer `S(0)` is the local limit of the `S(0) = 0`-rooted finite-volume histories,
its sorting height is the local limit of the original rooted height laws, and `μS`-almost surely the
sorting field is a graph configuration with `S(0) = 0`. -/
theorem interfaceSRooted_limit_of_gffComplete (hG : InterfaceGffCompleteStatement) :
    ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
          ∃ μ μS : ProbabilityMeasure InterfacePhysicalHistory,
            InterfacePhysicalHistoryConvergesLocally
              (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) (μ : Measure _) ∧
            InterfaceDecodedIntegerJointConvergence
              (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) (μ : Measure _) ∧
            (μS : Measure InterfacePhysicalHistory) =
              (μ : Measure InterfacePhysicalHistory).map interfaceHistoryRerootBySorting ∧
            InterfacePhysicalHistoryConvergesLocally
              (fun n => interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n) (μS : Measure _) ∧
            TiltedIsing.ConvergesLocally
              (fun n => interfaceCanonicalRootedHeightLawSequence U β Θ n)
              ((μS : Measure InterfacePhysicalHistory).map (interfacePhysicalHistoryHeight 0)) ∧
            (∀ᵐ h ∂(μS : Measure InterfacePhysicalHistory),
              IsGraphConfiguration h.sorting ∧
                TiltedIsing.columnHeight h.sorting (0, 0) = 0) := by
  intro C₀ U K hK
  obtain ⟨β₀, hβ₀, H⟩ := hG U K hK
  refine ⟨β₀, hβ₀, fun β hβ θ₁ θ₂ hθ Θ hΘ => ?_⟩
  obtain ⟨μ, ⟨hloc, hint, _, hae, _, _⟩, _⟩ := H β hβ θ₁ θ₂ hθ Θ hΘ
  refine ⟨μ, μ.map interfaceHistoryRerootBySorting, hloc, hint,
    ProbabilityMeasure.toMeasure_map _, ?_⟩
  have : ∀ n, IsZeroOrProbabilityMeasure (interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n) :=
    fun n => interfacePhysicalHistoryLawSequence_isZeroOrProbability U β θ₁ θ₂ Θ n
  have : ∀ n, IsZeroOrProbabilityMeasure
      (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) := fun n => by
    unfold interfaceReferenceRootedHistoryLawSequence
    infer_instance
  have : IsProbabilityMeasure (μ : Measure InterfacePhysicalHistory) := inferInstance
  have hS : ∀ n, interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n =
      ((interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n).map
        interfaceHistoryRerootBySorting) := fun n =>
    interfacePhysicalHistoryLawSequence_eq_reroot U β θ₁ θ₂ Θ n
  have hconv : InterfacePhysicalHistoryConvergesLocally
      (fun n => interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n)
      ((μ : Measure InterfacePhysicalHistory).map interfaceHistoryRerootBySorting) := by
    have := interfaceRerootBySorting_convergesLocally
      (fun n => interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n) (μ : Measure _) hloc hint
    simpa only [← hS] using this
  have hμgraph : ∀ᵐ h ∂(μ : Measure InterfacePhysicalHistory), IsGraphConfiguration h.sorting :=
    ae_graph_of_sourceValid _ (by filter_upwards [hae] with h hh using hh.1)
  have hμSgraph := ae_graph_rootedBySorting _ hμgraph
  have hμS' : ((μ.map interfaceHistoryRerootBySorting :
      ProbabilityMeasure InterfacePhysicalHistory) : Measure InterfacePhysicalHistory) =
      (μ : Measure InterfacePhysicalHistory).map interfaceHistoryRerootBySorting :=
    ProbabilityMeasure.toMeasure_map _
  rw [hμS']
  refine ⟨hconv, ?_, hμSgraph⟩
  have hht := interfaceSortingHeight_convergesLocally
    (fun n => interfacePhysicalHistoryLawSequence U β θ₁ θ₂ Θ n) _
    (fun n => interfacePhysicalHistoryLawSequence_ae_graph U β θ₁ θ₂ Θ n)
    (by filter_upwards [hμSgraph] with h hh using hh.1) hconv
  simpa only [← interfaceCanonicalRootedHeightLawSequence_eq_map U β θ₁ θ₂ Θ] using hht

/-!
## Statement

`interfaceSRooted_limit_of_gffComplete` (PROVEN UNDER FURTHER ASSUMPTIONS: premise
`hG : InterfaceGffCompleteStatement`, the open source contract of `thm:interface-gff-complete`).
Source: Lemma 6.15 [`lem:physical-reconstruction`] and the proof of Lemma 6.15 [`lem:physical-reconstruction`]; Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`].  Quantifier order: `{C₀} U K hK`, then the `β₀` and the
unique `μ` of `hG` (for every `β ≥ β₀`, `(θ₁,θ₂) ∈ K`, admissible winding `Θ`), then `μS`.
Conclusion: (i) the `φ(0)=0`-rooted histories converge locally to `μ` jointly with the decoded
integer (restated from `hG`); (ii) `μS = μ.map interfaceHistoryRerootBySorting`; (iii) the
`S(0)=0`-rooted histories `interfacePhysicalHistoryLawSequence` converge locally to `μS`
(`interfaceRerootBySorting_convergesLocally` plus the finite-volume identity
`interfacePhysicalHistoryLawSequence_eq_reroot`); (iv) the original rooted height laws
`interfaceCanonicalRootedHeightLawSequence` converge locally (`TiltedIsing.ConvergesLocally`) to the
sorting height of `μS` (`interfaceSortingHeight_convergesLocally`: the sorting field is a graph
configuration a.s. under the finite-volume laws, `tetris_vertical_graph`, and under `μ`, by the
source identities with fiber ends); (v) `μS`-a.s. the sorting field is a graph with `S(0) = 0`.
Constants: none.  Not covered: the band laws (rerooting needs the decoded-integer clause for the
band laws, which `InterfaceGffCompleteStatement` does not contain; K4 transfers the band limit by
the cutoff TV estimate).  The helper `interfaceRerootBySorting_convergesLocally` has no
source-specific premise: it needs only the two clauses of `InterfaceDecodedIntegerJointConvergence`.
-/

end TiltedIsing.Impl.Transfer

end
