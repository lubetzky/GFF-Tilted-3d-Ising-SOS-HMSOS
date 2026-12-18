-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterComparison
public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion
import Mathlib.Tactic

/-! # The signed occurrence rows of the sourced outer UV endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The original endpoint words retain the order of the two occurrences
of each edge, the input slot and the original quotient coordinate. -/
@[expose] noncomputable def physicalTorusOuterWords
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) :=
  fun v => torusFirstTreesPatternWord (torusFirstTreesInputPattern (p v))

/-- A signed outer history starts at the original labelled injection,
then records its balanced choice, tree, contractions and outgoing
Fourier label assignment. -/
abbrev PhysicalTorusOuterHistory {T : RGTorusShape}
    (J : Finset (RGTorusEdgeOrbit T)) (k m : ℕ) :=
  Σ p : Fin k → TorusFirstTreesInput T J,
    TorusFirstStepBBFCoordinateIndex (d := m)
      (firstTreeInputWordFamily (physicalTorusOuterWords p))
      (fun j => (firstTreeInputSlotLabel (physicalTorusOuterWords p) j).2 != 0)

/-- The fast colour convention of the original outer site word. -/
@[expose] noncomputable def physicalTorusOuterWordVector {n : ℕ} (q : Fin n × Fin 2) :
    GeneratorSpace n :=
  if q.2 = 0 then whiteVector q.1 else blackVector q.1

/-- The labelled endpoint amplitude in the bare physical insertion.
The free-edge source factor is kept at its original input; the
connected factorial is supplied once for the whole tuple. -/
@[expose] noncomputable def physicalTorusOuterAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) (p : TorusFirstTreesInput T J) : ℂ :=
  torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
    (torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p *
      torusFirstTreesInputSourceFactor A p)

/-- Evaluate one actual outer row directly from its signed contraction,
before summing over any of the tuple or forest choices. This includes
the vacuum coordinate and applies with the reflected Fourier projection.
See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def physicalTorusOuterHistoryRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    {k m : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace m)
    (U : Finset (Fin (2*m))) (i : PhysicalTorusOuterHistory J k m) : ℂ :=
  let word := physicalTorusOuterWords i.1
  let label := firstTreeInputSlotLabel word
  ((k.factorial : ℂ)⁻¹ * ∏ v, physicalTorusOuterAmplitude D β ξ hT cut y A (i.1 v)) *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label)
      (L ∘ physicalTorusOuterWordVector ∘ label) U i.2

private theorem outerSiteInput_cumulant_coord
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    {k m : ℕ} [Nonempty (Fin k)]
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace m)
    (U : Finset (Fin (2*m))) (p : Fin k → TorusFirstTreesInput T J) :
    let word := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel word
    (monomialBasis m).coord U (gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (LinearMap.id.prod L)
        (physicalTorusOuterSiteInput D β ξ hT cut y A (p i)))) =
      (∏ v, physicalTorusOuterAmplitude D β ξ hT cut y A (p v)) *
        torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily word)
          (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label)
          (L ∘ physicalTorusOuterWordVector ∘ label) U := by
  intro word label
  let M := (LinearMap.id : GeneratorSpace _ →ₗ[ℂ] GeneratorSpace _).prod L
  have hvec :
      firstTreeOriginalFastVectors (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label) +
        (fun j => (0, (L ∘ physicalTorusOuterWordVector ∘ label) j)) = (M ∘ physicalTorusOuterWordVector) ∘ label := by
    funext j
    dsimp only [firstTreeOriginalFastVectors, Pi.add_apply, Function.comp_apply, physicalTorusOuterWordVector, M]
    by_cases h : (label j).2 = 0 <;> simp [h]
  have hin (i : Fin k) : ExteriorAlgebra.map M
      (physicalTorusOuterSiteInput D β ξ hT cut y A (p i)) =
        physicalTorusOuterAmplitude D β ξ hT cut y A (p i) •
          (firstTreeInputWordFamily word).insertion ((M ∘ physicalTorusOuterWordVector) ∘ label) i := by
    rw [firstTreeInputWordFamily_insertion]
    simp only [physicalTorusOuterSiteInput, physicalTorusOuterAmplitude, map_smul,
      map_list_prod, List.map_map, Function.comp_def, ExteriorAlgebra.map_apply_ι]
    rfl
  change (monomialBasis m).coord U (gaussianCovarianceJointCumulant C
    (fun i => ExteriorAlgebra.map M (physicalTorusOuterSiteInput D β ξ hT cut y A (p i)))) = _
  simp_rw [hin]
  rw [← hvec]
  exact torusFirstStep_cumulantCoordinate_eq_bbfSum C _ _ _ _ _ U _
    (firstTreeInputWordFamily_even word fun v =>
      torusFirstTreesPatternWord_length_even (torusFirstTreesInputPattern (p v)))

/-- Every positive order of the sourced outer logarithm is exactly the
sum of independent signed histories on that order. This equality uses
the original physical covariance and the actual outgoing Fourier map.
The empty outgoing monomial is covered by the same identity. -/
theorem physicalTorusOuterLogOrder_coord_hasSum_history
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (n : ℕ) (U : Finset (Fin (2*G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let A := torusFirstStepProjectSources T E X
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    let L := physicalTorusOuterSiteMap G O cut r out
    HasSum (physicalTorusOuterHistoryRow D β ξ hT cut G.twist (J := J) A (k := n+1) C L U)
      ((monomialBasis G.modes).coord U (physicalTorusOuterLogOrder D β ξ hT G S O cut r out X (n+1))) := by
  intro J A C L
  have : Nonempty (Fin (n+1)) := ⟨0⟩
  letI : Fintype (PhysicalTorusOuterHistory J (n+1) G.modes) := by
    unfold PhysicalTorusOuterHistory
    infer_instance
  convert hasSum_fintype (physicalTorusOuterHistoryRow D β ξ hT cut G.twist (J := J) A C L U) using 1
  change (monomialBasis G.modes).coord U
      (∑ p : Fin (n+1) → TorusFirstTreesInput T J, (((n+1).factorial : ℂ)⁻¹) •
        gaussianCovarianceJointCumulant C
          (fun i => ExteriorAlgebra.map (LinearMap.id.prod L)
            (physicalTorusOuterSiteInput D β ξ hT cut G.twist A (p i)))) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [outerSiteInput_cumulant_coord, torusFirstStep_bbfCoordinateSum_eq_tsum, tsum_fintype, ← mul_assoc,
    Finset.mul_sum]
  rfl

end TiltedIsing.Impl.RG.Packet3

