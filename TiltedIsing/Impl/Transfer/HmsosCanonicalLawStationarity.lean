-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCofinal
import TiltedIsing.Impl.RG.CoefficientRgSectorTranslation
import TiltedIsing.Impl.RG.CoefficientRgSectorOrientationCount
import TiltedIsing.Impl.Transfer.InterfaceBaseFields
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Translation invariance of the canonical cofinal law -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology
open Dimers (translatePlaneMatching)

noncomputable section

private theorem canonicalLaw_translate {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (d : HexCoord ⧸ rgPeriodLattice T.basis)
    (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgCanonicalLaw F hβ hξ T hT w hne (rgTorusTranslateMatching T d M) =
      coefficientRgCanonicalLaw F hβ hξ T hT w hne M := by
  rw [coefficientRgCanonicalLaw_apply, coefficientRgCanonicalLaw_apply]
  simp only [coefficientRgCanonicalWeight, ← rgTorusPatternCompletion_translate_matching F hβ hξ hT d M]
  congr 2
  rw [show (rgTorusTranslateMatching T d M).val = M.1.map (rgTorusTranslateOrbit T d).toEmbedding
      from rfl, Finset.prod_map]
  rfl

/-- Translation invariance turns the expected orientation count into one
black-site marginal times the number of sites. -/
theorem hmsosCanonicalLaw_blackSiteMarginal
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) [Fintype (HexCoord ⧸ rgPeriodLattice T.basis)]
    [Fintype (RGTorusPerfectEdgeMatching T)] (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (i : Fin 3) (x : HexCoord ⧸ rgPeriodLattice T.basis) :
    let p := coefficientRgCanonicalLaw F hβ hξ T hT w hne
    (∑ M : RGTorusPerfectEdgeMatching T,
      if rgTorusPerfectMatchingOrientationAt M (x, true) = i then (p M).toReal else 0) *
      Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) =
        ∑ M : RGTorusPerfectEdgeMatching T,
          (p M).toReal * rgTorusPerfectMatchingOrientationCounts M i := by
  classical
  intro p
  let mass (y : HexCoord ⧸ rgPeriodLattice T.basis) : ℝ :=
    ∑ M : RGTorusPerfectEdgeMatching T,
      if rgTorusPerfectMatchingOrientationAt M (y, true) = i then (p M).toReal else 0
  have ht (y : HexCoord ⧸ rgPeriodLattice T.basis) : mass y = mass x := by
    symm
    let d := y - x
    have hd : x + d = y := by dsimp [d]; abel
    unfold mass
    apply Fintype.sum_equiv (rgTorusTranslateMatching T d)
    intro M
    rw [← hd, rgTorusTranslateMatching_orientation_black]
    exact congrArg (fun u : ENNReal => if rgTorusPerfectMatchingOrientationAt M (x, true) = i
      then u.toReal else 0) (canonicalLaw_translate F hβ hξ hT w hne d M).symm
  have hsum : (∑ y, mass y) = ∑ M : RGTorusPerfectEdgeMatching T,
      (p M).toReal * rgTorusPerfectMatchingOrientationCounts M i := by
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro M _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← rgTorusPerfectMatchingOrientationCounts_eq_black_sites, mul_comm]
  simpa only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hsum

private theorem continuous_matchingTranslate (d : HexCoord) :
    Continuous (translatePlaneMatching d) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun v => (continuous_apply (translateHex (-d) v)).comp continuous_subtype_val

private theorem planeLift_translate {T : RGTorusShape}
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (d : HexCoord) (M : RGTorusPerfectEdgeMatching T) :
    Dimers.periodicMatchingToPlane
      (rgTorusPerfectMatchingToPeriodic (rgTorusTranslateMatching T (QuotientAddGroup.mk d) M) hi) =
      translatePlaneMatching d (Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M hi)) := by
  apply matching_ext_of_black
  funext x
  let q : HexCoord →+ HexCoord ⧸ rgPeriodLattice T.basis := QuotientAddGroup.mk' _
  change (rgTorusPerfectMatchingToPeriodic
      (rgTorusTranslateMatching T (q d) M) hi).val (blackVertex x) =
    (rgTorusPerfectMatchingToPeriodic M hi).val (blackVertex (x - d))
  rw [rgTorusPerfectMatchingToPeriodic_orientation, rgTorusPerfectMatchingToPeriodic_orientation]
  have hx : q (x - d) + q d = q x := by rw [← map_add, sub_add_cancel]
  change rgTorusPerfectMatchingOrientationAt _ (q x, true) =
    rgTorusPerfectMatchingOrientationAt M (q (x - d), true)
  rw [← hx, rgTorusTranslateMatching_orientation_black]

/-- Lifting the positive canonical PMF to plane matchings gives a
translation-invariant measure at each admitted size (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalPlaneLift_map_translate {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ}
    (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) (d : HexCoord) :
    let P := hmsosCanonicalPlaneLift (coefficientRgCanonicalLaw F hβ hξ T hT w hne) hi
    (P : Measure PlaneHoneycombMatching).map (translatePlaneMatching d) =
      (P : Measure PlaneHoneycombMatching) := by
  classical
  intro P
  let p := coefficientRgCanonicalLaw F hβ hξ T hT w hne
  let e := rgTorusTranslateMatching T (QuotientAddGroup.mk d)
  let lift (M : RGTorusPerfectEdgeMatching T) :=
    Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M hi)
  change (p.map lift).toMeasure.map (translatePlaneMatching d) = (p.map lift).toMeasure
  rw [PMF.toMeasure_map _ _ (continuous_matchingTranslate d).measurable, PMF.map_comp]
  have hcomp : translatePlaneMatching d ∘ lift = lift ∘ e := by
    funext M
    exact (planeLift_translate hi d M).symm
  have he : p.map e = p := by
    ext M
    rw [PMF.map_apply]
    have hmem : e (e.symm M) = M := e.apply_symm_apply _
    have hs (N : RGTorusPerfectEdgeMatching T) : M = e N ↔ N = e.symm M := by
      rw [← e.symm_apply_eq, eq_comm]
    simp_rw [hs]
    rw [tsum_eq_single (e.symm M)]
    · simp only [ite_true]
      have hh : p (e (e.symm M)) = p (e.symm M) :=
        canonicalLaw_translate F hβ hξ hT w hne (QuotientAddGroup.mk d) (e.symm M)
      rwa [hmem, eq_comm] at hh
    · intro N hN
      simp [hN]
  rw [hcomp, ← PMF.map_comp, he]

/-- The cofinal matching probability inherits every lattice translation
from the finite canonical measures (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalPlaneLimit_map_translate_of_tendsto {Ξ ι : Type}
    [TopologicalSpace Ξ] {l : Filter ι} [NeBot l] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (T : ι → RGTorusShape) (hT : ∀ k, T k ∈ F.tori)
    (hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)))
    (hi : ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) v))
    (ν : ProbabilityMeasure PlaneHoneycombMatching)
    (hlim : Tendsto (fun k => hmsosCanonicalPlaneLift
      (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) w (hne k)) (hi k)) l (𝓝 ν))
    (d : HexCoord) :
    (ν : Measure PlaneHoneycombMatching).map (translatePlaneMatching d) =
      (ν : Measure PlaneHoneycombMatching) := by
  letI : TopologicalSpace.MetrizableSpace PlaneHoneycombMatching :=
    hmsosRawMatchingObservation_isClosedEmbedding.isEmbedding.metrizableSpace
  let P (k : ι) := hmsosCanonicalPlaneLift
    (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) w (hne k)) (hi k)
  have hc := continuous_matchingTranslate d
  have ht := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp hlim
  have he (k : ι) : (P k).map (translatePlaneMatching d) = P k := by
    apply Subtype.ext
    exact hmsosCanonicalPlaneLift_map_translate F hβ hξ _ (hT k) w (hne k) (hi k) d
  have hν := tendsto_nhds_unique (ht.congr' (Eventually.of_forall he)) hlim
  exact congrArg (fun Q : ProbabilityMeasure PlaneHoneycombMatching =>
    (Q : Measure PlaneHoneycombMatching)) hν

end
end TiltedIsing.Impl.Transfer
end
