-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorCylinderLimitBound
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Cofinal matching laws from the finite-source comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology
open scoped ENNReal

/-- The probability of the plane lift of a finite torus matching law. -/
@[expose] noncomputable def hmsosCanonicalPlaneLift {T : RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T))
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v)) :
    ProbabilityMeasure PlaneHoneycombMatching :=
  ⟨(P.map fun M => Dimers.periodicMatchingToPlane
      (rgTorusPerfectMatchingToPeriodic M hi)).toMeasure, inferInstance⟩

private theorem orientationCylinder_isClopen (S : Finset HexVertex) (η : S → Fin 3) :
    IsClopen {M : PlaneHoneycombMatching | ∀ v : S, M.val v.val = η v} := by
  have he : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.val = η v} =
      (fun M : PlaneHoneycombMatching => S.restrict M.val) ⁻¹' {η} := by
    ext M
    simp [Finset.restrict, funext_iff]
  rw [he]
  exact (isClopen_discrete _).preimage (continuous_pi fun v =>
    (continuous_apply v.val).comp continuous_subtype_val)

private theorem exists_planeLift_subsequence
    (P : ℕ → ProbabilityMeasure PlaneHoneycombMatching) :
    ∃ (ν : ProbabilityMeasure PlaneHoneycombMatching) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 ν) := by
  have hraw := hmsosRawMatchingObservation_isClosedEmbedding
  letI : TopologicalSpace.MetrizableSpace PlaneHoneycombMatching :=
    hraw.isEmbedding.metrizableSpace
  letI : CompactSpace PlaneHoneycombMatching := ⟨hraw.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hraw.isClosed_range.isCompact)⟩
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    (isCompact_univ (X := ProbabilityMeasure PlaneHoneycombMatching)).tendsto_subseq
      (x := P) (fun _ => Set.mem_univ _)
  exact ⟨ν, φ, hφ, hlim⟩

/-- Real masses of clopen matching events pass through weak limits. -/
theorem hmsosPlaneLaw_tendsto_real_of_isClopen {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure PlaneHoneycombMatching}
    {ν : ProbabilityMeasure PlaneHoneycombMatching} {E : Set PlaneHoneycombMatching}
    (hlim : Tendsto P l (𝓝 ν)) (hE : IsClopen E) :
    Tendsto (fun k => ((P k : ProbabilityMeasure PlaneHoneycombMatching) :
      Measure PlaneHoneycombMatching).real E) l
      (𝓝 ((ν : Measure PlaneHoneycombMatching).real E)) := by
  letI : TopologicalSpace.MetrizableSpace PlaneHoneycombMatching :=
    hmsosRawMatchingObservation_isClosedEmbedding.isEmbedding.metrizableSpace
  have hcl := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim hE
  simpa only [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toReal, Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp hcl

/-- The positive plane lifts have a probability limit on a subsequence.
If their source MGFs approach one common functional, every cofinal
sequence has the same cylinder limits (§5.5.1 [`sec:bulk-sources`]).
The proof bounds the difference of cylinder masses by the sum of the
two finite-volume errors and sends both errors to zero. -/
theorem hmsosCanonicalCylinderLimit_of_sourceComparison
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (hne : ∀ T ∈ F.tori, Nonempty (RGTorusPerfectEdgeMatching T))
    (hi : ∀ T ∈ F.tori, ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (U : ℕ+ → RGTorusShape) (hU : ∀ k, U k ∈ F.tori)
    (hscaleU : Tendsto (fun k => ((U k).scale : ℕ)) atTop atTop)
    (Sbulk : ∀ E, CoefficientRgFiniteSource E → ℂ)
    (r C : Finset CoefficientRgEdge → ℝ) (hr : ∀ E, 0 < r E)
    (N : Finset CoefficientRgEdge → ℕ)
    (hcompare : ∀ (E : Finset CoefficientRgEdge) T (hT : T ∈ F.tori),
      N E ≤ (T.scale : ℕ) → ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
        ‖coefficientRgPMFSourceMgf
          (coefficientRgCanonicalLaw F hβ hξ T hT w (hne T hT)) E A -
          Complex.exp (Sbulk E A)‖ ≤ C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)) :
    ∃ (ν : ProbabilityMeasure PlaneHoneycombMatching) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k =>
        hmsosCanonicalPlaneLift
          (coefficientRgCanonicalLaw F hβ hξ (U (φ k).succPNat) (hU _) w (hne _ (hU _)))
          (hi _ (hU _))) atTop (𝓝 ν) ∧
      ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori),
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop →
        ∀ (S : Finset HexVertex) (η : S → Fin 3),
          Tendsto (fun k => coefficientRgCanonicalCylinderMass
            (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) w (hne _ (hT k))) S η)
            atTop (𝓝 ((ν : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v})) := by
  let P (T : RGTorusShape) (hT : T ∈ F.tori) :=
    coefficientRgCanonicalLaw F hβ hξ T hT w (hne T hT)
  obtain ⟨ν, φ, hφ, hlim⟩ := exists_planeLift_subsequence
    (fun k => hmsosCanonicalPlaneLift (P (U k.succPNat) (hU _)) (hi _ (hU _)))
  refine ⟨ν, φ, hφ, hlim, ?_⟩
  intro T hT hscaleT S η
  let V (k : ℕ) := U (φ k).succPNat
  let hV (k : ℕ) := hU (φ k).succPNat
  have hcof : Tendsto (fun k : ℕ => k.succPNat) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2
      ⟨b.val, fun k hk => hk.trans (Nat.le_succ k)⟩
  have hscaleV : Tendsto (fun k => ((V k).scale : ℕ)) atTop atTop :=
    hscaleU.comp (hcof.comp hφ.tendsto_atTop)
  have hmass : Tendsto (fun k => coefficientRgCanonicalCylinderMass (P (V k) (hV k)) S η)
      atTop (𝓝 ((ν : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v})) := by
    have hc := hmsosPlaneLaw_tendsto_real_of_isClopen hlim (orientationCylinder_isClopen S η)
    change Tendsto (fun k => ((hmsosCanonicalPlaneLift (P (V k) (hV k)) (hi _ (hV k))) :
      Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v})
        atTop (𝓝 ((ν : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v})) at hc
    simpa only [hmsosCanonicalPlaneLift, ProbabilityMeasure.coe_mk,
      ← coefficientRgCanonicalCylinderMass_eq_liftedMeasure] using hc
  let E := coefficientRgCylinderSourceEdges S η
  let error (t : RGTorusShape) := C E * (t.scale : ℝ) ^ (-(1 / 2) : ℝ)
  have herr {ι : Type} {l : Filter ι} {t : ι → RGTorusShape}
      (hs : Tendsto (fun k => ((t k).scale : ℕ)) l atTop) :
      Tendsto (fun k => error (t k)) l (𝓝 0) := by
    have hs' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs
    simpa only [error, Real.rpow_eq_pow, Function.comp_apply, mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hs').const_mul (C E))
  have hdiff : ∀ᶠ k in atTop, |coefficientRgCanonicalCylinderMass (P (T k) (hT k)) S η -
      (ν : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.val = η v}| ≤
      (2 : ℝ) ^ E.card * error (T k) / (Real.exp (r E) - 1) ^ E.card := by
    filter_upwards [hscaleT.eventually_ge_atTop (N E)] with k hk
    apply coefficientRgCylinder_sub_limit_le_of_commonSourceMgf (P (T k) (hT k))
      (fun j => P (V j) (hV j)) (hi _ (hT k)) (fun j => hi _ (hV j)) S η
      (fun A => Complex.exp (Sbulk E A)) (hr E) (herr hscaleV)
      (hcompare E _ (hT k) hk) ?_ hmass
    filter_upwards [hscaleV.eventually_ge_atTop (N E)] with j hj
    exact hcompare E _ (hV j) hj
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (((herr hscaleT).const_mul ((2 : ℝ) ^ E.card)).div_const
    ((Real.exp (r E) - 1) ^ E.card))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hdiff) (by simpa only [mul_zero, zero_div] using ht)

end TiltedIsing.Impl.Transfer

end
