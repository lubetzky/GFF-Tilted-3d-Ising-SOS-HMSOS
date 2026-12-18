-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceGlobalGevrey
public import TiltedIsing.Impl.RG.DressedDispersionSourceTaylorBounds

import Mathlib.Tactic

/-!
# Physical shell prerequisites from the source family

This module derives the reflected minus differential and distinct moving centers needed for the
physical shell carrier (§5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]). Momentum periods
are integer-indexed as required by the source torus.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

noncomputable def sourceNegId : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  -ContinuousLinearMap.id ℝ (ℝ × ℝ)

/-- The real-linear minus differential, obtained by conjugating the plus differential after
reflecting local momentum (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalDispersionLinearMinusCLM (P : PhysicalDispersionSetup) :
    (ℝ × ℝ →L[ℝ] ℂ) :=
  (LinearMap.toContinuousLinearMap ↑Complex.conjLIE.toLinearEquiv).comp
    ((physicalDispersionLinearPlusCLM P).comp sourceNegId)

theorem physicalDispersionLinearMinusCLM_apply (P : PhysicalDispersionSetup)
    (q : ℝ × ℝ) :
    physicalDispersionLinearMinusCLM P q = physicalDispersionLinearMinus P q := by
  simp [physicalDispersionLinearMinusCLM, sourceNegId,
    physicalDispersionLinearPlusCLM_apply, physicalDispersionLinearMinus,
    physicalDispersionLinearPlus, Complex.conjLIE_apply]

theorem hasFDerivAt_reflectedConjugate
    (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (L : (ℝ × ℝ →L[ℝ] ℂ))
    (h : HasFDerivAt f L p)
    (hsym : ∀ k, f (-k) = star (f k)) :
    HasFDerivAt f
      (Complex.conjLIE.toContinuousLinearMap.comp
        (L.comp sourceNegId)) (-p) := by
  have hnegAt : HasFDerivAt sourceNegId sourceNegId (-p) :=
    sourceNegId.hasFDerivAt
  have hpre : HasFDerivAt (fun k => f (sourceNegId k))
      (L.comp sourceNegId) (-p) := by
    have hAt : HasFDerivAt f L (sourceNegId (-p)) := by
      simpa [sourceNegId] using h
    have hc := hAt.comp (-p) hnegAt
    have hbase : sourceNegId (-p) = p := by simp [sourceNegId]
    simpa [Function.comp_def, hbase] using hc
  have hpost := Complex.conjLIE.toContinuousLinearMap.hasFDerivAt.comp (-p) hpre
  have hsymm : f = fun k => star (f (sourceNegId k)) := by
    funext k
    have hs := hsym (sourceNegId k)
    have harg : -sourceNegId k = k := by simp [sourceNegId]
    simpa [harg] using hs
  rw [hsymm]
  simpa [Function.comp_def, Complex.conjLIE_apply] using hpost

/-- The moving plus and minus centers are distinct, by the already derived common torus
separation (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.physicalCenters_ne
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    physicalDispersionPlusCenter
        (dressedDispersionSourceFamilySetup F.toSourceFamily (F.sourceParameter y)) ≠
      physicalDispersionMinusCenter
        (dressedDispersionSourceFamilySetup F.toSourceFamily (F.sourceParameter y)) := by
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily (F.sourceParameter y)
  obtain ⟨δ, hδ, hsep⟩ := F.uniformZeroSeparation
  have hsep := hsep y
  have hcenters :
      physicalDispersionPlusCenter P =
        Complex.equivRealProd (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) ∧
      physicalDispersionMinusCenter P =
        Complex.equivRealProd (-dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) := by
    constructor <;> simp [P, DressedDispersionSourceFamilySmall.sourceParameter,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      physicalDispersionPoint, physicalDispersionPlusPoint,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      dressedDispersionFamilyChartPoint, Complex.equivRealProd]
  intro hEq
  have hsepCenter : δ ≤ momentumTorusDistance
      (physicalDispersionPlusCenter P) (physicalDispersionMinusCenter P) := by
    simpa [hcenters.1, hcenters.2] using hsep
  have hle : momentumTorusDistance
      (physicalDispersionPlusCenter P) (physicalDispersionPlusCenter P) ≤ 0 := by
    unfold momentumTorusDistance
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨m, n, rfl⟩
      exact momentumNorm_nonneg _
    · refine ⟨0, 0, ?_⟩
      norm_num [hEq, momentumNorm]
  have hsepZero : δ ≤ 0 := by
    have hEqP : physicalDispersionPlusCenter P = physicalDispersionMinusCenter P := by
      simpa [P] using hEq
    have hsepCenter' := hsepCenter
    rw [← hEqP] at hsepCenter'
    exact hsepCenter'.trans hle
  linarith [hδ]

end TiltedIsing.Impl.RG

