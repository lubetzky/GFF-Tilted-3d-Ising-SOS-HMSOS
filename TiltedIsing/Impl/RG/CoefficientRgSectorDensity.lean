-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorTranslation
public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers
public import TiltedIsing.Impl.RG.InterfaceSectorOrientationMixing
import TiltedIsing.Impl.RG.CoefficientRgSectorCommonLimit
import TiltedIsing.Impl.Lozenge.TorusCardinality
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch

/-! # One-edge densities of the lifted exact-sector law -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge MeasureTheory Filter Topology
open scoped Classical BigOperators

noncomputable section

/-- The labelled orientation is preserved by lifting to the plane when
the quotient distinguishes the three neighbors. -/
theorem rgTorusPerfectMatchingToPeriodic_orientation {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T)
    (hinj : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (v : HexVertex) :
    (rgTorusPerfectMatchingToPeriodic M hinj).val v =
      rgTorusPerfectMatchingOrientationAt M (quotientHex (rgPeriodLattice T.basis) v) := by
  let N := rgTorusPerfectMatchingToHoneycomb M
  let q := quotientHex (rgPeriodLattice T.basis) v
  change N.orientation q = rgTorusPerfectMatchingOrientationAt M q
  exact hinj q (N.adjacent q).choose_spec.symm

/-- The plane law obtained from the exact count sector on a diagonal torus,
before applying the rooted-height or orientation observables. -/
@[expose] def coefficientRgDiagonalSectorPlaneMeasure
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (n Θ₁ Θ₂ : ℕ+) (T : RGTorusShape) (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂) :
    Measure PlaneHoneycombMatching :=
  ((coefficientRgSectorLaw F hβ hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk).map
    (fun M => Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M (by
      rw [hL]
      exact quotientNeighbor_injective_positive n Θ₁ Θ₂)))).toMeasure

/-- On the actual diagonal sector, the lifted one-edge probability equals
the count divided by the physical volume (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgDiagonalSectorPlaneMeasure_orientation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (n Θ₁ Θ₂ : ℕ+) (T : RGTorusShape) (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂)
    (x : HexCoord) (i : Fin 3) :
    (coefficientRgDiagonalSectorPlaneMeasure F hβ hξ n Θ₁ Θ₂ T hT hL hk).real
      {M | M.val (blackVertex x) = i} =
      (coefficientRgDiagonalCounts n Θ₁ Θ₂ i : ℝ) / torusArea n Θ₁ Θ₂ := by
  classical
  let q := quotientHex (rgPeriodLattice T.basis) (blackVertex x)
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Finite (HexCoord ⧸ rgPeriodLattice T.basis) :=
    Finite.of_injective (fun x => (x, true) : _ → QuotientHexVertex (rgPeriodLattice T.basis))
      (fun _ _ h => congrArg Prod.fst h)
  letI : Fintype (HexCoord ⧸ rgPeriodLattice T.basis) := Fintype.ofFinite _
  letI : Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _
  have hc : Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = torusArea n Θ₁ Θ₂ := by
    rw [← Nat.card_eq_fintype_card, hL]
    exact diagonalTorus_card n Θ₁ Θ₂
  let P := coefficientRgSectorLaw F hβ hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk
  let hinj : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    rw [hL]
    exact quotientNeighbor_injective_positive n Θ₁ Θ₂
  let f (M : RGTorusPerfectEdgeMatching T) :=
    Dimers.periodicMatchingToPlane (rgTorusPerfectMatchingToPeriodic M hinj)
  let E : Set PlaneHoneycombMatching := {M | M.val (blackVertex x) = i}
  have hE : MeasurableSet E :=
    (measurable_pi_apply x).comp measurable_interfaceSectorOrientationField
      (measurableSet_singleton i)
  have hor (M : RGTorusPerfectEdgeMatching T) :
      f M ∈ E ↔ rgTorusPerfectMatchingOrientationAt M q = i := by
    change (rgTorusPerfectMatchingToPeriodic M hinj).val (blackVertex x) = i ↔ _
    rw [rgTorusPerfectMatchingToPeriodic_orientation]
  change ((P.map f).toMeasure E).toReal = _
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hE, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [Set.indicator_apply, Set.mem_preimage, hor, apply_ite ENNReal.toReal,
      ENNReal.toReal_zero]
    rw [← hc]
    exact coefficientRgSectorLaw_blackSiteMarginal F hβ hξ T hT _ hk i q.1
  · intro M _
    simp only [Set.indicator_apply]
    split_ifs <;> simp [P.apply_ne_top]

/-- The lifted matching law gives the existing diagonal sector height law
under the rooted height observable (Theorem 5.1 [`thm:coefficient-rg`]). -/
theorem coefficientRgDiagonalSectorPlaneMeasure_map_matchingHeight
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (n Θ₁ Θ₂ : ℕ+) (T : RGTorusShape) (hT : T ∈ F.tori)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂) :
    (coefficientRgDiagonalSectorPlaneMeasure F hβ hξ n Θ₁ Θ₂ T hT hL hk).map
      matchingHeight = coefficientRgDiagonalSectorHeightMeasure F hβ hξ n Θ₁ Θ₂ T hT hL hk := by
  have hm : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun p => Transfer.hmsosMatchingHeight_continuous p).measurable
  rw [coefficientRgDiagonalSectorPlaneMeasure, PMF.toMeasure_map _ _ hm, PMF.map_comp]
  rfl

/-- The one-site density field of the sector subsequence argument holds
along every sequence of selected diagonal tori with positive limiting
winding ratios (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSelectedDiagonalSectorPlaneMeasure_density_limit
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    {n Θ₁ Θ₂ : ℕ+ → ℕ+} {θ₁ θ₂ : ℝ} (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (h : CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (hdiag : ∀ k, (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori)
    (hk : ∀ k, ∃ M : RGTorusPerfectEdgeMatching
        (coefficientRgSelectedDiagonalTorus F (n k) (Θ₁ k) (Θ₂ k) (hdiag k)),
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts (n k) (Θ₁ k) (Θ₂ k))
    (x : HexCoord) (i : Fin 3) :
    let P k := coefficientRgDiagonalSectorPlaneMeasure F hβ hξ (n k) (Θ₁ k) (Θ₂ k)
      (coefficientRgSelectedDiagonalTorus F (n k) (Θ₁ k) (Θ₂ k) (hdiag k))
      (coefficientRgSelectedDiagonalTorus_mem F (n k) (Θ₁ k) (Θ₂ k) (hdiag k))
      (coefficientRgSelectedDiagonalTorus_lattice F (n k) (Θ₁ k) (Θ₂ k) (hdiag k)) (hk k)
    Tendsto (fun k => (P k).real {M | M.val (blackVertex x) = i})
      atTop (𝓝 (coefficientRgDensity θ₁ θ₂ i)) := by
  intro P
  simp only [P, coefficientRgDiagonalSectorPlaneMeasure_orientation]
  exact coefficientRgDiagonalCount_div_volume_tendsto h₁ h₂ h i

end

end TiltedIsing.Impl.RG
