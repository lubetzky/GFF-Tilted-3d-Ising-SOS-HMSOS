-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorCylinderLimitBound
public import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalUniqueness
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalEqualDensity

/-! # Shared canonical response in the central-sector comparison -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology

/-- The central-sector and canonical source estimates use the same
finite-source observable when evaluated on the canonical PMF
(Theorem 5.39 [`thm:canonical-local-limit`]; eq. (5.56) [`eq:tuned-sector-source`]). -/
theorem coefficientRgCanonicalSourceMgf_eq_pmf
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A =
      coefficientRgPMFSourceMgf (coefficientRgCanonicalLaw F hβ hξ T hT w hne) E A := by
  classical
  unfold coefficientRgCanonicalSourceMgf coefficientRgPMFSourceMgf
  apply Finset.sum_congr (by ext M; simp)
  intro M _
  rfl

/-- If the canonical law at a fixed weight is the local limit along
every admissible cofinal sequence, any canonical-law witness at that
weight equals it (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCanonicalLaw_eq_of_cofinalCylinders
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    {w : LiquidHoneycombWeights} {ν ν' : StationaryErgodicLozengeLaw}
    (hν' : CoefficientRgCanonicalInfiniteVolumeLaw F hβ hξ w ν')
    (hν : ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ F.tori),
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop →
      ∃ hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)),
        ∀ (S : Finset HexVertex) (η : S → Fin 3),
          Tendsto (fun k => coefficientRgCanonicalCylinderMass
            (coefficientRgCanonicalLaw F hβ hξ (T k) (hT k) w (hne k)) S η) atTop
            (𝓝 (ν.measure.real {M | ∀ v : S, M.val v.val = η v}))) :
    ν' = ν := by
  obtain ⟨T, hT, hscale, hne, hlim⟩ := hν'
  obtain ⟨hne', hlim'⟩ := hν T hT hscale
  exact coefficientRgLozengeLaw_eq_of_orientationCylinder ν' ν fun S η =>
    tendsto_nhds_unique (hlim S η) (hlim' S η)

/-- The central-sector response and the canonical response may be
chosen independently for the same limiting law. Their equality on a
strict subdisc transfers the finite-sector MGF error to its cylinder
mass (eq. (5.56) [`eq:tuned-sector-source`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSectorCylinder_sub_limit_le_of_canonicalResponses
    {ι : Type} {l : Filter ι} [NeBot l] {T : RGTorusShape} {U : ι → RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T))
    (Q : ∀ k, PMF (RGTorusPerfectEdgeMatching (U k)))
    (hiP : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (hiQ : ∀ k v, Function.Injective (quotientNeighbor (rgPeriodLattice (U k).basis) v))
    {ν : StationaryErgodicLozengeLaw}
    (R R' : CoefficientRgBulkSourceResponseData ν)
    (S : Finset HexVertex) (η : S → Fin 3)
    {t a : ℝ} (ht : 0 < t) {b : ι → ℝ} (hb : Tendsto b l (𝓝 0))
    (htR : t < (R.sourceFunctional (coefficientRgCylinderSourceEdges S η)).radius)
    (htR' : t < (R'.sourceFunctional (coefficientRgCylinderSourceEdges S η)).radius)
    (hP : ∀ A : CoefficientRgFiniteSource (coefficientRgCylinderSourceEdges S η),
      ‖A‖ ≤ t → ‖coefficientRgPMFSourceMgf P _ A -
      Complex.exp ((R.sourceFunctional _).limit A)‖ ≤ a)
    (hQ : ∀ᶠ k in l, ∀ A : CoefficientRgFiniteSource (coefficientRgCylinderSourceEdges S η),
      ‖A‖ ≤ t → ‖coefficientRgPMFSourceMgf (Q k) _ A -
      Complex.exp ((R'.sourceFunctional _).limit A)‖ ≤ b k)
    (hlim : Tendsto (fun k => coefficientRgCanonicalCylinderMass (Q k) S η) l
      (𝓝 (ν.measure.real {M | ∀ v : S, M.val v.val = η v}))) :
    |coefficientRgCanonicalCylinderMass P S η -
      ν.measure.real {M | ∀ v : S, M.val v.val = η v}| ≤
      (2 : ℝ) ^ (coefficientRgCylinderSourceEdges S η).card * a /
        (Real.exp t - 1) ^ (coefficientRgCylinderSourceEdges S η).card := by
  apply coefficientRgCylinder_sub_limit_le_of_commonSourceMgf P Q hiP hiQ S η
    (fun A => Complex.exp ((R.sourceFunctional _).limit A)) ht hb hP _ hlim
  filter_upwards [hQ] with k hk
  intro A hA
  rw [R.limit_eq_on_common_disc R' _ A (hA.trans_lt htR) (hA.trans_lt htR')]
  exact hk A hA

end TiltedIsing.Impl.RG
