-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorComparison
public import TiltedIsing.Impl.RG.CoefficientRgSectorHeightFromOrientation
public import TiltedIsing.Impl.RG.CoefficientRgSectorWeightContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Source comparison along convergent tuned subsequences -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology

/-- Central-sector estimates along each selected winding sequence. The
finite PMF is the actual exact-count law, and each response represents
the canonical law at the selected logarithmic weights
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
structure CoefficientRgPrescribedSectorSourceInputsAt
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {θ₁ θ₂ : ℝ} {hξ : (θ₁, θ₂) ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP) : Prop where
  sources : ∀ s : CoefficientRgSelectedSectorSequence F θ₁ θ₂,
    ∃ u : ℕ+ → U, ∀ E : Finset CoefficientRgEdge,
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ k in atTop,
        let T := coefficientRgSelectedDiagonalTorus F (s.period k)
          (s.firstWinding k) (s.secondWinding k) (s.member k)
        let hT := coefficientRgSelectedDiagonalTorus_mem F (s.period k)
          (s.firstWinding k) (s.secondWinding k) (s.member k)
        let hL := coefficientRgSelectedDiagonalTorus_lattice F (s.period k)
          (s.firstWinding k) (s.secondWinding k) (s.member k)
        let counts := coefficientRgDiagonalCounts (s.period k) (s.firstWinding k) (s.secondWinding k)
        let hk := coefficientRgDiagonalSector_nonempty (s.period k) (s.firstWinding k)
          (s.secondWinding k) hL
        ∃ R : CoefficientRgBulkSourceResponseData (data.law (u k).val (u k).property),
          r ≤ (R.sourceFunctional E).radius ∧
          ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r →
            ‖coefficientRgPMFSourceMgf (coefficientRgSectorLaw F hβ hξ T hT counts hk) E A -
              Complex.exp ((R.sourceFunctional E).limit A)‖ ≤
              C * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)

/-- The selected torus records the physical linear scale of the
winding sequence (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSelectedDiagonalTorus_scale
    (F : RGAdmissible (ℝ × ℝ)) (n Θ₁ Θ₂ : ℕ+)
    (h : (n, Θ₁, Θ₂) ∈ F.diagonalTori) :
    (coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ h).scale = n :=
  (Classical.choose_spec (F.contains_diagonal (n, Θ₁, Θ₂) h)).2.1

/-- The central-sector source estimate and the uniform canonical
comparison imply the tuned-subsequence field for the prescribed sector.
The same compact chart supplies the pressure-uniqueness and mixing
fields (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgPrescribedSectorComparisonInputs_of_sourceComparisons
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {θ₁ θ₂ : ℝ} {hξ : (θ₁, θ₂) ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    {data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP}
    {rE CE : Finset CoefficientRgEdge → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hrE : ∀ E, 0 < rE E)
    {Ncan : Finset CoefficientRgEdge → ℕ}
    (hcomp : ∀ u : U, CoefficientRgCanonicalCylinderComparisonAt hβ hξ
      (data.weights u.val u.property) (data.law u.val u.property) rE CE Ncan κ)
    (hc : IsCompact U)
    (hsources : CoefficientRgPrescribedSectorSourceInputsAt data)
    (heq : ∀ v w (hv : v ∈ U) (hw : w ∈ U),
      (∀ i, lozengeOrientationDensity (data.law v hv) i =
        lozengeOrientationDensity (data.law w hw) i) → data.law v hv = data.law w hw)
    (hmix : ∀ v (hv : v ∈ U), HmsosMixingLozengeLaw (data.law v hv)) :
    CoefficientRgPrescribedSectorComparisonInputs data := by
  refine ⟨hc, ?_, heq, hmix⟩
  intro s
  dsimp only
  obtain ⟨u, hu⟩ := hsources.sources s
  refine ⟨fun k => (u k).val, Eventually.of_forall fun k => (u k).property, ?_⟩
  intro φ hφ v hv huv
  let T (k : ℕ+) := coefficientRgSelectedDiagonalTorus F (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hT (k : ℕ+) : T k ∈ F.tori := coefficientRgSelectedDiagonalTorus_mem F (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hL (k : ℕ+) : rgPeriodLattice (T k).basis =
      diagonalLattice (s.period k) (s.firstWinding k) (s.secondWinding k) :=
    coefficientRgSelectedDiagonalTorus_lattice F (s.period k)
      (s.firstWinding k) (s.secondWinding k) (s.member k)
  let counts (k : ℕ+) := coefficientRgDiagonalCounts (s.period k)
    (s.firstWinding k) (s.secondWinding k)
  let hk (k : ℕ+) := coefficientRgDiagonalSector_nonempty (s.period k) (s.firstWinding k)
    (s.secondWinding k) (hL k)
  let P (k : ℕ+) := coefficientRgSectorLaw F hβ hξ (T k) (hT k) (counts k) (hk k)
  have hi (k : ℕ+) : ∀ x, Function.Injective (quotientNeighbor (rgPeriodLattice (T k).basis) x) := by
    rw [hL k]
    exact quotientNeighbor_injective_positive _ _ _
  have hscale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop := by
    simpa only [T, coefficientRgSelectedDiagonalTorus_scale] using s.cofinal
  have hscaleR : Tendsto (fun k => ((T k).scale : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hscale
  let ψ (j : ℕ+) := (φ j.natPred).succPNat
  have hsucc : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop_atTop_of_monotone Nat.succPNat_strictMono.monotone
      fun n => ⟨n.natPred, (PNat.succPNat_natPred n).ge⟩
  have hpred : Tendsto PNat.natPred atTop atTop :=
    tendsto_atTop_atTop_of_monotone PNat.natPred_strictMono.monotone
      fun n => ⟨n.succPNat, (Nat.natPred_succPNat n).ge⟩
  have hψ : Tendsto ψ atTop atTop := hsucc.comp (hφ.tendsto_atTop.comp hpred)
  have huw : Tendsto (fun j => u (ψ j)) atTop (𝓝 (⟨v, hv⟩ : U)) :=
    tendsto_subtype_rng.mpr (huv.comp hpred)
  let lift (k : ℕ+) :=
    ((P k).map fun M => Dimers.periodicMatchingToPlane
      (rgTorusPerfectMatchingToPeriodic M (hi k))).toMeasure
  letI (j : ℕ+) : IsFiniteMeasure (lift (ψ j)) := by
    dsimp only [lift]
    infer_instance
  letI : IsProbabilityMeasure (data.law v hv).measure := (data.law v hv).probability
  change ConvergesLocally (fun j => (lift (ψ j)).map matchingHeight)
    ((data.law v hv).measure.map matchingHeight)
  apply coefficientRgHeight_convergesLocally_of_orientationCylinders
  intro S η
  let E := coefficientRgCylinderSourceEdges S η
  obtain ⟨r, C, hr, _, hR⟩ := hu E
  let t := min r (rE E) / 2
  have ht : 0 < t := half_pos (lt_min hr (hrE E))
  have htr : t < r := (half_lt_self (lt_min hr (hrE E))).trans_le (min_le_left _ _)
  have htE : t < rE E := (half_lt_self (lt_min hr (hrE E))).trans_le (min_le_right _ _)
  have hlc := coefficientRgCanonicalCylinder_continuous_of_uniformComparisons
    data hκ hcomp T hT hscale hi (fun k => ⟨(hk k).choose⟩) S η
  have hl := hlc.continuousAt.tendsto.comp huw
  let g (j : ℕ+) := (data.law (u (ψ j)).val (u (ψ j)).property).measure.real
    {M | ∀ v : S, M.val v.val = η v}
  have hdiff : Tendsto (fun j => coefficientRgCanonicalCylinderMass (P (ψ j)) S η - g j)
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun j => (2 : ℝ) ^ E.card *
        (C * Real.rpow ((T (ψ j)).scale : ℝ) (-1 / 2 : ℝ)) /
        (Real.exp t - 1) ^ E.card) atTop (𝓝 0) := by
      have ht' := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (hscaleR.comp hψ)
      simpa only [Real.rpow_eq_pow, neg_div, Function.comp_apply, mul_zero, zero_div] using
        ((ht'.const_mul C).const_mul ((2 : ℝ) ^ E.card)).div_const ((Real.exp t - 1) ^ E.card)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hψ.eventually hR] with j hj
    obtain ⟨R, hrR, hA⟩ := hj
    rw [Real.norm_eq_abs]
    exact (hcomp (u (ψ j))).compare T hT hscale hi (T (ψ j)) (P (ψ j)) (hi (ψ j))
      S η R t _ ht htE (htr.trans_le hrR) (fun A hAt => hA A (hAt.trans htr.le))
  have hlim : Tendsto (fun j => coefficientRgCanonicalCylinderMass (P (ψ j)) S η) atTop
      (𝓝 ((data.law v hv).measure.real {M | ∀ v : S, M.val v.val = η v})) := by
    have hg : Tendsto g atTop (𝓝 ((data.law v hv).measure.real {M | ∀ v : S, M.val v.val = η v})) := hl
    simpa only [sub_add_cancel, zero_add] using hdiff.add hg
  simpa only [coefficientRgCanonicalCylinderMass_eq_liftedMeasure (P _) (hi _) S η, lift]
    using hlim

end TiltedIsing.Impl.RG
