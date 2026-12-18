-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPositiveNodeEnvelope
public import TiltedIsing.Impl.RG.TorusFirstTreesKernelCriterion
public import TiltedIsing.Impl.RG.TorusFirstTreesReducedNodeFourierCoefficients
public import TiltedIsing.Impl.RG.TorusFirstTreesOccurrenceSupportComparison
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
import Mathlib.Tactic

/-! # Spatial occurrence activity for torus first-integration trees

The tree carrier is the weighted position-space `ℓ¹` envelope of the actual occurrence
kernels. The anchor is one external position; every other occurrence is summed in the quotient
position space with the source spatial weight. Fourier coordinates are used only in the separate
algebraic identification of the slow polynomial (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Grassmann

noncomputable local instance torusFirstTreesSpatialPatternDecidableEq (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _

/-- Position kernels of one torus pattern, indexed by its original black and white occurrences.
The coefficient is the source's scalar pattern coefficient; the kernels retain the occurrence
coordinates used by the weighted position-space norm. -/
structure TorusFirstTreesSpatialPatternData (T : RGTorusShape) where
  coefficient : RGTorusPattern T → ℂ
  blackKernel : ∀ (P : RGTorusPattern T), Fin (rgTorusPatternSize P) →
    (HexCoord ⧸ rgPeriodLattice T.basis) → ℂ
  whiteKernel : ∀ (P : RGTorusPattern T), Fin (rgTorusPatternSize P) →
    (HexCoord ⧸ rgPeriodLattice T.basis) → ℂ

/-- Canonical edge at an occurrence index in a pattern, using the pattern's finite-set order. -/
@[expose] noncomputable def torusFirstTreesSpatialPatternEdgeAt
    {T : RGTorusShape} (P : RGTorusPattern T)
    (i : Fin (rgTorusPatternSize P)) : RGTorusEdgeOrbit T := by
  let E : Type := {e : RGTorusEdgeOrbit T // e ∈ P.1}
  exact ((Fintype.equivFin E).symm
    (Fin.cast (by simp [E, rgTorusPatternSize]) i)).1

/-- The spatial occurrence data of the actual interaction pattern. Its coefficient is the
source-labelled interaction scalar. Each occurrence kernel is the corresponding actual twisted
external-leg kernel, translated to that occurrence's quotient endpoint. `jBlack` and `jWhite`
select the two physical external-leg kernels (`ζ_d` and `K ζ_d`) supplied by the source. -/
@[expose] noncomputable def torusFirstTreesActualSpatialPatternData
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (cutoff : TorusFirstStepCutoff)
    (phase : rgPeriodLattice T.basis → ℂ) (jBlack jWhite : Fin 2) :
    TorusFirstTreesSpatialPatternData T where
  coefficient P := torusFirstTreesPatternWordScalar D β ξ hT w y A P
  blackKernel P i := fun x =>
    torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
      cutoff.profile.toFun cutoff.cutoff.d.1 jBlack
      (x - (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1)
  whiteKernel P i := fun x =>
    torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
      cutoff.profile.toFun cutoff.cutoff.d.1 jWhite
      (x - (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1)

/-- The cutoff's fixed positive torus Gram constant selected by the compiled Gram theorem. -/
noncomputable def torusFirstTreesSpatialGramConstant (D : FirstIntegrationCutoff) : ℝ :=
  Classical.choose (torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope D)

theorem torusFirstTreesSpatialGramConstant_pos (D : FirstIntegrationCutoff) :
    0 < torusFirstTreesSpatialGramConstant D := by
  exact (Classical.choose_spec
    (torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope D)).1

/-- The source-weighted torus position-space `ℓ¹` cost of one occurrence kernel, anchored at
`root`. The summation is over every quotient position, with the twisted-torus distance weight. -/
@[expose] noncomputable def torusFirstTreesSpatialOccurrenceCost
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (a sourceWeight : ℝ) (root : (ℤ × ℤ) ⧸ Γ)
    (kernel : (ℤ × ℤ) ⧸ Γ → ℂ) : ℝ :=
  sourceWeight * ∑ x : (ℤ × ℤ) ⧸ Γ,
    Real.exp (a * Real.sqrt (infraredTorusDistance Γ (x - root))) * ‖kernel x‖

/-- A translated external kernel, when anchored at its occurrence center, has exactly the
weighted torus norm of the untranslated kernel. This is the coordinate change used by the
anchored occurrence activity. -/
theorem torusFirstTreesSpatialOccurrenceCost_translate_at_anchor
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (a sourceWeight : ℝ) (center : (ℤ × ℤ) ⧸ Γ)
    (kernel : (ℤ × ℤ) ⧸ Γ → ℂ) :
    torusFirstTreesSpatialOccurrenceCost Γ a sourceWeight center
        (fun x => kernel (x - center)) =
      sourceWeight * firstStepTorusWeightedNorm Γ a kernel := by
  unfold torusFirstTreesSpatialOccurrenceCost firstStepTorusWeightedNorm
  congr 1
  exact Equiv.sum_comp (Equiv.subRight center)
    (fun x => Real.exp (a * Real.sqrt (infraredTorusDistance Γ x)) * ‖kernel x‖)

/-- At the labelled black endpoint, the actual translated external occurrence kernel carries
exactly the weighted torus `ℓ¹` cost of the source's twisted external-leg periodization. -/
theorem torusFirstTreesActualBlackExternalCost_eq_torusKernelNorm
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (cutoff : TorusFirstStepCutoff)
    (phase : rgPeriodLattice T.basis → ℂ) (jBlack jWhite : Fin 2)
    (P : RGTorusPattern T) (i : Fin (rgTorusPatternSize P))
    (a sourceWeight : ℝ) :
    torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis)
        a sourceWeight
        (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
        ((torusFirstTreesActualSpatialPatternData D β ξ hT w y A cutoff phase
          jBlack jWhite).blackKernel P i) =
      sourceWeight * firstStepTorusWeightedNorm (rgPeriodLattice T.basis) a
        (torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
          cutoff.profile.toFun cutoff.cutoff.d.1 jBlack) := by
  change torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis)
      a sourceWeight
      (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
      (fun x => torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
        cutoff.profile.toFun cutoff.cutoff.d.1 jBlack
        (x - (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1)) = _
  exact torusFirstTreesSpatialOccurrenceCost_translate_at_anchor
    (rgPeriodLattice T.basis) a sourceWeight
    (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
    (torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
      cutoff.profile.toFun cutoff.cutoff.d.1 jBlack)

/-- The same exact anchored-cost identity for a white occurrence. -/
theorem torusFirstTreesActualWhiteExternalCost_eq_torusKernelNorm
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (cutoff : TorusFirstStepCutoff)
    (phase : rgPeriodLattice T.basis → ℂ) (jBlack jWhite : Fin 2)
    (P : RGTorusPattern T) (i : Fin (rgTorusPatternSize P))
    (a sourceWeight : ℝ) :
    torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis)
        a sourceWeight
        (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
        ((torusFirstTreesActualSpatialPatternData D β ξ hT w y A cutoff phase
          jBlack jWhite).whiteKernel P i) =
      sourceWeight * firstStepTorusWeightedNorm (rgPeriodLattice T.basis) a
        (torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
          cutoff.profile.toFun cutoff.cutoff.d.1 jWhite) := by
  change torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis)
      a sourceWeight
      (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
      (fun x => torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
        cutoff.profile.toFun cutoff.cutoff.d.1 jWhite
        (x - (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1)) = _
  exact torusFirstTreesSpatialOccurrenceCost_translate_at_anchor
    (rgPeriodLattice T.basis) a sourceWeight
    (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
    (torusFirstStepExternalKernel (rgPeriodLattice T.basis) phase w
      cutoff.profile.toFun cutoff.cutoff.d.1 jWhite)

/-- The actual black external occurrence cost is bounded by the planar weighted kernel norm,
uniformly over every unitary boundary character. -/
theorem torusFirstTreesActualBlackExternalCost_le_planar
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (cutoff : TorusFirstStepCutoff)
    (phase : rgPeriodLattice T.basis → ℂ) (jBlack jWhite : Fin 2)
    (P : RGTorusPattern T) (i : Fin (rgTorusPatternSize P))
    (sourceWeight a : ℝ) (hsource : 0 ≤ sourceWeight) (ha : 0 ≤ a)
    (hkernel : Summable (fun x : ℤ × ℤ =>
      firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w cutoff.profile.toFun
          (2 * cutoff.cutoff.d.1) jBlack x‖))
    (hphase : ∀ γ, ‖phase γ‖ = 1) :
    torusFirstTreesSpatialOccurrenceCost
        (rgPeriodLattice T.basis) a sourceWeight
        (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
        ((torusFirstTreesActualSpatialPatternData D β ξ hT w y A cutoff phase
          jBlack jWhite).blackKernel P i) ≤
      sourceWeight * firstStepPlanarWeightedNorm a
        (firstIntegrationExternalKernel w cutoff.profile.toFun
          (2 * cutoff.cutoff.d.1) jBlack) := by
  rw [torusFirstTreesActualBlackExternalCost_eq_torusKernelNorm]
  have hnorm := torusFirstStep_twistedKernel_weightedNorms
    (rgPeriodLattice T.basis) phase hphase a ha
    (firstIntegrationExternalKernel w cutoff.profile.toFun
      (2 * cutoff.cutoff.d.1) jBlack) hkernel
  apply mul_le_mul_of_nonneg_left _ hsource
  change firstStepTorusWeightedNorm (rgPeriodLattice T.basis) a
      (infraredTwistedPeriodization (rgPeriodLattice T.basis) phase
        (firstIntegrationExternalKernel w cutoff.profile.toFun
          (2 * cutoff.cutoff.d.1) jBlack)) ≤ _
  exact hnorm

/-- The actual white external occurrence cost has the same uniform planar bound. -/
theorem torusFirstTreesActualWhiteExternalCost_le_planar
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (cutoff : TorusFirstStepCutoff)
    (phase : rgPeriodLattice T.basis → ℂ) (jBlack jWhite : Fin 2)
    (P : RGTorusPattern T) (i : Fin (rgTorusPatternSize P))
    (sourceWeight a : ℝ) (hsource : 0 ≤ sourceWeight) (ha : 0 ≤ a)
    (hkernel : Summable (fun x : ℤ × ℤ =>
      firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w cutoff.profile.toFun
          (2 * cutoff.cutoff.d.1) jWhite x‖))
    (hphase : ∀ γ, ‖phase γ‖ = 1) :
    torusFirstTreesSpatialOccurrenceCost
        (rgPeriodLattice T.basis) a sourceWeight
        (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
        ((torusFirstTreesActualSpatialPatternData D β ξ hT w y A cutoff phase
          jBlack jWhite).whiteKernel P i) ≤
      sourceWeight * firstStepPlanarWeightedNorm a
        (firstIntegrationExternalKernel w cutoff.profile.toFun
          (2 * cutoff.cutoff.d.1) jWhite) := by
  rw [torusFirstTreesActualWhiteExternalCost_eq_torusKernelNorm]
  have hnorm := torusFirstStep_twistedKernel_weightedNorms
    (rgPeriodLattice T.basis) phase hphase a ha
    (firstIntegrationExternalKernel w cutoff.profile.toFun
      (2 * cutoff.cutoff.d.1) jWhite) hkernel
  apply mul_le_mul_of_nonneg_left _ hsource
  change firstStepTorusWeightedNorm (rgPeriodLattice T.basis) a
      (infraredTwistedPeriodization (rgPeriodLattice T.basis) phase
        (firstIntegrationExternalKernel w cutoff.profile.toFun
          (2 * cutoff.cutoff.d.1) jWhite)) ≤ _
  exact hnorm

/-- A weighted external occurrence at one position. The weight measures displacement from
the occurrence's own endpoint. -/
@[expose] noncomputable def torusFirstTreesSpatialOccurrenceValue
    (Γ : AddSubgroup HexCoord) (a sourceWeight : ℝ)
    (center : HexCoord ⧸ Γ) (kernel : HexCoord ⧸ Γ → ℂ)
    (x : HexCoord ⧸ Γ) : ℝ :=
  sourceWeight * (Real.exp (a * Real.sqrt (infraredTorusDistance Γ (x - center))) * ‖kernel x‖)

/-- Summing a pinned occurrence over its position recovers its full weighted cost. -/
theorem torusFirstTreesSpatialOccurrenceValue_sum
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (a sourceWeight : ℝ)
    (center : HexCoord ⧸ Γ) (kernel : HexCoord ⧸ Γ → ℂ) :
    (∑ x, torusFirstTreesSpatialOccurrenceValue Γ a sourceWeight center kernel x) =
      torusFirstTreesSpatialOccurrenceCost Γ a sourceWeight center kernel := by
  simp only [torusFirstTreesSpatialOccurrenceValue, torusFirstTreesSpatialOccurrenceCost,
    Finset.mul_sum]

/-- The external or Gram factor at one occurrence. A pinned occurrence contributes its
kernel value at the prescribed position and must be external. Every other occurrence may
be integrated or summed over its own external positions. -/
@[expose] noncomputable def torusFirstTreesSpatialLegFactor
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (a sourceWeight gram : ℝ) (center : HexCoord ⧸ Γ)
    (kernel : HexCoord ⧸ Γ → ℂ) (pin : Bool) (root : HexCoord ⧸ Γ) : ℝ :=
  if pin then torusFirstTreesSpatialOccurrenceValue Γ a sourceWeight center kernel root
  else torusFirstTreesSpatialOccurrenceCost Γ a sourceWeight center kernel + gram

/-- A sum over actual position assignments factors as one weighted cost per occurrence.
The option value `none` records a Gram leg. At the designated leg only `some root`
contributes, so its position is evaluated rather than summed. -/
theorem torusFirstTrees_sum_pinned_occurrence_assignments
    {ι : Type} [Fintype ι] (Γ : AddSubgroup HexCoord)
    [Fintype (HexCoord ⧸ Γ)] (a sourceWeight : ℝ) (gram : ι → ℝ)
    (center : ι → HexCoord ⧸ Γ) (kernel : ι → HexCoord ⧸ Γ → ℂ)
    (leg : ι) (root : HexCoord ⧸ Γ) :
    (∑ x : ι → Option (HexCoord ⧸ Γ), ∏ i,
      if i = leg ∧ x i ≠ some root then 0 else
        (x i).elim (gram i)
          (torusFirstTreesSpatialOccurrenceValue Γ a sourceWeight (center i) (kernel i))) =
      ∏ i, torusFirstTreesSpatialLegFactor Γ a sourceWeight (gram i) (center i)
        (kernel i) (decide (i = leg)) root := by
  let f (i : ι) (x : Option (HexCoord ⧸ Γ)) : ℝ :=
    if i = leg ∧ x ≠ some root then 0 else
      x.elim (gram i) (torusFirstTreesSpatialOccurrenceValue Γ a sourceWeight (center i) (kernel i))
  change (∑ x : ι → Option (HexCoord ⧸ Γ), ∏ i, f i (x i)) = _
  rw [← Fintype.prod_sum f]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [f]
  by_cases hi : i = leg
  · simp only [hi, true_and, decide_true, torusFirstTreesSpatialLegFactor, if_true]
    rw [Fintype.sum_option]
    simp [Finset.sum_ite_eq']
  · simp [hi, Fintype.sum_option, torusFirstTreesSpatialLegFactor,
      torusFirstTreesSpatialOccurrenceValue_sum, add_comm]

/-- Positive weighted spatial envelope for a slice with one specified external occurrence.
The sum type records white and black occurrences, respectively. The product uses the
factorized displacement weights of the external legs (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] noncomputable def torusFirstTreesSpatialPatternEnvelopeAt
    {T : RGTorusShape} (D : FirstIntegrationCutoff)
    (sourceWeight a : ℝ) (data : TorusFirstTreesSpatialPatternData T)
    (P : RGTorusPattern T)
    (leg : Fin (rgTorusPatternSize P) ⊕ Fin (rgTorusPatternSize P))
    (root : HexCoord ⧸ rgPeriodLattice T.basis) : ℝ :=
  ‖data.coefficient P‖ *
    ((∏ i, torusFirstTreesSpatialLegFactor (rgPeriodLattice T.basis) a sourceWeight
      (Real.sqrt (torusFirstTreesSpatialGramConstant D))
      (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
      (data.whiteKernel P i) (decide (leg = Sum.inl i)) root) *
    (∏ i, torusFirstTreesSpatialLegFactor (rgPeriodLattice T.basis) a sourceWeight
      (Real.sqrt (torusFirstTreesSpatialGramConstant D))
      (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
      (data.blackKernel P i) (decide (leg = Sum.inr i)) root))

/-- Rooted nonconstant spatial activity. The supremum specifies an external leg and its
position. The other external legs are summed in weighted position space. -/
@[expose] noncomputable def torusFirstTreesSpatialPatternActivity
    {T : RGTorusShape} (D : FirstIntegrationCutoff)
    (sourceWeight a : ℝ) (data : TorusFirstTreesSpatialPatternData T)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  ⨆ leg : Fin (rgTorusPatternSize P) ⊕ Fin (rgTorusPatternSize P),
    ⨆ root : HexCoord ⧸ rgPeriodLattice T.basis,
      ENNReal.ofReal (torusFirstTreesSpatialPatternEnvelopeAt D sourceWeight a data P leg root)

/-- The scalar in the actual occurrence word is the labelled coefficient multiplied by the
source activity on that pattern. This separates the source-marked factor from the coefficient
split used by the thin and fat node estimates (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTreesPatternWordScalar_eq_labelledCoefficient_mul_source
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    torusFirstTreesPatternWordScalar D β ξ hT w y A P =
      rgTorusLabelledCoefficient D β ξ hT w y P *
        rgTorusPatternSourceMultiplier P A := by
  unfold torusFirstTreesPatternWordScalar rgTorusLabelledCoefficient
    rgTorusPatternSourceMultiplier
  rw [List.prod_map_mul]
  have hsource :
      (P.1.toList.map (fun e => Complex.exp (A e))).prod =
        ∏ e ∈ P.1, Complex.exp (A e) := by
    rw [← List.prod_toFinset _ (Finset.nodup_toList P.1)]
    simp
  have hedge :
      (P.1.toList.map (rgBerezinEdgeCoefficient T w y)).prod =
        ∏ e ∈ P.1, rgBerezinEdgeCoefficient T w y e := by
    rw [← List.prod_toFinset _ (Finset.nodup_toList P.1)]
    simp
  rw [hsource]
  rw [hedge]
  ring

/-- The actual spatial occurrence scalar splits into the torus thin and fat labelled
coefficients, with the same source multiplier on both terms. The coefficient bounds are the
R2 clauses returned by `rgTorusLabelledCoefficient_bounds`; no mode-coordinate norm is involved.
(the proof of Theorem 5.15 [`thm:torus-first-step`].) -/
theorem torusFirstTreesPatternWordScalar_eq_thin_add_fat
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      torusFirstTreesPatternWordScalar D β ξ hT w y A P =
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P +
          rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P) *
            rgTorusPatternSourceMultiplier P A := by
  obtain ⟨C, _⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  have hsplit : rgTorusLabelledCoefficient D β ξ hT w y P =
      rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P +
        rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P := by
    unfold rgTorusLabelledCoefficient rgTorusLabelledThinCoefficient
      rgTorusLabelledFatCoefficient
    rw [C.torus_fat_part_definition T hT P]
    rw [C.torus_thin_part_definition T hT P]
    simp [rgSplitFatCoefficient]
    ring
  refine ⟨C, ?_⟩
  rw [torusFirstTreesPatternWordScalar_eq_labelledCoefficient_mul_source,
    hsplit]

/-! ## Actual source-marked thin/fat coefficient split

```lean
theorem torusFirstTreesPatternWordScalar_eq_thin_add_fat
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      torusFirstTreesPatternWordScalar D β ξ hT w y A P =
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P +
          rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P) *
            rgTorusPatternSourceMultiplier P A
```

- The coefficient certificate is constructed by `rgTorusLabelledCoefficient_bounds` from the
  torus coefficient split.
- The source multiplier is factored from the actual occurrence scalar and is common to thin
  and fat parts; its polydisc estimate remains the source-marked input.
- The conclusion is an algebraic identity of actual spatial occurrence coefficients, before
  any norm estimate or Fourier-coordinate comparison.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-- The finite torus partial-Wick sum with supplied external costs is bounded by the
positive occurrence envelope. -/
theorem torusFirstTrees_partialWick_le_spatialPatternEnvelopeAt
    {T : RGTorusShape} (D : FirstIntegrationCutoff)
    [Fintype ((ℤ × ℤ) ⧸ rgPeriodLattice T.basis)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    {q : ℕ} (black white : Fin q → ℤ × ℤ)
    (whiteExternal blackExternal : Fin q → ℝ)
    (hwhite : ∀ i, 0 ≤ whiteExternal i) (hblack : ∀ i, 0 ≤ blackExternal i) :
    torusFirstStepPartialWickContractionSum D
        (rgPeriodLattice T.basis) τ black white whiteExternal blackExternal ≤
      torusFirstTreesPositiveOccurrenceEnvelope
        (torusFirstTreesSpatialGramConstant D) whiteExternal blackExternal := by
  have hbound := (Classical.choose_spec
    (torusFirstTrees_partialWick_le_positiveOccurrenceEnvelope D)).2
  exact hbound (rgPeriodLattice T.basis) τ hτ black white
    whiteExternal blackExternal hwhite hblack

/-- Nonnegativity of each anchored weighted position-space occurrence cost. -/
theorem torusFirstTreesSpatialOccurrenceCost_nonneg
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (a sourceWeight : ℝ) (hsource : 0 ≤ sourceWeight)
    (root : (ℤ × ℤ) ⧸ Γ) (kernel : (ℤ × ℤ) ⧸ Γ → ℂ) :
    0 ≤ torusFirstTreesSpatialOccurrenceCost Γ a sourceWeight root kernel := by
  unfold torusFirstTreesSpatialOccurrenceCost
  apply mul_nonneg hsource
  exact Finset.sum_nonneg fun x hx => mul_nonneg (Real.exp_nonneg _)
    (norm_nonneg _)

/-- A pinned occurrence is bounded by its own full weighted sum, uniformly in the
prescribed position. -/
theorem torusFirstTreesSpatialOccurrenceValue_le_cost
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (a sourceWeight : ℝ)
    (hsource : 0 ≤ sourceWeight) (center : HexCoord ⧸ Γ) (kernel : HexCoord ⧸ Γ → ℂ)
    (root : HexCoord ⧸ Γ) :
    torusFirstTreesSpatialOccurrenceValue Γ a sourceWeight center kernel root ≤
      torusFirstTreesSpatialOccurrenceCost Γ a sourceWeight center kernel := by
  rw [← torusFirstTreesSpatialOccurrenceValue_sum]
  apply Finset.single_le_sum (f := torusFirstTreesSpatialOccurrenceValue Γ a sourceWeight
    center kernel)
  · intro x _
    unfold torusFirstTreesSpatialOccurrenceValue
    positivity
  · exact Finset.mem_univ root

/-- The positive occurrence product before pinning a leg. This bounds each spatial slice
and also bounds the all-integrated choice. -/
@[expose] noncomputable def torusFirstTreesSpatialCenteredEnvelope
    {T : RGTorusShape} (D : FirstIntegrationCutoff)
    (sourceWeight a : ℝ) (data : TorusFirstTreesSpatialPatternData T)
    (P : RGTorusPattern T) : ℝ :=
  ‖data.coefficient P‖ * firstNodeOccurrenceEnvelope
    (fun i => torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis)
      a sourceWeight (rgBerezinWhiteEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
      (data.whiteKernel P i))
    (fun _ => max 1 (Real.sqrt (torusFirstTreesSpatialGramConstant D)))
    (fun i => torusFirstTreesSpatialOccurrenceCost (rgPeriodLattice T.basis)
      a sourceWeight (rgBerezinBlackEndpoint (torusFirstTreesSpatialPatternEdgeAt P i)).1
      (data.blackKernel P i))
    (fun _ => max 1 (Real.sqrt (torusFirstTreesSpatialGramConstant D)))

/-- The pinned rooted activity is dominated by the positive occurrence product using each
external kernel's centered cost, uniformly in the choice and position of the root leg. -/
theorem torusFirstTreesSpatialPatternActivity_le_centeredEnvelope
    {T : RGTorusShape} (D : FirstIntegrationCutoff)
    (sourceWeight a : ℝ) (hsource : 0 ≤ sourceWeight)
    (data : TorusFirstTreesSpatialPatternData T) (P : RGTorusPattern T) :
    torusFirstTreesSpatialPatternActivity D sourceWeight a data P ≤
      ENNReal.ofReal (torusFirstTreesSpatialCenteredEnvelope D sourceWeight a data P) := by
  unfold torusFirstTreesSpatialPatternActivity
  refine iSup_le fun leg => iSup_le fun root => ENNReal.ofReal_le_ofReal ?_
  simp only [torusFirstTreesSpatialPatternEnvelopeAt, torusFirstTreesSpatialCenteredEnvelope,
    firstNodeOccurrenceEnvelope,
    firstNodeChoiceSum_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let Γ := rgPeriodLattice T.basis
  let gram := Real.sqrt (torusFirstTreesSpatialGramConstant D)
  have hgram : 0 ≤ gram := Real.sqrt_nonneg _
  have hn (center : HexCoord ⧸ Γ) (kernel : HexCoord ⧸ Γ → ℂ) (pin : Bool) :
      0 ≤ torusFirstTreesSpatialLegFactor Γ a sourceWeight gram center kernel pin root := by
    cases pin
    · exact add_nonneg
        (torusFirstTreesSpatialOccurrenceCost_nonneg Γ a sourceWeight hsource center kernel) hgram
    · change 0 ≤ torusFirstTreesSpatialOccurrenceValue Γ a sourceWeight center kernel root
      unfold torusFirstTreesSpatialOccurrenceValue
      positivity
  have hl (center : HexCoord ⧸ Γ) (kernel : HexCoord ⧸ Γ → ℂ) (pin : Bool) :
      torusFirstTreesSpatialLegFactor Γ a sourceWeight gram center kernel pin root ≤
        torusFirstTreesSpatialOccurrenceCost Γ a sourceWeight center kernel + max 1 gram := by
    cases pin
    · exact add_le_add_right (le_max_right 1 gram) _
    · exact (torusFirstTreesSpatialOccurrenceValue_le_cost Γ a sourceWeight hsource
          center kernel root).trans (le_add_of_nonneg_right (hgram.trans (le_max_right 1 gram)))
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun i _ => hn _ _ _) (fun i _ => hl _ _ _))
    (Finset.prod_le_prod₀ (fun i _ => hn _ _ _) (fun i _ => hl _ _ _))
    (Finset.prod_nonneg fun i _ => hn _ _ _)
    (Finset.prod_nonneg fun i _ => add_nonneg
      (torusFirstTreesSpatialOccurrenceCost_nonneg Γ a sourceWeight hsource _ _) (hgram.trans (le_max_right 1 gram)))

/-- The actual site-coordinate occurrence polynomial for one torus pattern, including its source
variation. Fourier coordinates are introduced only by the linear map in the algebraic identity
below. -/
@[expose] noncomputable def torusFirstTreesSpatialOccurrencePolynomial
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  IsNilpotent.exp (torusFirstTreesSourceVariation w y A) *
    rgInsertedPatternTerm D β ξ hT w y A P

/-- Before taking a norm, the actual all-mode convolution input is the site-coordinate
occurrence polynomial mapped through the actual Grassmann site-to-mode equivalence and then into
the fast/slow carrier. -/
theorem torusFirstTrees_spatialOccurrencePolynomial_fourierInput_eq
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T) :
    torusFirstTreesActualConvolutionPatternFourierInput
        D β ξ hT w y cutoff A P =
      ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift cutoff y)
        (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
          (torusFirstTreesSpatialOccurrencePolynomial D β ξ hT w y A P)) := by
  unfold torusFirstTreesActualConvolutionPatternFourierInput
    torusFirstTreesSpatialOccurrencePolynomial
  simp only [map_mul, map_smul,
    torusFirstTrees_actualFourier_patternOccurrenceInsertion,
    torusFirstTreesActualFourierPatternOccurrenceWord]

/-- Rooted support-tree bound directly on the spatial occurrence activity. The node-bounds
input is stated for this activity itself; no Fourier-mode coefficient norm is on the node route. -/
theorem torusFirstTrees_spatialOccurrenceSeries_rootedMajorant
    {T : RGTorusShape} (D : FirstIntegrationCutoff)
    (sourceWeight a : ℝ) (data : TorusFirstTreesSpatialPatternData T)
    (thin fat : RGTorusPattern T → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u : ℝ) (G δthin δfat : ℝ≥0∞)
    (hu : 0 < u)
    (hrow : ∀ x, (∑' z, edge x z) ≤ G)
    (hsmall : 4 * (G * (δthin + δfat) / ENNReal.ofReal u) < 1)
    (hfinite : δthin + δfat ≠ ⊤)
    (hnode : TorusFirstTreesThinFatNodeBounds
      (fun P => torusFirstTreesSpatialPatternActivity D sourceWeight a data P)
      thin fat (ENNReal.ofReal u) δthin δfat)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    firstTreePatternSeries rgTorusPatternSupport
        (fun P => torusFirstTreesSpatialPatternActivity D sourceWeight a data P) edge root ≤
          (δthin + δfat) /
            (1 - 4 * (G * (δthin + δfat) / ENNReal.ofReal u)) ∧
      firstTreePatternSeries rgTorusPatternSupport
        (fun P => torusFirstTreesSpatialPatternActivity D sourceWeight a data P) edge root ≠ ⊤ ∧
      firstTreePatternSeries rgTorusPatternSupport
          (fun P => torusFirstTreesSpatialPatternActivity D sourceWeight a data P) edge root =
        firstTreeLabelledSupportSeries
          (firstTreeSupportActivity rgTorusPatternSupport
            (fun P => torusFirstTreesSpatialPatternActivity D sourceWeight a data P)) edge root := by
  have hmajorant := torusFirstTrees_uniformRootedMajorant_of_spatialThinFat
    (fun P => torusFirstTreesSpatialPatternActivity D sourceWeight a data P)
    thin fat edge u G δthin δfat hu hrow hsmall hfinite hnode
  have hsupport := torusFirstTrees_actualOccurrenceSeries_eq_supportSeries
    (fun P => torusFirstTreesSpatialPatternActivity D sourceWeight a data P) edge root
  exact ⟨(hmajorant root).1, (hmajorant root).2, hsupport⟩

/-- The site-to-mode map identifies the actual slow reduced polynomial with the fast Gaussian
partial of the Fourier image of the spatial occurrence-word input. This is an identity of
polynomials and finite sums, and is deliberately separate from all norm estimates. -/
theorem torusFirstTrees_spatialOccurrencePolynomial_slowMode_image
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (cutoff : FirstIntegrationCutoff) (A : RGTorusEdgeOrbit T → ℂ)
    (P : RGTorusPattern T) :
    torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A {P} =
      firstStepGaussianConvolutionPartial
        (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
        (torusFirstTreesActualFastModeCovariance cutoff y)
        (ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift cutoff y)
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (torusFirstTreesSpatialOccurrencePolynomial D β ξ hT w y A P)) *
          ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift
            (n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
            (k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)))
            (bilinearExp (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
              (torusFirstTreesActualSlowModeKernel cutoff y))) :=
  calc
    torusFirstTreesActualConvolutionReducedNode D β ξ hT w y cutoff A {P} =
        firstStepGaussianConvolutionPartial
          (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
          (torusFirstTreesActualFastModeCovariance cutoff y)
          (torusFirstTreesActualConvolutionPatternFourierInput
            D β ξ hT w y cutoff A P *
            ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift
              (n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
              (k := Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)))
              (bilinearExp (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
                (torusFirstTreesActualSlowModeKernel cutoff y))) :=
      torusFirstTrees_actualConvolutionReducedNode_eq_occurrenceWordInput
        D β ξ hT w y cutoff A P
    _ = _ := by rw [torusFirstTrees_spatialOccurrencePolynomial_fourierInput_eq]

/-! ## Statements

### Spatial occurrence activity

Lean definition, verbatim: `torusFirstTreesSpatialPatternActivity` above.

- Pattern coefficient and occurrence kernels: `data` carries the source scalar coefficient and
 the original black and white position-space occurrence kernels.
- Source weight and spatial exponent: `sourceWeight` and `a` enter each weighted quotient
 `ℓ¹`-cost through `torusFirstTreesSpatialOccurrenceCost`.
- Anchor: the two suprema select one external occurrence and its position. Its kernel is
 evaluated there. Every other external occurrence is summed over quotient positions.
- Gram contribution: the positive occurrence envelope inserts the uniform torus Gram cost for
 every integrated occurrence.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
- `torusFirstTreesActualSpatialPatternData` instantiates the occurrence kernels by the actual
 twisted periodizations of the source external-leg kernels, translated to the labelled edge
 endpoints. Endpoint impulse kernels used by the site-to-mode identity are separately defined
 in `TorusFirstTreesReducedNodeFourierCoefficients`.

### Algebraic slow-mode identity

Lean statement, verbatim: `torusFirstTrees_spatialOccurrencePolynomial_fourierInput_eq` above.

- Site-space input: `torusFirstTreesSpatialOccurrencePolynomial` is the actual interaction
 insertion multiplied by the source variation, before Fourier coordinates are introduced.
- Fourier change: the right side applies the actual site-to-mode Grassmann equivalence, then the
 fast/slow field lift. This is equality in the finite exterior algebra.
- No norm comparison appears in this identification.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

Lean statement, verbatim: `torusFirstTrees_spatialOccurrencePolynomial_slowMode_image` above.

- The conclusion is an equality of finite-algebra polynomials before taking any norm.
- The transformed input is the occurrence-word input under the actual unfolded site-to-mode map.
- The fast Gaussian partial is applied once, leaving the slow quadratic polynomial in place.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG
