-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgConditional
public import TiltedIsing.Impl.RG.RGMarkedEnvelopeBounds

/-! # -guarded coefficient RG with the marked envelope

The count and fatness clauses of condition (W), Definition 4.4 [`def:rg-witness`], apply to
the supports of the envelopes for the absolute insertion sum.
`RGMarkedEnvelopeBounds` is the record for these bounds. The tail estimate
and its transport use the marked family of that record.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

local instance coefficientRgEnvelopeVerticesFintype (T : RGTorusShape) :
    Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  exact Fintype.ofFinite _

local instance coefficientRgEnvelopeMatchingsFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-! ### The event and the slice records -/

/-- The marked-collection tail event `∃ W ∈ 𝒲_Λ : x ∈ S(W), |W| ≥ s, W ⊆ M` of conclusion (iii)
(Theorem 5.1 [`thm:coefficient-rg`]), for the marked family of a faithful (W) record (`it:rg-marked`, Definition 4.4 [`def:rg-witness`]). -/
def coefficientRgEnvelopeMarkedTailEvent {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} (marked : RGMarkedEnvelopeBounds F)
    {β : ℝ} (_hβ : β ∈ F.betaRange) {ξ : Ξ} (_hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) : Prop :=
  interactingWitnessEvent (marked.marked β ξ T hT) x s M.1

/-- A faithful condition (W) on every temperature slice (`it:rg-marked`, Definition 4.4 [`def:rg-witness`],
for the slices), with the two marked asymptotic controls of Definition 4.4 [`def:rg-witness`] holding
along the active slices `β ↦ (slice β)` at `β`. This is the counterpart of
`CoefficientRgMarkedFamily`. -/
structure CoefficientRgMarkedEnvelopeFamily (F : TemperatureIndexedFamily (ℝ × ℝ)) where
  slice : ∀ β : ℝ, RGMarkedEnvelopeBounds (F.slice β)
  epsilonMarked_tendsto_zero :
    Tendsto (fun β => (slice β).epsilonMarked β) atTop (𝓝 0)
  markedRadius_tendsto_top :
    Tendsto (fun β => (slice β).markedRadius β) atTop atTop

/-- The displayed estimate of conclusion (iii) of `thm:coefficient-rg` (Theorem 5.1 [`thm:coefficient-rg`]) at one
temperature slice, for the canonical laws at every weight of the fixed compact set `W` and every
slope of `K`, and for the prescribed-sector laws at the diagonal tori; the marked family is that of
a faithful (W) record. Identical to `CoefficientRgMarkedTailBound` except for the
premise class of `marked`. -/
def CoefficientRgMarkedEnvelopeTailBound
    (F : RGAdmissible (ℝ × ℝ))
    {β : ℝ} (hβ : β ∈ F.betaRange)
    (K : Set (ℝ × ℝ)) (hKsubset : K ⊆ F.parameterRange)
    (W : CoefficientRgCompactLiquidWeightSet)
    (marked : RGMarkedEnvelopeBounds F) (C c : ℝ) (n₀ : ℕ) : Prop :=
  (∀ T (hT : T ∈ F.tori), n₀ ≤ (T.scale : ℕ) →
    ∀ θ : ℝ × ℝ, (hθ : θ ∈ K) →
    ∀ w ∈ W.weights,
      ∃ hne : Nonempty (RGTorusPerfectEdgeMatching T),
        ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
          ∀ s : ℕ, 1 ≤ s →
            coefficientRgPMFEventMass
              (coefficientRgCanonicalLaw F hβ (hKsubset hθ) T hT w hne)
              (fun M => coefficientRgEnvelopeMarkedTailEvent marked hβ
                (hKsubset hθ) T hT x s M) ≤
                C * Real.exp (-c * max (s : ℝ) (F.fatSize β))) ∧
  (∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
    (hθ : (((Θ₁ : ℕ) : ℝ) / (n : ℕ),
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K) →
    (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori) →
    let θ : ℝ × ℝ := (((Θ₁ : ℕ) : ℝ) / (n : ℕ),
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
    let hξ : θ ∈ F.parameterRange := hKsubset hθ
    let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
    ∃ hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M =
        coefficientRgDiagonalCounts n Θ₁ Θ₂,
      ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
        ∀ s : ℕ, 1 ≤ s →
          coefficientRgPMFEventMass
            (coefficientRgSectorLaw F hβ hξ T
              (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
              (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk)
            (fun M => coefficientRgEnvelopeMarkedTailEvent marked hβ hξ T
              (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
              x s M) ≤ C * Real.exp (-c * max (s : ℝ) (F.fatSize β)))

/-- Conclusion (iii) of `thm:coefficient-rg` (Theorem 5.1 [`thm:coefficient-rg`]) and the proof of Theorem 5.1 [`thm:coefficient-rg`]
(§5.8 [`sec:rg-proof-completion`]), over the faithful condition (W). The compact slope set, the fixed
compact set of liquid weights and the marked family precede the constants `C, c` and the
temperature threshold `β₀`; the torus threshold `n₀ = n₀(β, K)` is chosen after `β`.
The bound is uniform in the root, the size threshold, the slope in `K` and the weight in `W`. -/
def CoefficientRgMarkedEnvelopeTailCompletionStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
    (hKrange : K ⊆ F.parameterRange) : Prop :=
  ∀ (W : CoefficientRgCompactLiquidWeightSet) (marked : CoefficientRgMarkedEnvelopeFamily F),
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
        ∃ n₀ : ℕ,
          CoefficientRgMarkedEnvelopeTailBound (F.slice β) hβ K
            (fun _ hp => coefficientRgSlopeMemSlice hKrange hp β) W
            (marked.slice β) C c n₀

/-- The proof of Theorem 5.1 [`thm:coefficient-rg`] (§5.8 [`sec:rg-proof-completion`]) over the faithful condition (W). -/
def CoefficientRgCompletionEnvelopeWitnessTailsStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
    (hKrange : K ⊆ F.parameterRange) : Prop :=
  CoefficientRgMarkedEnvelopeTailCompletionStatement F K hK hKrange

/-- The prescribed-sector, bulk response and diagonal height conclusions (i)–(ii)
of `thm:coefficient-rg` (Theorem 5.1 [`thm:coefficient-rg`]). -/
def CoefficientRgClausesOneTwo
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (hKrange : K ⊆ F.parameterRange) : Prop :=
  ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
   ∃ MP : CoefficientRgMatchedFlowParameters,
   ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
    ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
      ∃! ν : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw ν ∧
        (∀ i : Fin 3,
          lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
        CoefficientRgPrescribedSectorLocalLimit (F.slice β) hβ θ₁ θ₂
          (coefficientRgSlopeMemSlice hKrange hθ β) ν ∧
        ∃ weights : LiquidHoneycombWeights,
          CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
            (coefficientRgSlopeMemSlice hKrange hθ β) weights ν ∧
          (∃ response : CoefficientRgBulkSourceResponseData ν,
            response.C ≤ Cr ∧ s₀ ≤ response.s₀) ∧
          ∃ (aStar : ℝ) (dispersion : CoefficientRgMatchedLinearDispersion)
              (Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
            CoefficientRgMatchedDispersionAt (F.slice β) β hβ θ₁ θ₂
              (coefficientRgSlopeMemSlice hKrange hθ β) MP weights dispersion ∧
            HmsosDiagonalCovarianceParameters
              (hmsosDiagonalHeightLaw ν) aStar dispersion.AD Ld ∧
            TiltedIsing.HasGFFScalingLimit
              (hmsosDiagonalHeightLaw ν)
              (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld ∧
            HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw ν)
              (Real.sqrt (aStar / |LinearMap.det dispersion.AD.toLinearMap|)) Ld 1

/-- Statement (Definition 4.3 [`def:rg-admissible`]; Theorem 5.1 [`thm:coefficient-rg`]).
The compact slope set lies in the common parameter range and satisfies the diagonal-neighborhood
guard. Clauses (i)–(ii) use the prescribed sector and the same law, canonical weight and matched
dispersion. Clause (iii) is stated for the marked-envelope family and compact liquid weights,
with the torus threshold chosen after temperature. -/
def CoefficientRgEnvelopeStatement : Prop :=
  ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
      (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
      (hKrange : K ⊆ F.parameterRange),
    CoefficientRgContainsDiagonalTori F K →
      CoefficientRgClausesOneTwo F K hKrange ∧
        CoefficientRgMarkedEnvelopeTailCompletionStatement F K hK hKrange

/-- Conclusion (iii), over the faithful (W), from `CoefficientRgEnvelopeStatement`. -/
theorem CoefficientRgEnvelopeStatement.markedTail (h : CoefficientRgEnvelopeStatement)
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
    (hKrange : K ⊆ F.parameterRange) (hdiag : CoefficientRgContainsDiagonalTori F K) :
    CoefficientRgMarkedEnvelopeTailCompletionStatement F K hK hKrange :=
  (h F K hK hKrange hdiag).2

/-- Conclusions (i)–(ii) from `CoefficientRgEnvelopeStatement`. -/
theorem CoefficientRgEnvelopeStatement.clausesOneTwo (h : CoefficientRgEnvelopeStatement)
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
    (hKrange : K ⊆ F.parameterRange) (hdiag : CoefficientRgContainsDiagonalTori F K) :
    CoefficientRgClausesOneTwo F K hKrange :=
  (h F K hK hKrange hdiag).1

/-! ### Assembly from the completion steps -/

/-- Combine local-limit and height-GFF completion at a common inverse-temperature threshold
(the proof of Theorem 5.1 [`thm:coefficient-rg`]). -/
theorem coefficientRgClausesOneTwo_of_completionStatements
    [LinearOrder FieldOccurrence]
    (hlocal : ∀ F : TemperatureIndexedFamily (ℝ × ℝ),
      CoefficientRgCompletionLocalLimitStatement F)
    (hheight : CoefficientRgCompletionHeightGffStatement)
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
    (hKrange : K ⊆ F.parameterRange) (hdiag : CoefficientRgContainsDiagonalTori F K) :
    CoefficientRgClausesOneTwo F K hKrange := by
  rcases hlocal F K hK hKrange hdiag with ⟨Cr, s₀, hCr, hs₀, MP, βL, hβL, hlocalβ⟩
  rcases hheight F K hK hKrange hdiag MP with ⟨βH, _hβH, hheightβ⟩
  refine ⟨Cr, s₀, hCr, hs₀, MP, max βL βH, lt_max_of_lt_left hβL, ?_⟩
  intro β hβ hβrange θ₁ θ₂ hθ
  have hβL' : βL ≤ β := le_trans (le_max_left _ _) hβ
  have hβH' : βH ≤ β := le_trans (le_max_right _ _) hβ
  rcases hlocalβ β hβL' hβrange θ₁ θ₂ hθ with ⟨ν, hν, hνunique⟩
  rcases hν with ⟨hmix, hdensity, hsector, w, hcanonical, hresponse, dispersion, hdisp⟩
  rcases hheightβ β hβH' hβrange θ₁ θ₂ hθ ν hmix hdensity hsector w hcanonical
      dispersion hdisp with ⟨aStar, Ld, hcovariance, hGFF, hlocalSobolev⟩
  refine ⟨ν, ⟨hmix, hdensity, hsector, w, hcanonical, hresponse,
    aStar, dispersion, Ld, hdisp, hcovariance, hGFF, hlocalSobolev⟩, ?_⟩
  intro ν' hν'
  apply hνunique ν'
  rcases hν' with ⟨hmix', hdensity', hsector', w', hcanonical', hresponse',
    _aStar', dispersion', _Ld', hdisp', _⟩
  exact ⟨hmix', hdensity', hsector', w', hcanonical', hresponse', dispersion', hdisp'⟩

/-- Assemble `thm:coefficient-rg` over the faithful condition (W) from the four
completion-step Props, the witness-tail step being the one. Source: Theorem 5.1 [`thm:coefficient-rg`]; the proof of Theorem 5.1 [`thm:coefficient-rg`]. -/
theorem coefficientRgEnvelope_of_completionStatements
    [LinearOrder FieldOccurrence]
    (hfirst : CoefficientRgCompletionFirstIntegrationStatement)
    (hlocal : ∀ F : TemperatureIndexedFamily (ℝ × ℝ),
      CoefficientRgCompletionLocalLimitStatement F)
    (hheight : CoefficientRgCompletionHeightGffStatement)
    (hwitness : ∀ F K hK hKrange,
      CoefficientRgCompletionEnvelopeWitnessTailsStatement F K hK hKrange) :
    CoefficientRgEnvelopeStatement := by
  intro F K hK hKrange hdiag
  have _hfirstAvailable := hfirst
  exact ⟨coefficientRgClausesOneTwo_of_completionStatements hlocal hheight F K hK hKrange hdiag,
    hwitness F K hK hKrange⟩

/-! ### The estimate sees the record only through its marked family -/

/-- The tail event is the tail event of any `RGMarkedWitnessBounds` record with the same
marked family. -/
theorem coefficientRgEnvelopeMarkedTailEvent_iff_of_marked_eq {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} (E : RGMarkedEnvelopeBounds F) (O : RGMarkedWitnessBounds F)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (hm : E.marked β ξ T hT = O.marked β ξ T hT)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgEnvelopeMarkedTailEvent E hβ hξ T hT x s M ↔
      coefficientRgMarkedTailEvent O hβ hξ T hT x s M := by
  unfold coefficientRgEnvelopeMarkedTailEvent coefficientRgMarkedTailEvent
  rw [hm]

/-- Two faithful (W) records with the same marked family have the same displayed estimate. -/
theorem coefficientRgMarkedEnvelopeTailBound_congr_marked
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    (K : Set (ℝ × ℝ)) (hKsubset : K ⊆ F.parameterRange)
    (W : CoefficientRgCompactLiquidWeightSet)
    (E E' : RGMarkedEnvelopeBounds F)
    (hm : ∀ ξ T (hT : T ∈ F.tori), E.marked β ξ T hT = E'.marked β ξ T hT)
    (C c : ℝ) (n₀ : ℕ) :
    CoefficientRgMarkedEnvelopeTailBound F hβ K hKsubset W E C c n₀ ↔
      CoefficientRgMarkedEnvelopeTailBound F hβ K hKsubset W E' C c n₀ := by
  unfold CoefficientRgMarkedEnvelopeTailBound coefficientRgEnvelopeMarkedTailEvent
  simp only [hm]

/-- The estimate for a faithful (W) record is the estimate for any
`RGMarkedWitnessBounds` record with the same marked family: a proof of the displayed bound for the
marked family `𝒲_Λ` serves both. -/
theorem coefficientRgMarkedEnvelopeTailBound_iff_of_marked_eq
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    (K : Set (ℝ × ℝ)) (hKsubset : K ⊆ F.parameterRange)
    (W : CoefficientRgCompactLiquidWeightSet)
    (E : RGMarkedEnvelopeBounds F) (O : RGMarkedWitnessBounds F)
    (hm : ∀ ξ T (hT : T ∈ F.tori), E.marked β ξ T hT = O.marked β ξ T hT)
    (C c : ℝ) (n₀ : ℕ) :
    CoefficientRgMarkedEnvelopeTailBound F hβ K hKsubset W E C c n₀ ↔
      CoefficientRgMarkedTailBound F hβ K hKsubset W O C c n₀ := by
  unfold CoefficientRgMarkedEnvelopeTailBound CoefficientRgMarkedTailBound
    coefficientRgEnvelopeMarkedTailEvent coefficientRgMarkedTailEvent
  simp only [hm]

end

end TiltedIsing.Impl.RG

end

/-!
## Statement — `CoefficientRgMarkedEnvelopeTailCompletionStatement` and
## `CoefficientRgEnvelopeStatement` 

Source: Theorem 5.1 [`thm:coefficient-rg`] (conclusion (iii) of `thm:coefficient-rg`: "If a family
`𝒲_{𝒯_n}` additionally satisfies the marked-collection condition `it:rg-marked`, then, for all
sufficiently large tori, both the canonical laws at liquid weights in a fixed compact set and the
prescribed-sector laws satisfy `P(∃ W ∈ 𝒲_{𝒯_n} : x ∈ S(W), |W| ≥ s, W ⊂ M) ≤ C e^{-c max(s, B_β)}`.
The estimate is uniform in `x, s` and includes noncontractible witnesses."), Definition 4.4 [`def:rg-witness`]
(`it:rg-marked`), §5.8 [`sec:rg-proof-completion`] (the proof of Theorem 5.1 [`thm:coefficient-rg`]).

Lean statement (above, verbatim in the file): `CoefficientRgMarkedEnvelopeTailCompletionStatement F K
hK hKrange := ∀ W (marked: CoefficientRgMarkedEnvelopeFamily F), ∃ C c β₀, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
∀ β ≥ β₀, ∀ hβ, ∃ n₀, CoefficientRgMarkedEnvelopeTailBound (F.slice β) hβ K _ W (marked.slice β)
C c n₀`.

* Premise class (the only change against the `CoefficientRgMarkedTailCompletionStatement`):
 a family that additionally satisfies the marked-collection condition `it:rg-marked` of
 Definition 4.4 [`def:rg-witness`] is a value of
 `CoefficientRgMarkedEnvelopeFamily F`, i.e. a faithful `RGMarkedEnvelopeBounds (F.slice β)` on every
 slice (counts and fatness on the envelope supports `U`), with `ε'_β → 0`, `R'_β → ∞` along
 the active slices (Definition 4.4 [`def:rg-witness`]). It is a universally quantified premise of the conclusion, never
 an extra hypothesis of the theorem.
* Event: `coefficientRgEnvelopeMarkedTailEvent marked … x s M` is `interactingWitnessEvent
 (marked.marked β ξ T hT) x s M.1`, i.e. `∃ W ∈ 𝒲_Λ, x ∈ S(W), s ≤ |W|, W ⊆ M` (Theorem 5.1 [`thm:coefficient-rg`]).
* Quantifier order and constants, unchanged from the clause: `K` (compact slopes) and `F`
 first; `∀ W` (the fixed compact set of liquid weights, Theorem 5.1 [`thm:coefficient-rg`]) and `∀ marked` precede
 `C, c, β₀`; `C, c` do not depend on `β`; `n₀ = n₀(β, K)` after `β` ("for all sufficiently large
 tori"); uniform in `x`, `s ≥ 1`, the slope in `K` and the weight in `W`;
 noncontractible witnesses included (membership in `𝒲_Λ` does not see contractibility).
* `CoefficientRgEnvelopeStatement`: conclusions (i)–(ii) are `CoefficientRgClausesOneTwo`, which is
 stated in `CoefficientRgClausesOneTwo`.
* Assembly: `coefficientRgEnvelope_of_completionStatements` takes the four completion steps
 (the proof of Theorem 5.1 [`thm:coefficient-rg`]), the fourth being `CoefficientRgCompletionEnvelopeWitnessTailsStatement`. It is
 CONDITIONAL on all four; none of them is proved here.
* Transfer: `coefficientRgMarkedEnvelopeTailBound_iff_of_marked_eq` — the estimate for a record
 `E` equals the estimate for any `RGMarkedWitnessBounds` record `O` with the same marked
 family; `coefficientRgMarkedEnvelopeTailBound_congr_marked` — two faithful records with the same
 marked family give the same estimate. These are for the clause-(iii) ports; they do not
 identify the two premise classes.
-/
