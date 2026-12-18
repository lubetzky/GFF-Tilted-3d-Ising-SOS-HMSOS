-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingOnSlopesCards
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledFramedReadout
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Producer route of the statement: the member form on the diagonal slices 

`WitnessSampledInsertionNumeratorFor`
(`TiltedIsing/Impl/Transfer/WitnessEndpointSampledFramedReadout.lean`), concluded from a seed by
`witnessSampledInsertionNumeratorFor_of_framedSeed`, is the statement for ONE slice `A`, in the
form of realized sampled members `M`. This file states the same predicate on the diagonal slices
`sl β` (`Packet6MovingMemberNumeratorOn`), proves that it gives the statement when the matched
member `z β ξ w` and the scalar `Δ β ξ w` are those of the realized members
(`packet6OneInsertionMovingRgBoundPremiseOnSlopes_of_memberNumerator`), and that for a constant
slice it is exactly the one (`packet6MovingMemberNumeratorOn_of_constantSlice`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- `WitnessSampledInsertionNumeratorFor`, with the fixed slice `A` replaced by the slice `sl β`
of each temperature (the constant `C` precedes `β`; the size cutoff `N` follows `β` and precedes
the slope, weight, member, torus, twist, anchor and insertion). -/
def Packet6MovingMemberNumeratorOn (sl : ℝ → RGAdmissible (ℝ × ℝ))
    (W : Set NormalizedLiquidWeight) (E : W → DressedDispersionSourceExactZeroFamily)
    (cut : W → TorusFirstStepCutoff) (P : JetFlowConstants) (a c : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (E w) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (E w)),
        Ready β hβ ξ hξ w M →
        let D := rgDressedFourierDispersion ((E w).physicalSetup M.param)
        let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
          P.ρ P.cΓ M.ultravioletScalar
        ∀ T (hT : T ∈ (sl β).tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
          ∃ S : LastModeMovingCoordinates T y,
            (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
              DressedSourceParameter G.s₀.val G.bStar) = ⟨(E w).toFast, M.param⟩ ∧
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
              (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
              HasBalancedMovingInsertionRepresentative (cut w) y S.family S.member a c x Q q →
                ‖witnessMovingUnnormalizedInsertion (sl β) β ξ T hT (cut w).cutoff.weights y
                  S.family S.member Q‖ ≤ C * q * rgDeletedDeterminantNormalization T D Δ

/-- For a constant slice `sl = fun _ => A` the diagonal predicate is the fixed-slice one
(the readiness predicate is transported along `hsl`, which changes no proof-irrelevant argument). -/
theorem packet6MovingMemberNumeratorOn_of_constantSlice
    (A : RGAdmissible (ℝ × ℝ)) (sl : ℝ → RGAdmissible (ℝ × ℝ)) (hsl : sl = fun _ => A)
    (W : Set NormalizedLiquidWeight) (E : W → DressedDispersionSourceExactZeroFamily)
    (cut : W → TorusFirstStepCutoff) (P : JetFlowConstants) (a c : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (E w) → Prop)
    (h : WitnessSampledInsertionNumeratorFor A W E cut P a c Ready) :
    Packet6MovingMemberNumeratorOn sl W E cut P a c
      (fun β hβ ξ hξ w M => Ready β (by subst hsl; exact hβ) ξ (by subst hsl; exact hξ) w M) := by
  subst hsl
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Conditional assembly (`_of_`): the diagonal member form gives the statement at `a`, for the
exact-zero family `E` (`fast w := (E w).toFast`), when the matched member `z β ξ w` and the scalar
`Δ β ξ w` are, at every `β`, slope `ξ : F.K` and weight `w`, those of a ready realized member. The
proof moves the balanced representative along the equality of sigma-pairs `⟨S.family, S.member⟩ =
⟨(E w).toFast, M.param⟩`, without any cast between types. -/
theorem packet6OneInsertionMovingRgBoundPremiseOnSlopes_of_memberNumerator
    (F : Family) (W : Set NormalizedLiquidWeight) (E : W → DressedDispersionSourceExactZeroFamily)
    (cut : W → TorusFirstStepCutoff) (P : JetFlowConstants) (a c : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange → ∀ ξ : ℝ × ℝ,
      ξ ∈ (F.D.slice β).parameterRange → ∀ w : W, LastModeSampledNormalizationMember (E w) → Prop)
    (z : ℝ → F.K → (w : W) → DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar)
    (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (hnum : Packet6MovingMemberNumeratorOn F.D.slice W E cut P a c Ready)
    (hsel : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
      (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : W),
      ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M ∧
        M.param = z β ξ w ∧
        Δ β ξ.val w.val.toLiquidHoneycombWeights =
          lastMode_sampledBulkScalar M.chart M.interaction M.history P.ρ P.cΓ M.ultravioletScalar) :
    Packet6OneInsertionMovingRgBoundPremiseOnSlopes F W (fun w => (E w).toFast) cut z Δ a c := by
  obtain ⟨C, hC, hev⟩ := hnum
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hsel] with β hβ hselβ
  dsimp only
  intro hmem
  obtain ⟨N, hN⟩ := hβ hmem
  refine ⟨N, ?_⟩
  intro ξ T hT hsize w y hy x q Q hQ
  have hξ : ξ.val ∈ (F.D.slice β).parameterRange :=
    (F.D.parameterRange_eq β).symm ▸ F.range ξ.2
  obtain ⟨M, hReady, hMz, hMΔ⟩ := hselβ hmem ξ hξ w
  obtain ⟨S, hSame, hS⟩ := hN ξ.val hξ w M hReady T hT hsize y hy
  have key : ∀ p : (Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar), p = ⟨(E w).toFast, M.param⟩ →
      (∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
        (Q : WitnessMovingRetainedAlgebra T y p.1 p.2),
        HasBalancedMovingInsertionRepresentative (cut w) y p.1 p.2 a c x Q q →
          ‖witnessMovingUnnormalizedInsertion (F.D.slice β) β ξ.val T hT (cut w).cutoff.weights y
            p.1 p.2 Q‖ ≤ C * q * rgDeletedDeterminantNormalization T
              (rgDressedFourierDispersion ((E w).physicalSetup M.param))
              (lastMode_sampledBulkScalar M.chart M.interaction M.history P.ρ P.cΓ
                M.ultravioletScalar)) →
      (∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
        (Q : WitnessMovingRetainedAlgebra T y (E w).toFast M.param),
        HasBalancedMovingInsertionRepresentative (cut w) y (E w).toFast M.param a c x Q q →
          ‖witnessMovingUnnormalizedInsertion (F.D.slice β) β ξ.val T hT (cut w).cutoff.weights y
            (E w).toFast M.param Q‖ ≤ C * q * rgDeletedDeterminantNormalization T
              (rgDressedFourierDispersion (sourceFastSetup (E w).toFast M.param))
              (Δ β ξ.val w.val.toLiquidHoneycombWeights)) := by
    intro p hp hp'
    subst hp
    intro x q Q hQ
    rw [hMΔ]
    exact hp' x q Q hQ
  have key2 : ∀ u : DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar,
      M.param = u →
      (∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
        (Q : WitnessMovingRetainedAlgebra T y (E w).toFast M.param),
        HasBalancedMovingInsertionRepresentative (cut w) y (E w).toFast M.param a c x Q q →
          ‖witnessMovingUnnormalizedInsertion (F.D.slice β) β ξ.val T hT (cut w).cutoff.weights y
            (E w).toFast M.param Q‖ ≤ C * q * rgDeletedDeterminantNormalization T
              (rgDressedFourierDispersion (sourceFastSetup (E w).toFast M.param))
              (Δ β ξ.val w.val.toLiquidHoneycombWeights)) →
      (∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
        (Q : WitnessMovingRetainedAlgebra T y (E w).toFast u),
        HasBalancedMovingInsertionRepresentative (cut w) y (E w).toFast u a c x Q q →
          ‖witnessMovingUnnormalizedInsertion (F.D.slice β) β ξ.val T hT (cut w).cutoff.weights y
            (E w).toFast u Q‖ ≤ C * q * rgDeletedDeterminantNormalization T
              (rgDressedFourierDispersion (sourceFastSetup (E w).toFast u))
              (Δ β ξ.val w.val.toLiquidHoneycombWeights)) := by
    intro u hu
    subst hu
    exact id
  exact key2 (z β ξ w) hMz (key ⟨S.family, S.member⟩ hSame hS) x q Q hQ

end

end TiltedIsing.Impl.RG.Weak51

