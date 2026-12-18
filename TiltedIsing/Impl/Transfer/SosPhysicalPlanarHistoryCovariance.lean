-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryGrowingCharts

/-! # Annealed locality of bounded SOS code observables -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical NNReal
noncomputable section

local instance sosHistoryCovarianceInstance1 {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- A real observable of a normalized coded list, evaluated on the
complete history gas at the specified reference. -/
def sosHistoryRadiusCodeObservable {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (charts : SosPhysicalHistoryChartSystem n a b β ρ o)
    (A : Finset HexVertex)
    (f : RootingVolumeTorusTiling n a b → SosPlanarHistoryObservation → ℝ)
    (M : RootingVolumeTorusTiling n a b) (X : Finset (SosPhysicalImageComponent B M)) : ℝ :=
  let φ := sosPhysicalImageReference M
  let hφ := sosPhysicalImageReference_monotone M
  let A' := A.image (quotientHex (diagonalLattice n a b))
  f M ((charts M).normalizedObservation hφ B (localTypeList (sosObservedComponentTypes B φ hφ A') X))

/-- The full-type list entering the code is exactly the type set used by
the source covariance bound. -/
theorem sosHistoryRadiusCodeObservable_local {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    (B : SosEnlargedCoefficientScales n a b β)
    (charts : SosPhysicalHistoryChartSystem n a b β ρ o)
    (A : Finset HexVertex)
    (f : RootingVolumeTorusTiling n a b → SosPlanarHistoryObservation → ℝ)
    (M : RootingVolumeTorusTiling n a b) :
    ObservableOn (G := sosOverlapGasCarrier B (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M))
      (sosObservedComponentTypes B (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M) (A.image (quotientHex (diagonalLattice n a b))))
      (sosHistoryRadiusCodeObservable B charts A f M) := by
  intro X Y h
  unfold sosHistoryRadiusCodeObservable
  dsimp only
  apply congrArg (fun L => f M ((charts M).normalizedObservation (sosPhysicalImageReference_monotone M) B L))
  apply Finset.ext
  intro d
  simp only [localTypeList, Finset.mem_filter]
  exact Set.ext_iff.mp h d

/-- The source annealed conditional-covariance estimate applies to
every pair of bounded normalized code observables in separated
windows, Proposition 6.18 [`prop:sos-conditional-locality`]. -/
theorem sosHistoryRadiusCode_annealedCovariance_of_source
    (hlocal : SosConditionalLocalityStatement) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀,
      ∃ hβ : sosKernelTemperatureThreshold ≤ β, ∃ N : ℕ,
      ∀ n a b : ℕ+, N ≤ (n : ℕ) →
        ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n a b β)
          (ρ σ : ℝ) (o p : DiagonalPoint)
          (charts : SosPhysicalHistoryChartSystem n a b β ρ o)
          (charts' : SosPhysicalHistoryChartSystem n a b β σ p)
          (A W : Finset HexVertex) (r : ℝ≥0),
        SosTriangleSetsSeparated
          (A.image (quotientHex (diagonalLattice n a b)))
          (W.image (quotientHex (diagonalLattice n a b))) r →
        ∀ (f g : RootingVolumeTorusTiling n a b → SosPlanarHistoryObservation → ℝ)
          (u v : ℝ), 0 ≤ u → 0 ≤ v →
          (∀ M d, |f M d| ≤ u) → (∀ M d, |g M d| ≤ v) →
          sosImageExpectation β (sosPhysicalImageCovariance B hβ
            (sosHistoryRadiusCodeObservable B charts A f)
            (sosHistoryRadiusCodeObservable B charts' W g)) ≤
          C * A.card * (Real.exp (-c * β ^ (3/10 : ℝ) * r) +
            Real.exp (-c * historyRadius β * r)) * u * v := by
  obtain ⟨C,c,β₀,hC,hc,h⟩ := hlocal.annealedCovariance K hK
  refine ⟨C,c,β₀,hC,hc,fun β hβ₀ => ?_⟩
  obtain ⟨hβ,N,h⟩ := h β hβ₀
  refine ⟨hβ,N,fun n a b hn hslopes B ρ σ o p charts charts' A W r hsep f g u v hu hv hf hg => ?_⟩
  have he := h n a b hn hslopes B _ _ r hsep
    (sosHistoryRadiusCodeObservable B charts A f)
    (sosHistoryRadiusCodeObservable B charts' W g)
    (sosHistoryRadiusCodeObservable_local B charts A f)
    (sosHistoryRadiusCodeObservable_local B charts' W g)
    u v hu hv (fun M _ => hf M _) (fun M _ => hg M _)
  refine he.trans ?_
  gcongr
  exact_mod_cast Finset.card_image_le

end
end TiltedIsing.Impl.Transfer
end
