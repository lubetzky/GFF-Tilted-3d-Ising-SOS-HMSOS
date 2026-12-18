-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLawAtRateScopedOn
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedS8Windows
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedColdWindows
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedWindowSeedFloor

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51
open scoped ENNReal

local instance preparedWindowJoinOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ (ℤ))))

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- The prepared member carries the marked S-8 endpoint, receiving weights
and moving scale. The endpoint parameter is in the receiving window's range. -/
@[expose] def PacketFiveCanonicalPreparedAt.S8Aligned
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {β : ℝ} (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (sites : ℕ ≃ HexCoord) {H εP Buv rate : ℝ} {Nseed NP : ℕ} {c C₀ Cr s₀ : ℝ}
    {R : Finset CoefficientRgEdge → ℝ}
    (A : PacketFiveCanonicalPreparedAt windowsFilter hb ⟨ξ.val, F.range ξ.property⟩ i.val
      H εP Buv rate Nseed NP c C₀ Cr s₀ R) : Prop :=
  A.κ = S.κ.val ∧ A.ρ = S.ρ ∧ A.d = coefficientRgMovingScale S.Cd S.cd β ∧
  ∃ (y : DressedSourceParameter S.s.val S.b),
    ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
    ∃ (coordinates : SourceCriticalCoordinates)
      (hm : let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
            let Q := Classical.choice
              (propFermionInputCoefficientSplitting (F.D.slice β) β hb ξ.val hξ)
            firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (S.P.K i) S.P.packingSize
              (S.P.packing i) sites y) S.A S.markDegree 0 ≤
                ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β)),
      let T : Packet8NativeTrajectoryAt (F := packetFiveActiveCarrier F.D) hb
          (x := ξ.val.1) (y := ξ.val.2) (F.range ξ.property) i.val
          (coefficientRgMovingScale S.Cd S.cd β) :=
        ⟨W, S.support, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, coordinates⟩
      HEq A.member T

/-- Join the prepared member to the eventual S-8 seed-floor output. The
selector and the windows carry the same budget and rate. -/
theorem PacketFiveCanonicalPreparedSelector.windowsOn_of_s8SeedFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {H εP Buv rate : ℝ} {Nseed Nwin : ℝ → ℕ}
    (P : PacketFiveCanonicalPreparedSelector windowsFilter F.D W H εP Buv rate Nseed)
    (sites : ℕ ≃ HexCoord) (hShape : H ≤ S.H.val)
    (hWindows : ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.D.slice β).betaRange),
      ∀ (N' : ℕ), Nwin β ≤ N' → ∀ (ξ : F.K) (i : W.weights)
        (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
        ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
        ∀ hw : S8MarkedAt hb ξ i y sites,
          S8NativeWindowsAt hb ξ i y sites hw N' Buv rate)
    (hAlign : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : P.cold.val ≤ β) (hb : β ∈ (F.D.slice β).betaRange),
        Nwin β ≤ Nseed β ∧ ∀ (ξ : F.K) (i : W.weights),
          (P.selected β hβ hb ⟨ξ.val, F.range ξ.property⟩ i sites).S8Aligned S hb ξ i sites) :
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : P.cold.val ≤ β) (hb : β ∈ (F.D.slice β).betaRange)
      (ξ : F.K) (i : W.weights),
      (P.selected β hβ hb ⟨ξ.val, F.range ξ.property⟩ i sites).HasWindows := by
  filter_upwards [hWindows, hAlign] with β hWindows hAlign
  intro hβ hb ξ i
  obtain ⟨hFloor, hAlign⟩ := hAlign hβ hb
  let A := P.selected β hβ hb ⟨ξ.val, F.range ξ.property⟩ i sites
  obtain ⟨hκ, hρ, hd, y, hy, coordinates, hm, hMember⟩ := hAlign ξ i
  exact A.hasWindows_of_s8NativeWindowsAt S hb ξ i y sites coordinates
    le_rfl hShape hκ hρ hd hm hMember
    (hWindows hb (Nseed β) hFloor ξ i y sites hy (hm.trans_lt ENNReal.ofReal_lt_top))

/-- Raise the prepared cold cutoff until the K-indexed windows hold. -/
theorem PacketFiveCanonicalPreparedSelector.windowsOn_of_eventually
    {L : Type} {l : Filter L} {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {K : Set (ℝ × ℝ)} (hK : K ⊆ F.parameterRange)
    {W : CoefficientRgCompactLiquidWeightSet} {H εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (P : PacketFiveCanonicalPreparedSelector l F W H εP Buv rate Nseed)
    (sites : ℕ ≃ HexCoord)
    (hWindows : ∀ᶠ β : ℝ in atTop, ∀ hβ hb (ξ : K) w,
      (P.selected β hβ hb ⟨ξ.val, hK ξ.property⟩ w sites).HasWindows) :
    ∃ β₀ : ℝ, let P' := P.withColdThreshold β₀
      ∀ β hβ hb (ξ : K) w, (P'.selected β hβ hb ⟨ξ.val, hK ξ.property⟩ w sites).HasWindows := by
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp hWindows
  refine ⟨β₀, ?_⟩
  intro P' β hβ hb ξ w
  exact hβ₀ β ((le_max_right _ _).trans hβ) ((le_max_left _ _).trans hβ) hb ξ w

end TiltedIsing.Impl.RG.Packet3
