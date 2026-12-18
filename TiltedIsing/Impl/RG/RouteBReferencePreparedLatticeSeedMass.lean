-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderSampledMass
public import TiltedIsing.Impl.RG.RouteBReferenceLatticeSectorMass
import TiltedIsing.Impl.RG.RouteBReferencePreparedTranslation
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory

/-! # Relative positive-source sectors of the prepared reference seed -/

public section

open MeasureTheory Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The sign-corrected lattice prefix has summable positive-source
relative sectors at depth zero. The normalized coupling radius is fixed
before the source order. -/
theorem packet9RouteBSelected_preparedLatticeSeed_positiveSectors_summable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (wFloor bWide : ℝ) (hwFloor : 0 < wFloor) (hbWide : 0 < bWide) (hbπ : 2*bWide < Real.pi)
    (cap d : ℝ) (hcap : 0 < cap) (hd : 0 < d) :
    ∃ κ > 0, κ ≤ cap ∧ ∃ γ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b),
      let A := movingNativeChart (P.O i.1 i.2)
      let D := packet7C3SelectedChart P i
      let σ := infraredScale D.shell 0
      let w := packet7InitialRadius D / 2
      w ∈ K → wFloor ≤ w →
      ∀ (V : RouteBReferenceOrders) (g : ℝ)
        (hfin : ∀ f m hf χ α, (∑' r,
          (((g : ℂ) / (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤),
        V.PinnedViaUV D →
        ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ →
        ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        ∀ (c : Fin 3 → Fin 2 → ℂ) (m : ℕ) (col : Fin (m+1) → Fin 3),
          let Z := packet9RouteBReferenceAllOrderTaylorRun A bWide g c V hfin
          let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
          Summable (correctionSectorRow (Q.sourcePrepared 0) col κ d σ) := by
  obtain ⟨κ, hκ, hκcap, γ, hγ, H⟩ := packet9RouteBSelected_allOrderTaylorSeed_finiteMass P K hK hpos
    wFloor bWide cap hwFloor hbWide hbπ hcap d hd
  refine ⟨κ, hκ, hκcap, γ, hγ, ?_⟩
  intro i A D σ w hw hWidth V g hfin hUV hg hq hRatio c m col Z Q
  have hRun := packet9RouteBReferenceAllOrderRun_negatedContacts A bWide g c V hfin
  change routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source } = _ at hRun
  have hCov := packet9RouteBReferenceAllOrderRun_prepared_covariant A bWide g (-c) V hfin
    (fun f n hf χ α ω h => RouteBReferenceOrders.neutral_of_pinnedViaUV hUV f n hf χ α ω h) hRatio 0
  have hCovQ : PhysicalT2SourceCovariant (physicalKernelChart A false).p (Q.sourcePrepared 0) := by
    change PhysicalT2SourceCovariant _
      ((routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive.sourcePrepared 0)
    rw [hRun]
    exact hCov
  apply packet9RouteB_correctionSector_summable_of_jointSeedMass (Q.sourcePrepared 0)
    hκ.le hd.le (div_pos D.shell.dStar.property (by positivity)) hCovQ.norm_translate m col
  have hMass := H i hw hWidth V g hfin hUV hg hq c m
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun f => ?_) hMass
  unfold jointSectorMass
  refine iSup_mono fun _ => ENNReal.tsum_le_tsum fun e => ?_
  rw [List.ofFn_succ, Q.sourcePrepared_zero_eq_endpoint (by rfl)]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
