-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactScaleCap
public import TiltedIsing.Impl.RG.RouteBShortLagSelectedReceiverWords
import all TiltedIsing.Impl.RG.RouteBShortLagCompactReceiverWords
import all TiltedIsing.Impl.RG.RouteBShortLagCompactPinnedCarry
import TiltedIsing.Impl.RG.DensitySampledRealBulkBounds
import TiltedIsing.Impl.RG.RouteBReferenceCompactCarry
import TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Receiver transport at the retained compact scale cap -/

public section

open Set Metric TiltedIsing.Impl.Reference GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The retained compact cap supplies the real ordinary history bounds.
The pinned carry uses the member's UV and initial density guards. -/
theorem routeB_shortLagReceiverWordsTransport_on_retainedCompactCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support.val s b)
    (hs : s.val ≤ (packet8RouteBReferenceCompactScaleCap support hPrinted).val) :
      ∀ band : ℝ, 0 < band → 2 * band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (V : RouteBReferenceOrders) hfin (cL : Fin 3 → Fin 2 → ℂ), V.PinnedViaUV D →
        let c := packet9ChiralityTransport D cL
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g cL V hfin
        let Q := routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}
        ∀ (T Uord : State) (k w C : ℝ), 0 < k → 0 < w →
          T 0 = packet9RouteBReferencePlaneSeed D g cL V hfin →
          (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) →
          (∀ j, Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.toPrimitive.sourcePrepared j)
            (routeBReceiverAlternated (prepared D g j (T j)))) →
          ∀ j (col : Colour) (q : Plane) {n : ℕ} (d : Fin (n+1) → ℕ)
            (owner : Fin 2 → Fin (n+1)),
            routeB_scalarDegreeOwnerExchangedSum D g j (receiverWords D g c j (T j)) col q d owner =
              routeB_scalarDegreeOwnerExchangedSum D g j
                (routeBReceiverAlternated (prepared D g j (T j))) col q d owner := by
  intro band hb hbπ
  let H := routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10
    support.val support.property hPrinted
  obtain ⟨r, hr, M, hM, _, _, _, hCharts⟩ := H.choose_spec.2 P hs 1 band one_pos hb hbπ
  have hLinear (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : ‖g‖ < r) (j : ℕ) :
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ M * ‖g‖ ∧ ‖packet7C3Quartic D g j‖ ≤ M * ‖g‖ := by
    have hi := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    obtain ⟨_, _, _, hHistory, _⟩ := (hCharts i hi).2 g hg (0 : Fin 3 → Fin 2 → ℂ)
    exact hHistory j
  obtain ⟨Cbulk, dB, hdB, hBulk⟩ :=
    packet8Density_selectedSampledBulkFinite_of_realLinearHistory P one_pos hr hM.le hLinear
  obtain ⟨dV, hdV, L₀, hVac⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  obtain ⟨dN, hdN, hCal⟩ := selectedNativeUVRestart_initialColumn_guards P
  let lo := s.val / (4 * (1 + b*s.val))
  let K := Icc lo (1/2)
  have hlo : 0 < lo := by dsimp [lo]; positivity [P.hb, s.property]
  obtain ⟨dC, hdC, F, _, hCarry⟩ := routeBSelectedOrientedCarry_on_compactWidths P K
    isCompact_Icc (fun _ hx => hlo.trans_le hx.1) 1 (s.val^2) one_pos (pow_pos s.property 2)
  refine ⟨min (min dB dV) (min dN dC), lt_min (lt_min hdB hdV) (lt_min hdN hdC), ?_⟩
  as_aux_lemma =>
    intro i g hg A D V hfin cL hPin c Z Q T Uord k w C hk hw hSeed hLocal hIn
    simp only [lt_min_iff] at hg
    have hSmall (j : ℕ) := (hBulk i g hg.1.1 j).1
    have hDen (ω : ℤˣ) : packet9InitialDensity D g ω ≠ 0 := by
      have hgN : (g : ℂ) ∈ ball (0 : ℂ) dN :=
        mem_ball_zero_iff.mpr ((Complex.norm_real g).trans_lt hg.2.1)
      simpa only [packet9InitialDensity, packet7C3ComplexOutgoingDensity_real] using
        (hCal i ω (g : ℂ) hgN).2.1
    have hVacAt : vacuumRatio D g L₀ :=
      ⟨⟨(hSmall 0).trans (by norm_num),
        hVac i g ((Complex.norm_real g).trans_le hg.1.2.le)⟩,
        fun j => (hSmall j).trans (by norm_num), hDen⟩
    have hi : packet7InitialRadius D / 2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    let F₀ := F ⟨_, hi⟩
    obtain ⟨_, hUV, hCarryAt⟩ := hCarry i hi
    have hPin₀ : F₀.PinnedViaUV D := fun f m hf χ α n =>
      ⟨(hUV f m hf χ α n).1, (hUV f m hf χ α n).2 ⟨1, by norm_num⟩⟩
    obtain ⟨hfin₀, hCarry₀⟩ :=
      hCarryAt (packet7W4_selectedChart_discriminant_ge P i) g hg.2.2 L₀ hVacAt band hb hbπ cL
    have hCarryV := seedCarry_of_pinned_eq A band g cL V F₀ hfin hfin₀
      (RouteBReferenceOrders.PinnedViaUV.unique hPin hPin₀) hCarry₀
    have hEndpoint := packet9RouteBReferenceSeed_ordinaryEndpoint_eq_selected_of_pinnedViaUV
      P i g V (fun f hf a => hfin f 0 hf Fin.elim0 a) hPin
    exact routeB_shortLagReceiverWordsTransport_of_pinnedCarry_and_bulkFinite A band g k w C cL
      V hfin T Uord hb hbπ hk hw hPin hDen hSeed hCarryV hLocal hIn
      (fun j => ⟨Cbulk.κ, Cbulk.κ_pos, Cbulk.ρ, zero_lt_one.trans_le Cbulk.rho_ge_one,
        bulkFinite_of_endpointAtEq D g j Cbulk.κ Cbulk.ρ _ _ hEndpoint (hBulk i g hg.1.1 j).2⟩)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
