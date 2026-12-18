-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagSelectedReceiverWords
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.RG.RouteBShortLagCompactPinnedCarry
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.RG.RouteBReferenceSelectedNativeGuards
import TiltedIsing.Impl.RG.RouteBReferenceSelectedLeafIdentity
import TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc

/-! # The compact certified receiver-word transport -/

public section

open Set TiltedIsing.Impl.Reference GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem bulkFinite_of_endpointAtEq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U : ℂ → OrdinaryEndpoint) (ν : OrdinaryEndpoint) (h : ν = U g)
    (hFin : (bulk D U g j).FiniteAt κ ρ (infraredScale D.shell j)) :
    (bulk D (fun _ => ν) g j).FiniteAt κ ρ (infraredScale D.shell j) := by
  unfold bulk at hFin ⊢
  simpa only [h] using hFin

private theorem compactBulkFinite_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        ∀ (V : RouteBReferenceOrders)
          (hfin : ∀ f (hf : 2 ≤ f) a, (∑' r, (((g : ℂ) /
            (packet7C3Parameters D).discriminant)^r • V f 0 hf Fin.elim0 a r).variation univ) ≠ ⊤),
          V.PinnedViaUV D →
          ∃ κ > 0, ∃ ρ > 0, ∀ j,
            let ν : OrdinaryEndpoint := fun f a =>
              if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
                routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f hf a)
              else 0
            (bulk D (fun _ => ν) g j).FiniteAt κ ρ (infraredScale D.shell j) := by
  classical
  obtain ⟨S, hS, hLinear⟩ :=
    packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨r, M, hr, hM, hLin⟩ := hLinear P hs
  obtain ⟨C, δ, hδ, _, _, hBulk⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P one_pos hr hM.le hLin
  refine ⟨δ, hδ, ?_⟩
  as_aux_lemma =>
    intro i g hg D V hfin hPin
    have hEndpoint := packet9RouteBReferenceSeed_ordinaryEndpoint_eq_selected_of_pinnedViaUV
      P i g V hfin hPin
    have hgC : ‖(g : ℂ)‖ < δ := by simpa only [Complex.norm_real] using hg
    refine ⟨C.κ, C.κ_pos, C.ρ, zero_lt_one.trans_le C.rho_ge_one, ?_⟩
    intro j ν
    have hν : ν = selectedOrdinaryUVEndpoint P i g := hEndpoint
    exact bulkFinite_of_endpointAtEq D g j C.κ C.ρ (selectedOrdinaryUVEndpoint P i) ν hν
      (hBulk i g hgC j).2.2.2.2.1

/-- On a common coupling disc, the selected compact and bulk certificates
discharge the contact inputs of the two-source transport on any L4 state
pinned to those same UV orders. -/
theorem routeB_shortLagReceiverWordsTransport_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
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
  obtain ⟨S₁, hS₁, HC⟩ := routeB_shortLagPinnedCarry_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, HB⟩ := compactBulkFinite_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs band hb hbπ
  obtain ⟨d₁, hd₁, hAtC⟩ := HC P (hs.trans (min_le_left ..)) band hb hbπ
  obtain ⟨d₂, hd₂, hAtB⟩ := HB P (hs.trans (min_le_right ..))
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro i g hg A D V hfin cL hPin c Z Q T Uord k w C hk hw hSeed hLocal hIn
  obtain ⟨hDensity, hCarry⟩ := hAtC i g (hg.trans_le (min_le_left ..)) V hfin cL hPin
  obtain ⟨κ, hκ, ρ, hρ, hFin⟩ :=
    hAtB i g (hg.trans_le (min_le_right ..)) V (fun f hf a => hfin f 0 hf Fin.elim0 a) hPin
  have hNonzero (ω : ℤˣ) : packet9InitialDensity (physicalNativeShellChart A) g ω ≠ 0 :=
    hDensity ω
  exact routeB_shortLagReceiverWordsTransport_of_pinnedCarry_and_bulkFinite A band g k w C cL
    V hfin T Uord hb hbπ hk hw hPin hNonzero hSeed hCarry hLocal hIn
    (fun j => ⟨κ, hκ, ρ, hρ, hFin j⟩)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
