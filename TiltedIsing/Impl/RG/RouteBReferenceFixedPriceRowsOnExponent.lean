-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedPriceRowsExponent
public import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity

/-! # The Route B reference rows on the stopped trace -/

public section

open Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed
open FiniteWindow.TwoRun

/-- The compact reference prices hold eventually on the given stopped
trace when its selected scale carries the compact reference cap. -/
theorem packet8RouteBReferenceRowsOn_withExponent_of_fixedPreselectionPrices
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hCap : P.hRun.selection.s.val ≤ (packet8RouteBReferenceCompactScaleCap P.hRun.support hPrinted).val)
    (hWeights : Nonempty P.weights.weights)
    (q iPrice gPrice : P188.Pos)
    (hCurv : P.hRun.selection.s.val ≤
      (routeB_curvatureShells_on_compactNativeCharts P.hRun.support.val P.hRun.support.property).choose_spec.choose)
    (hScale : P.hRun.selection.s.val / 2 ≤ 1) (C : ℝ) :
    let S := P.hRun.selection
    let K := Icc (S.s.val / (4 * (1 + S.b*S.s.val))) (1/2)
    let prices := packet8RouteBItem5PricesAt P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) q iPrice gPrice
    let c₁ := prices.1.val
    let cΓ := prices.2.1.val
    let κ₀ := prices.2.2.val
    let d := packet8RouteBItem5FloorAt P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support) q iPrice gPrice
    ∃ κ ε δ κVac bVac : ℝ,
      0 < κ ∧ κ ≤ κ₀ ∧ 0 < κVac ∧ 8 * Real.sqrt cΓ ≤ bVac ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧
      ∃ V : K → RouteBReferenceOrders,
      Packet8AtomicEventuallyOn P (fun A J =>
        ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
          (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
            (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
        ∃ i : P.weights.weights × DressedSourceParameter S.s.val S.b,
          let Ac := movingNativeChart (S.P.O i.1 i.2)
          let D := packet7C3SelectedChart S.P i
          Ac = movingNativeChart A.trajectory.outer ∧
          Packet8RouteBItem5CostAt (physicalKernelChart Ac false) c₁ cΓ κ₀ 1 1 1 1 κ d ε ∧
          ∃ hw : packet7InitialRadius D / 2 ∈ K, (V ⟨_, hw⟩).PinnedViaUV D ∧
          ∃ hfin, ∃ E M : ℝ, 0 ≤ M ∧
            let g := J.inverse A.trajectory.quarticLimit
            let X := routeBRestoreInitialOrdinaryQuartic Ac g
              (routeBOrientedTaylorRun Ac 1 g (Classical.choice hd).c (V ⟨_, hw⟩) hfin)
            0 ≤ E ∧ Packet8RouteBReferenceRowsAt X c₁ cΓ 1 E 1 M κ d δ ∧
              ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 1 → ℓ * E ≤ 1 → ℓ * M ≤ 1 →
              let Z := X.routeBScale ℓ
              Packet8RouteBReferenceRowsAt Z c₁ cΓ 1 1 1 1 κ d δ ∧
              ∀ j, ∃ C : ℝ≥0∞, C < ⊤ ∧
                let s := infraredScale D.shell j
                Env (fun u (a : Item5RelativeSourceSlot 1) =>
                  let p := a.atAnchor u
                  a.weight κVac bVac s s u *
                    ‖Z.toPrimitive.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C) := by
  intro S K prices c₁ cΓ κ₀ d
  obtain ⟨κ, ε, δ, r, κVac, bVac, hκ, hκle, hκVac, hbVac, hε, hδ, hδε, hr, V, hV⟩ :=
    routeBSelected_referenceRows_withExponent_at_preselectionPrices_of_proposition10
      P.hRun.support q iPrice gPrice hPrinted S.P hCap hCurv hScale hWeights
  let R := packet8_stoppedReference_of_packet5On P
  have hCold := routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic (lt_min hr R.radius_pos)
  refine ⟨κ, ε, δ, κVac, bVac, hκ, hκle, hκVac, hbVac, hε, hδ, hδε, V, ?_⟩
  filter_upwards [routeBSelected_outer_mem_compact_on_stoppedTrace P, hCold] with β₀ hChart hCoupling
  intro hbase β hβ hβr x y hx hd
  obtain ⟨i, hAc⟩ := hChart hbase β hβ hβr x y hx
  let T := (packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hβr hx).trajectory
  let g := (packet8AtomicReferenceAtOn P β₀ hbase β hβ hβr x y hx).inverse T.quarticLimit
  let c := (Classical.choice hd).c
  have hg : ‖g‖ < min r R.ρ := hCoupling hbase β hβ hβr x y hx
  have hgR : |g| < R.ρ := by
    rw [← Real.norm_eq_abs]
    exact hg.trans_le (min_le_right _ _)
  have hD : T.native = packet7C3SelectedChart S.P i := congrArg physicalNativeShellChart hAc
  have hw : packet7InitialRadius (packet7C3SelectedChart S.P i) / 2 ∈ K :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2
  obtain ⟨M, hM, hBound⟩ :=
    routeBSelected_sourceDensityBound_of_referenceDensityAt R.radius_pos (Classical.choice hd) hgR
  have hBound' (j : ℕ) (l : Fin 3) (t : Fin 2) :
      let D := packet7C3SelectedChart S.P i
      ‖c l t * packet7C3Density D g j
        (packet7C3Chirality (referenceLatticeOrientedFlavor D t))‖ ≤ M := by
    dsimp only
    rw [← hD]
    exact hBound j l t
  obtain ⟨hCost, hi⟩ := hV i
  obtain ⟨hUV, hRun⟩ := hi hw
  obtain ⟨hfin, E, hE, hRows, hScaled⟩ := hRun g (hg.trans_le (min_le_left ..))
    c M hM hBound'
  exact ⟨i, hAc.symm, hCost, hw, hUV, hfin, E, M, hM, hE, hRows, hScaled⟩

end TiltedIsing.Impl.RG.Weak51
