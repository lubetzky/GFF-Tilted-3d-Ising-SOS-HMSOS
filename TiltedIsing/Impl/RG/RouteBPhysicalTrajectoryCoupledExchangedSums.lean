-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueTarget
public import TiltedIsing.Impl.RG.RouteBShortLagSelectedH3
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryStrongAction
public import TiltedIsing.Impl.RG.RouteBSelectedScalarExchangeAllocation
import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueAction

/-! # Exchanged sums of the coupled kept words equal those of the alternated prepared receiver

On the kept trajectory `Tk` the strong conserved action gives the signed scalar allocation
(`routeB_scalarSignedProfileAllocation_of_conservedExteriorAction`), and the exchanged sums are the
allocation read for integrable tables
(`routeB_scalarDegreeOwnerExchangedSum_eq_allocation_of_integrable`). No radius condition is used:
the allocation holds at every neutral momentum. -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.RG.Packet3
open scoped ENNReal NNReal SchwartzMap Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The exchanged sums of the coupled kept words agree with those of the alternated prepared
receiver, at every colour, momentum, degree and owner. -/
theorem routeB_coupledKeptWords_exchangedSum_eq
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (cap : ℕ) (hcap : 2 ≤ cap)
    (cL : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r •
        V f m hf χ α r).variation univ) ≠ ⊤)
    (Tk : RouteBKeptTrajectory D g κ κ' ρ B cap
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0))
    (hSeed : RouteBKeptSeedRead D g cap
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) (Tk.plane 0))
    (hGlue : ∀ M, M ≤ cap → (∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2) →
      ∀ j, RouteBColourGlueAt D g j M (Tk.plane j) (Tk.plane (j+1)))
    (hV : V.PinnedViaUV D) (T Uord : State) (k w C : ℝ)
    (hT : T 0 = packet9RouteBReferencePlaneSeed D g cL V hfin)
    (hLoc : ∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j)
    (hIntY : ∀ j (s : SelectedP180ScalarShape) (col : Colour),
      routeBReceiverHistoryIntegrable D g j
        (routeBScalarCoupledWords (Tk.plane j) (packet9ChiralityTransport D cL)) s col)
    (hIntB : ∀ j (s : SelectedP180ScalarShape) (col : Colour),
      routeBReceiverHistoryIntegrable D g j
        (routeBReceiverAlternated (prepared D g j (T j))) s col)
    (r : ℝ) :
    let Y j := routeBScalarCoupledWords (Tk.plane j) (packet9ChiralityTransport D cL)
    let B j := routeBReceiverAlternated (prepared D g j (T j))
    ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
        routeB_scalarDegreeOwnerExchangedSum D g j (Y j) ![i,t] q d owner =
          routeB_scalarDegreeOwnerExchangedSum D g j (B j) ![i,t] q d owner := by
  classical
  intro Y B j i t p _ k₀ q n d owner
  have hz : ∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2 := fun j => (hLoc j).1
  have h0 : RouteBStrongConservedExteriorAction D g 0 2 cL (Tk.plane 0)
      (prepared D g 0 (T 0)) :=
    routeB_strongConservedExteriorAction_zero_of_pinnedSeed D g cL V hV hfin (Tk.plane 0) T
      hT (m := 1) hSeed.1 (fun f n he hf hn hnm c' hc' β col =>
        hSeed.2 V hfin hV c' hc' f n β col he hf hn (hnm.trans hcap))
  have hStrong := routeB_strongAction_allDepths D g k w C 2 cL (fun j => Tk.plane j) T Uord
    hLoc h0 (fun j => routeBPhysicalGlueAt_of_colourGlue D g cL j 2 (hz j)
      (hGlue 2 hcap hz j))
  have hAlloc := routeB_scalarSignedProfileAllocation_of_conservedExteriorAction D g j (hz j)
    (m := 1) (M := 2) le_rfl (Tk.plane j) T cL
    (routeBConservedExteriorAction_of_strong D g j 2 cL _ _ (hStrong j))
  have hX := routeB_scalarDegreeOwnerExchangedSum_eq_allocation_of_integrable D g j (hz j)
    (Y j) ![i,t] q d owner (fun s => hIntY j s ![i,t])
  have hU := routeB_scalarDegreeOwnerExchangedSum_eq_allocation_of_integrable D g j (hz j)
    (B j) ![i,t] q d owner (fun s => hIntB j s ![i,t])
  have hc : (((packet7InitialRadius D / 2 : ℝ) : ℂ))^2 ≠ 0 := by
    have := packet7InitialRadius_pos D
    exact pow_ne_zero _ (by exact_mod_cast (half_pos this).ne')
  refine mul_left_cancel₀ hc ?_
  simp only at hX hU
  rw [hX, hU]
  have key := hAlloc ⟨n, (fun v => d v+2), owner⟩ ![i,t]
    (Sum.elim Fin.elim0 ![(2 * Real.pi)⁻¹ • q, -((2 * Real.pi)⁻¹ • q)])
    (by simp [Fintype.sum_sum_type, Fin.sum_univ_two]) 1
  simpa using key

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
