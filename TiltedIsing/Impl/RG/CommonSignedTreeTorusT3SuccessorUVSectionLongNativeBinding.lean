-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8PhysicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthDomain
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSlottedSectionComparison
import Mathlib.Tactic

/-! # History and length bindings for the physical long-native row

The physical row assigns the receiver at every permuted slot and divides by its slot gauge. Its
length cut is the all-orders carrier cut at the slot sent to zero, including the source margin. -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The physical native history factor in the `longNative` row is exactly the all-orders native
factor at the permuted word, divided by the product of the slot gauges. -/
theorem uvSectionS8PhysicalNativeHistoryFactor_eq_gaugedCarrier
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) {k : ℕ}
    (j : FiniteVolumeJetIndex Γ[d.T]) (h : UVNativeFieldHistory d.T k)
    (σ : Equiv.Perm (Fin (j.1 + 2))) :
    let x : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
    let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[d.T]
        (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
        (j.2.1 i.succ).1 (j.2.2 i))
    uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist
      (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
        d.receivingRadius d.G.sites 0)
      (fun p i => uvNativeFieldHistoryReceiving d.G d.frame (P.O d.i d.y) d.nativeIx
        (P.cut d.i) d.receivingRadius p (j.2.1 i, x i) / gauge i) h σ =
    uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx
      (P.cut d.i) d.receivingRadius h (j.2.1 ∘ σ) (x ∘ σ) / ∏ i, gauge i := by
  exact uvFieldNativeSlottedHistory_eq_div_gauge F β d.ξ d.hT d.G d.frame
    (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius h j.2.1
    (Fin.cons 0 j.2.2) (Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[d.T]
        (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
        (j.2.1 i.succ).1 (j.2.2 i))) σ

/-- On the all-orders tuple carrier, the physical section cut is the regular length plus the
emitter distance of the slot sent to receiver zero and the required `+1` source margin. -/
theorem uvSectionS8PhysicalLength_cut_matches_allOrdersCarrier
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ F.tori) {k n : ℕ}
    (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 2))) (Rlong : ℝ)
    (j : UVSmallTupleCarrier F T k)
    (hdegree : j.2.val.degree = n + 2) (hpin : σ i = 0) :
    (uvSectionFieldLength F hT 0 σ (uvSmallTupleToField j)).any
        (fun L => decide (Rlong ≤ L)) = true ↔
      Rlong ≤ j.2.val.regularLength F hT j.1 +
        (uvSectionEmitterDistance T 0
          (j.2.val.emitter (uvSlotOfDegree n i j)).2 + 1) :=
  uvSectionFieldLength_hlen_at_consumer_degree hT 0 i σ hpin Rlong j hdegree

/-- At the all-orders permutation pin `σ.symm 0`, the physical length uses exactly the emitter
slot selected by the all-orders carrier. -/
theorem uvSectionS8PhysicalLength_cut_matches_sigmaSymmZero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ F.tori) {k n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (Rlong : ℝ)
    (j : UVSmallTupleCarrier F T k)
    (hdegree : j.2.val.degree = n + 2) :
    (uvSectionFieldLength F hT 0 σ (uvSmallTupleToField j)).any
        (fun L => decide (Rlong ≤ L)) = true ↔
      Rlong ≤ j.2.val.regularLength F hT j.1 +
        (uvSectionEmitterDistance T 0
          (j.2.val.emitter (uvSlotOfDegree n (σ.symm 0) j)).2 + 1) := by
  exact uvSectionS8PhysicalLength_cut_matches_allOrdersCarrier hT (σ.symm 0) σ Rlong j
    hdegree (by simp)

/-- The root slot of the physical gauge is one, so its product is the nonroot gauge product used
by the all-orders chart formula. -/
theorem uvSectionS8PhysicalGauge_prod_eq_allOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) {n : ℕ}
    (α : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → Q[T]) :
    (∏ i : Fin (n + 2), Fin.cons 1 (fun i =>
      finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (α i.succ).1 (q i)) i) =
      ∏ i : Fin (n + 1), finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
        (α i.succ).1 (q i) := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]

end TiltedIsing.Impl.RG.Packet3
