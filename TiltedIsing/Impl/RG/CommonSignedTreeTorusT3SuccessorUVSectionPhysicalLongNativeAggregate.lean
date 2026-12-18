-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8PhysicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthDomain
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionConsumerLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenAllOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
public import TiltedIsing.Impl.RG.DefsAdmissible
import Mathlib.Tactic

/-! # Physical long-native row as the all-orders window -/

public section

open Classical TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.RG

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The physical long-native summand at one exterior permutation. -/
@[expose] noncomputable def uvSectionS8PhysicalLongNativePermWindow
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) (σ : Equiv.Perm (Fin (j.1 + 2))) : ℂ :=
  let patch := uvSectionS8WindowPatch t
  let O := P.O d.i d.y
  let nativeCov := physicalTorusUVEffectiveSiteCovariance d.G d.frame O (P.cut d.i)
    d.receivingRadius d.G.sites 0
  let history := UVNativeFieldHistory d.T k
  let histories : Finset history := Finset.univ.filter fun h =>
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 patch
  let Rcut := vacuumTreeSystole d.T / 4
  let length (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
    uvSectionFieldLength F d.hT 0 σ h
  let xNative : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
  let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
    finiteVolumeBBFLegGauge Γ[d.T] (d.G.flavorTwist
      (physicalNativeShellChart (movingNativeChart O)))
      (j.2.1 i.succ).1 (j.2.2 i))
  let receiveNative (p : Fin (Fintype.card X[d.T]) × Fin 2) (i : Fin (j.1 + 2)) :=
    uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius p
      (j.2.1 i, xNative i) / gauge i
  let nativeRow (σ : Equiv.Perm (Fin (j.1 + 2))) (h : history) :=
    uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist nativeCov
      receiveNative h σ
  ∑ h ∈ histories, if (length σ h).any (fun L => decide (Rcut ≤ L)) then
    nativeRow σ h else 0

/-- The physical long-native row before the all-orders coordinate rewrite. -/
@[expose] noncomputable def uvSectionS8PhysicalLongNativeRowAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
    uvSectionS8PhysicalLongNativePermWindow d t k j σ

/-- The `longNative` field is precisely its explicit finite sum over permutations and histories. -/
theorem uvSectionS8PhysicalRowsAt_longNative_eq_historySum
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    uvSectionS8PhysicalRowsAt d t (k + 1) j 1 =
      uvSectionS8PhysicalLongNativeRowAt d t k j := by
  classical
  rfl

/-- One physical permutation fibre is the generalized native window on the same endpoint carrier,
with the receiver gauges paid by the nonroot chart product. -/
theorem uvSectionS8PhysicalLongNativePermWindow_eq_uvLongWindowGen_div_gauge
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) (σ : Equiv.Perm (Fin (j.1 + 2))) :
    uvSectionS8PhysicalLongNativePermWindow d t k j σ =
      uvLongWindowGen F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
        d.receivingRadius k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t))
        (fun h => uvSectionFieldLength F d.hT 0 σ h) (vacuumTreeSystole d.T / 4)
        (j.1 + 2) (j.2.1 ∘ σ)
        (((Fin.cons (0 : Q[d.T]) j.2.2 : Fin (j.1 + 2) → Q[d.T]) ∘ σ)) *
      (∏ i : Fin (j.1 + 1), finiteVolumeBBFLegGauge Γ[d.T]
        (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
        (j.2.1 i.succ).1 (j.2.2 i))⁻¹ := by
  classical
  let xNative : Fin (j.1 + 2) → Q[d.T] := Fin.cons 0 j.2.2
  let gauge : Fin (j.1 + 2) → ℂ := Fin.cons 1 (fun i =>
    finiteVolumeBBFLegGauge Γ[d.T]
      (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
      (j.2.1 i.succ).1 (j.2.2 i))
  have hGauge : ∏ i : Fin (j.1 + 2), gauge i =
      ∏ i : Fin (j.1 + 1), finiteVolumeBBFLegGauge Γ[d.T]
        (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
        (j.2.1 i.succ).1 (j.2.2 i) := by
    exact uvSectionS8PhysicalGauge_prod_eq_allOrders d.G
      (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))) j.2.1 j.2.2
  let denom := ∏ i : Fin (j.1 + 1), finiteVolumeBBFLegGauge Γ[d.T]
    (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
    (j.2.1 i.succ).1 (j.2.2 i)
  have hrow (h : UVNativeFieldHistory d.T k) :
      uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist
        (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
          d.receivingRadius d.G.sites 0)
        (fun p i => uvNativeFieldHistoryReceiving d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius p (j.2.1 i, xNative i) / gauge i) h σ =
        uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius h (j.2.1 ∘ σ) (xNative ∘ σ) * denom⁻¹ := by
    have hfactor := uvFieldNativeSlottedHistory_eq_div_gauge F β d.ξ d.hT d.G d.frame
      (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius h j.2.1 xNative gauge σ
    rw [hGauge] at hfactor
    simpa [xNative, gauge, denom, div_eq_mul_inv] using hfactor
  let endpoints := uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let histories : Finset (UVNativeFieldHistory d.T k) :=
    Finset.univ.filter fun h => ∀ v, h.val.1 v ∈ endpoints
  let length := fun h : UVNativeFieldHistory d.T k => uvSectionFieldLength F d.hT 0 σ h
  let Rcut := vacuumTreeSystole d.T / 4
  change (∑ h ∈ histories,
      if (length h).any (fun L => decide (Rcut ≤ L)) then
        uvFieldPrincipalHistoryRow F β d.ξ d.hT (P.cut d.i) d.G.twist
          (physicalTorusUVEffectiveSiteCovariance d.G d.frame (P.O d.i d.y) (P.cut d.i)
            d.receivingRadius d.G.sites 0)
          (fun p i => uvNativeFieldHistoryReceiving d.G d.frame (P.O d.i d.y) d.nativeIx
            (P.cut d.i) d.receivingRadius p (j.2.1 i, xNative i) / gauge i) h σ else 0) =
    (∑ h ∈ histories,
      if (length h).any (fun L => decide (Rcut ≤ L)) then
        uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx
          (P.cut d.i) d.receivingRadius h (j.2.1 ∘ σ) (xNative ∘ σ) else 0) * denom⁻¹
  simp_rw [hrow]
  let long (h : UVNativeFieldHistory d.T k) :=
    (length h).any (fun L => decide (Rcut ≤ L))
  let row (h : UVNativeFieldHistory d.T k) :=
    uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx
      (P.cut d.i) d.receivingRadius h (j.2.1 ∘ σ) (xNative ∘ σ)
  have hterm (h : UVNativeFieldHistory d.T k) :
      (if long h then row h * denom⁻¹ else 0) =
        (if long h then row h else 0) * denom⁻¹ := by
    by_cases hcut : long h <;> simp [hcut]
  calc
    _ = (∑ h ∈ histories, (if long h then row h else 0) * denom⁻¹) := by
      apply Finset.sum_congr rfl
      intro h hh
      exact hterm h
    _ = (∑ h ∈ histories, if long h then row h else 0) * denom⁻¹ := by
      exact (Finset.sum_mul histories (fun h => if long h then row h else 0) denom⁻¹).symm

/-- The complete physical long-native row is the signed all-permutation native window with the
single nonroot gauge product. The companion cut identity binds its section length to the
all-orders tuple carrier. -/
theorem uvSectionS8PhysicalLongNativeRowAt_eq_allOrdersCarrier
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    uvSectionS8PhysicalLongNativeRowAt d t k j =
      (∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) *
        uvLongWindowGen F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          d.receivingRadius k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t))
        (fun h => uvSectionFieldLength F d.hT 0 σ h) (vacuumTreeSystole d.T / 4)
          (j.1 + 2) (j.2.1 ∘ σ)
          (((Fin.cons (0 : Q[d.T]) j.2.2 : Fin (j.1 + 2) → Q[d.T]) ∘ σ))) *
        (∏ i : Fin (j.1 + 1), finiteVolumeBBFLegGauge Γ[d.T]
          (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
          (j.2.1 i.succ).1 (j.2.2 i))⁻¹ := by
  classical
  unfold uvSectionS8PhysicalLongNativeRowAt
  let denom := ∏ i : Fin (j.1 + 1), finiteVolumeBBFLegGauge Γ[d.T]
    (d.G.flavorTwist (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))))
    (j.2.1 i.succ).1 (j.2.2 i)
  let body (σ : Equiv.Perm (Fin (j.1 + 2))) :=
    uvLongWindowGen F β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
      d.receivingRadius k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t))
      (fun h => uvSectionFieldLength F d.hT 0 σ h) (vacuumTreeSystole d.T / 4)
      (j.1 + 2) (j.2.1 ∘ σ)
      (((Fin.cons (0 : Q[d.T]) j.2.2 : Fin (j.1 + 2) → Q[d.T]) ∘ σ))
  calc
    _ = ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
        (σ.sign : ℂ) * (body σ * denom⁻¹) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      simpa [body, denom] using
        uvSectionS8PhysicalLongNativePermWindow_eq_uvLongWindowGen_div_gauge d t k j σ
    _ = (∑ σ : Equiv.Perm (Fin (j.1 + 2)), (σ.sign : ℂ) * body σ) * denom⁻¹ := by
      calc
        _ = ∑ σ : Equiv.Perm (Fin (j.1 + 2)),
            ((σ.sign : ℂ) * body σ) * denom⁻¹ := by
          apply Finset.sum_congr rfl
          intro σ hσ
          simp only [mul_assoc]
        _ = _ := (Finset.sum_mul (Finset.univ : Finset (Equiv.Perm (Fin (j.1 + 2))))
          (fun σ => (σ.sign : ℂ) * body σ) denom⁻¹).symm

end TiltedIsing.Impl.RG.Packet3

