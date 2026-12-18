-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowPinned
import Mathlib.Tactic

/-! # The long window at an arbitrary length on the native field histories

`uvNativeLongWindow` cuts the native window at the regular length `uvNativeFieldHistoryLength`. The
cut of the same-tree comparison (`uvFieldSlottedSectionComparison`) is made at a length `len` that is
free, and the length used for the short terms is the regular length plus the displacement of the
emitter of the root leg plus one (a length that depends on the slot assigned to the root). This file
replaces the length in the long window by an arbitrary `len : UVNativeFieldHistory T k → Option ℝ`
whose finite values occur only on the image of the carrier of small-pattern tuple histories, and
proves the pinned chart mass bound of `uvNativeLongWindow_pinned_chartMass_le` for the predicate
`P j` on the carrier that describes the long histories. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The long part of the native window at order `k + 1` at an arbitrary length `len`: the rows of the
histories with owners in `V` whose length is defined and at least `R`. -/
@[expose] noncomputable def uvLongWindowGen
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T))
    (len : UVNativeFieldHistory T k → Option ℝ) (R : ℝ) (d : ℕ)
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) : ℂ :=
  letI : Fintype (UVNativeFieldHistory T k) := by
    unfold UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  ∑ h ∈ Finset.univ.filter (fun h : UVNativeFieldHistory T k => ∀ v, h.val.1 v ∈ V),
    if (len h).any (fun L => decide (R ≤ L)) then
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x else 0

/-- The long window at the regular length is `uvNativeLongWindow`. -/
theorem uvLongWindowGen_regular
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (R : ℝ) (d : ℕ)
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    uvLongWindowGen F β ξ hT G frame O ix cut r k V (uvNativeFieldHistoryLength F hT) R d α x =
      uvNativeLongWindow F β ξ hT G frame O ix cut r k V R d α x := rfl

/-- The modulus of the long window at an arbitrary length is at most the sum over the carrier of the
moduli of the rows of the long tuple histories, provided every history of defined length is the
image of a carrier element and the long carrier elements are those of the predicate `P`. -/
theorem uvLongWindowGen_enorm_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T))
    (len : UVNativeFieldHistory T k → Option ℝ) (R : ℝ)
    (hdom : ∀ (h : UVNativeFieldHistory T k) (L : ℝ), len h = some L →
      ∃ j : UVSmallTupleCarrier F T k, uvSmallTupleToField j = h)
    (P : UVSmallTupleCarrier F T k → Prop)
    (hP : ∀ j : UVSmallTupleCarrier F T k,
      (len (uvSmallTupleToField j)).any (fun L => decide (R ≤ L)) = true ↔ P j)
    {d : ℕ} (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    ‖uvLongWindowGen F β ξ hT G frame O ix cut r k V len R d α x‖ₑ ≤
      ∑' j : UVSmallTupleCarrier F T k,
        if P j then
          ‖uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r (uvSmallTupleToField j) α x‖ₑ
        else 0 := by
  unfold uvLongWindowGen
  refine (uv_long_sum_enorm_le (uvSmallTupleToField (D := F) (T := T) (k := k))
    uvSmallTupleToField_injective _
    (fun h => (len h).any (fun L => decide (R ≤ L)) = true) ?_ _).trans
    (le_of_eq (tsum_congr fun j => ?_))
  · intro h _ hl
    cases hL : len h with
    | none => simp [hL] at hl
    | some L => exact hdom h L hL
  · have := hP j
    by_cases hj : P j
    · simp [hj, this.2 hj]
    · have hn : ¬ (len (uvSmallTupleToField j)).any (fun L => decide (R ≤ L)) = true :=
        fun h => hj (this.1 h)
      simp [hj, hn]

/-- The pinned chart mass of the long window at one receiving word, pointwise. -/
theorem uvLongWindowGen_pointwise_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T))
    (len : UVNativeFieldHistory T k → Option ℝ) (Rlong : ℝ)
    (hdom : ∀ (h : UVNativeFieldHistory T k) (L : ℝ), len h = some L →
      ∃ j : UVSmallTupleCarrier F T k, uvSmallTupleToField j = h)
    (P : UVSmallTupleCarrier F T k → Prop)
    (hP : ∀ j : UVSmallTupleCarrier F T k,
      (len (uvSmallTupleToField j)).any (fun L => decide (Rlong ≤ L)) = true ↔ P j)
    {κc sc Hs : ℝ} (hκc : 0 ≤ κc) (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) {n : ℕ} (i₀ : Fin (n+2))
    (z : Fin (n+2) → JetLeg × Q[T]) :
    ENNReal.ofReal (if (z i₀).2 = 0 then uvChartWordWeight Γ[T] κc sc z *
        ‖uvLongWindowGen F β ξ hT G S O ix cut r k V len Rlong (n+2)
          (fun i => (z i).1) (fun i => (z i).2)‖ else 0) ≤
      ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
        ∑' j : UVSmallTupleCarrier F T k, if P j then
          (if (z i₀).2 = 0 then ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r
            (uvSmallTupleToField j) (fun i => (z i).1) (fun i => (z i).2)‖ₑ else 0) else 0 := by
  by_cases hz : (z i₀).2 = 0
  · simp only [hz, if_true]
    rw [ENNReal.ofReal_mul (uvChartWordWeight_nonneg _ hsc0 z), ofReal_norm]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (uvChartWordWeight_le_exp_torus hκc hsc0 hsc1 hShape z)) le_rfl).trans ?_
    exact mul_le_mul' le_rfl (uvLongWindowGen_enorm_le F β ξ hT G S O ix cut r k V len Rlong hdom
      P hP (fun i => (z i).1) (fun i => (z i).2))
  · simp [hz]

/-- The pinned mass of the row of a carrier history under a long predicate. -/
theorem uvNativeRow_pinned_condP_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {k : ℕ} (P : UVSmallTupleCarrier F T k → Prop) (j : UVSmallTupleCarrier F T k) (n : ℕ)
    (i₀ : Fin (n+2)) :
    (∑ z : Fin (n+2) → JetLeg × Q[T], if P j then
      (if (z i₀).2 = 0 then ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r
        (uvSmallTupleToField j) (fun i => (z i).1) (fun i => (z i).2)‖ₑ else 0) else 0) ≤
    if P j ∧ j.2.val.degree = n + 2 then
      ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
          Fin.elim0‖ *
        (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
            (j.2.val.emitter (uvSlotOfDegree n i₀ j)).2) *
          ENNReal.ofReal ((uvExternalL1 T cut G.twist *
            uvReceivingColumnConst c₁ s κ₀ κ₁) ^ (n+1)))
    else 0 := by
  by_cases hP : P j
  · simp only [hP, if_true, true_and]
    exact uvNativeRow_pinned_enorm_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr j n i₀
  · simp [hP]

/-- **The pinned chart mass of the long window at an arbitrary length, at degree `n + 2`.** The
sum over the receiving words, with the receiving site of the slot `i₀` at the origin, of the chart
weight times the modulus of the long window is at most the chart exponential of the torus times the
sum over the long small-pattern tuple histories of degree `n + 2` of `‖b(h)‖` times the normalized
pinned leg at the emitting vertex of the slot times `(‖F‖₁ c)^{n+1}`. -/
theorem uvLongWindowGen_pinned_chartMass_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T))
    (len : UVNativeFieldHistory T k → Option ℝ) (Rlong : ℝ)
    (hdom : ∀ (h : UVNativeFieldHistory T k) (L : ℝ), len h = some L →
      ∃ j : UVSmallTupleCarrier F T k, uvSmallTupleToField j = h)
    (P : UVSmallTupleCarrier F T k → Prop)
    (hP : ∀ j : UVSmallTupleCarrier F T k,
      (len (uvSmallTupleToField j)).any (fun L => decide (Rlong ≤ L)) = true ↔ P j)
    {κc sc Hs : ℝ} (hκc : 0 ≤ κc) (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) (n : ℕ) (i₀ : Fin (n+2)) :
    ENNReal.ofReal (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i₀).2 = 0 then
      uvChartWordWeight Γ[T] κc sc z *
        ‖uvLongWindowGen F β ξ hT G S O ix cut r k V len Rlong (n+2)
          (fun i => (z i).1) (fun i => (z i).2)‖ else 0) ≤
    ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
      ∑' j : UVSmallTupleCarrier F T k,
        if P j ∧ j.2.val.degree = n + 2 then
          ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
              (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
              (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
              Fin.elim0‖ *
            (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
                (j.2.val.emitter (uvSlotOfDegree n i₀ j)).2) *
              ENNReal.ofReal ((uvExternalL1 T cut G.twist *
                uvReceivingColumnConst c₁ s κ₀ κ₁) ^ (n+1)))
        else 0 := by
  have hnonneg : ∀ z ∈ (Finset.univ : Finset (Fin (n+2) → JetLeg × Q[T])),
      0 ≤ (if (z i₀).2 = 0 then uvChartWordWeight Γ[T] κc sc z *
        ‖uvLongWindowGen F β ξ hT G S O ix cut r k V len Rlong (n+2)
          (fun i => (z i).1) (fun i => (z i).2)‖ else 0) := by
    intro z _
    split_ifs
    · exact mul_nonneg (uvChartWordWeight_nonneg _ hsc0 z) (norm_nonneg _)
    · exact le_rfl
  rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
  exact uv_pinned_sum_swap _ _ _ _
    (fun z => uvLongWindowGen_pointwise_le F β ξ hT G S O ix cut r k V len Rlong hdom P hP hκc hsc0
      hsc1 hShape i₀ z)
    (fun j => uvNativeRow_pinned_condP_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr P j n i₀)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
