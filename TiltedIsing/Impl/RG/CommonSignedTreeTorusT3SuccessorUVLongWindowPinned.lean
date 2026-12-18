-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowCarrier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTorusChartWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVEmitterLabel
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVAlternationPin
import Mathlib.Tactic

/-! # The pinned chart mass of the native long window at one degree

The long part `uvNativeLongWindow` of the native window at order `k + 1` is the sum of the rows of
the native field histories of owners in `V` and of regular length at least `R`. At degree `n + 2`
and a pinned slot `i₀`, the pinned chart mass of this window is at most the chart exponential
`exp(κ sqrt(s (2 H N)))` (the diameter bound of a torus of shape norm at most `H`) times the sum,
over the small-pattern tuple histories of degree `n + 2` and regular length at least `R`, of
`‖b(h)‖` times the normalized pinned leg at the emitting vertex of the slot times
`(‖F‖₁ c)^{n+1}`: the domination of the window by the carrier
(`uv_long_sum_enorm_le`), the chart weight bound (`uvChartWordWeight_le_exp_torus`), and the pinned
mass of one row (`uvNativeFieldHistoryRow_pinned_le`). -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The column constant of the receiving factors: twice the bound `Λ` of the column sums. -/
@[expose] noncomputable def uvReceivingColumnConst (c₁ s κ₀ κ₁ : ℝ) : ℝ :=
  2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
    (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹)

/-- The long part of the native window at order `k + 1`: the rows of the histories with owners in
`V` and regular length at least `R`. -/
@[expose] noncomputable def uvNativeLongWindow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (R : ℝ) (d : ℕ)
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) : ℂ :=
  letI : Fintype (UVNativeFieldHistory T k) := by
    unfold UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  ∑ h ∈ Finset.univ.filter (fun h : UVNativeFieldHistory T k => ∀ v, h.val.1 v ∈ V),
    if (uvNativeFieldHistoryLength F hT h).any (fun L => decide (R ≤ L)) then
      uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x else 0

/-- The emitted slot of a tuple history of degree `n + 2` corresponding to a slot `i₀`. -/
noncomputable def uvSlotOfDegree {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {k : ℕ} (n : ℕ) (i₀ : Fin (n+2)) (j : UVSmallTupleCarrier D T k) :
    Fin j.2.val.degree :=
  if h : j.2.val.degree = n + 2 then Fin.cast h.symm i₀ else ⟨0, j.2.property⟩

/-- At degree `n + 2` the slot corresponding to `i₀` has the value of `i₀`. -/
theorem uvSlotOfDegree_val {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {k : ℕ} {n : ℕ} (i₀ : Fin (n+2)) (j : UVSmallTupleCarrier D T k)
    (hd : j.2.val.degree = n + 2) : (uvSlotOfDegree n i₀ j).val = i₀.val := by
  unfold uvSlotOfDegree
  rw [dif_pos hd]
  rfl

/-- The modulus of the long window is at most the sum over the carrier of the moduli of the rows of
the long tuple histories. -/
theorem uvNativeLongWindow_enorm_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (R : ℝ) {d : ℕ}
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
    ‖uvNativeLongWindow F β ξ hT G frame O ix cut r k V R d α x‖ₑ ≤
      ∑' j : UVSmallTupleCarrier F T k,
        if R ≤ j.2.val.regularLength F hT j.1 then
          ‖uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r (uvSmallTupleToField j) α x‖ₑ
        else 0 := by
  unfold uvNativeLongWindow
  refine (uv_long_sum_enorm_le (uvSmallTupleToField (D := F) (T := T) (k := k))
    uvSmallTupleToField_injective _
    (fun h => (uvNativeFieldHistoryLength F hT h).any (fun L => decide (R ≤ L)) = true)
    ?_ _).trans (le_of_eq (tsum_congr fun j => ?_))
  · intro h _ hl
    cases hL : uvNativeFieldHistoryLength F hT h with
    | none => simp [hL] at hl
    | some L => exact uvNativeFieldHistoryLength_isSome hT h hL
  · simp only [uvNativeFieldHistoryLength_toField, Option.any_some, decide_eq_true_eq]

/-- The normalized pinned leg at the emitting vertex of a slot of a carrier history is the pinned
leg of the emitting label of the image history divided by its volume factor. -/
theorem uvPinnedLegNorm_emitter_slot {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ) {k : ℕ}
    (j : UVSmallTupleCarrier F T k) (i : Fin j.2.val.degree) :
    uvPinnedLegNorm G S O ix cut r (j.2.val.emitter i).2 =
      uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val i) /
        uvSlotKappa T (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val i).2 :=
  uvPinnedLegNorm_emitter G S O ix cut r j.2.val i (fun _ => 0)

/-- The normalized pinned leg at the emitting vertex of the slot corresponding to `i₀`, in the
form of the pinned mass bound of the row. -/
theorem uvPinnedLegNorm_emitter_slot_cast {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ) {k : ℕ}
    (j : UVSmallTupleCarrier F T k) {n : ℕ} (i₀ : Fin (n+2))
    (e : n + 2 = physicalT3OuterEmittedDegree (uvSmallTupleToField j).val) :
    uvPinnedLegNorm G S O ix cut r (j.2.val.emitter (uvSlotOfDegree n i₀ j)).2 =
      uvPinnedLeg G S O ix cut r
          (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val (Fin.cast e i₀)) /
        uvSlotKappa T (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val
          (Fin.cast e i₀)).2 := by
  have hd : j.2.val.degree = n + 2 := e.symm
  have h1 : uvSlotOfDegree n i₀ j = ⟨i₀.1, by rw [hd]; exact i₀.2⟩ := by
    unfold uvSlotOfDegree
    simp only [hd, ↓reduceDIte]
    rfl
  have key : ∀ a b : Fin (physicalT3OuterEmittedDegree (uvSmallTupleToField j).val), a = b →
      uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val a) /
        uvSlotKappa T (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val a).2 =
      uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val b) /
        uvSlotKappa T (physicalT3OuterEmittingLabel (uvSmallTupleToField j).val b).2 := by
    intro a b h
    subst h
    rfl
  refine (uvPinnedLegNorm_emitter_slot G S O ix cut r j (uvSlotOfDegree n i₀ j)).trans ?_
  refine key _ _ (Fin.ext ?_)
  show (uvSlotOfDegree n i₀ j).val = i₀.val
  rw [h1]

private theorem uvOfReal_pinned_aux {P nb lg L' A A' : ℝ} (n : ℕ) (hnb : 0 ≤ nb) (hlg : 0 ≤ lg)
    (hl : lg = L') (hA : A = A') (h : P ≤ nb * (L' * A' ^ (n + 2 - 1))) :
    ENNReal.ofReal P ≤ ENNReal.ofReal nb * (ENNReal.ofReal lg * ENNReal.ofReal (A ^ (n + 1))) := by
  subst hl
  subst hA
  rw [← ENNReal.ofReal_mul hlg, ← ENNReal.ofReal_mul hnb]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  rw [show n + 2 - 1 = n + 1 from by omega]

/-- The pinned absolute mass of the row of one small-pattern tuple history in the carrier, in
`ℝ≥0∞`: it vanishes unless the degree is `n + 2`, and is bounded by `‖b(h)‖` times the normalized
pinned leg at the emitting vertex of the slot times `(‖F‖₁ c)^{n+1}`. -/
theorem uvNativeRow_pinned_enorm_le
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
    {k : ℕ} (j : UVSmallTupleCarrier F T k) (n : ℕ) (i₀ : Fin (n+2)) :
    (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i₀).2 = 0 then
      ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r (uvSmallTupleToField j)
        (fun i => (z i).1) (fun i => (z i).2)‖ₑ else 0) ≤
    if j.2.val.degree = n + 2 then
      ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
          Fin.elim0‖ *
        (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
            (j.2.val.emitter (uvSlotOfDegree n i₀ j)).2) *
          ENNReal.ofReal ((uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) ^ (n+1)))
    else 0 := by
  by_cases hd : j.2.val.degree = n + 2
  · rw [if_pos hd]
    have e : n + 2 = physicalT3OuterEmittedDegree (uvSmallTupleToField j).val := hd.symm
    have hp := uvNativeFieldHistoryRow_pinned_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr
      (uvSmallTupleToField j) e i₀
    have hsum : (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i₀).2 = 0 then
        ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r (uvSmallTupleToField j)
          (fun i => (z i).1) (fun i => (z i).2)‖ₑ else 0) =
        ENNReal.ofReal (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i₀).2 = 0 then
        ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r (uvSmallTupleToField j)
          (fun i => (z i).1) (fun i => (z i).2)‖ else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => by split_ifs <;> positivity)]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs
      · exact (ofReal_norm _).symm
      · simp
    rw [hsum]
    have hleg := uvPinnedLegNorm_emitter_slot_cast G S O ix cut r j i₀ e
    exact uvOfReal_pinned_aux n (norm_nonneg _) (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _) hleg rfl hp
  · rw [if_neg hd]
    have hne : n + 2 ≠ physicalT3OuterEmittedDegree (uvSmallTupleToField j).val :=
      fun h => hd h.symm
    simp [uvNativeFieldHistoryRow_eq_zero_of_ne F β ξ hT G S O ix cut r (uvSmallTupleToField j) hne]

/-- Interchange of a finite sum with a sum over a carrier, for a pointwise domination. -/
theorem uv_pinned_sum_swap {Z C : Type*} [Fintype Z] (E : ℝ≥0∞) (g : Z → C → ℝ≥0∞)
    (b : C → ℝ≥0∞) (f : Z → ℝ≥0∞) (hpt : ∀ z, f z ≤ E * ∑' j, g z j)
    (hj : ∀ j, ∑ z, g z j ≤ b j) : ∑ z, f z ≤ E * ∑' j, b j := by
  calc ∑ z, f z ≤ ∑ z, E * ∑' j, g z j := Finset.sum_le_sum fun z _ => hpt z
    _ = E * ∑ z, ∑' j, g z j := by rw [Finset.mul_sum]
    _ = E * ∑' j, ∑ z, g z j := by
        congr 1
        exact (Summable.tsum_finsetSum (fun z _ => ENNReal.summable)).symm
    _ ≤ E * ∑' j, b j := mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hj)

/-- The pinned chart mass of the long window at one receiving word, pointwise: the chart weight is
at most the chart exponential of the torus and the modulus of the long window is at most the sum over
the carrier of the moduli of the long rows. -/
theorem uvNativeLongWindow_pointwise_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (Rlong : ℝ)
    {κc sc Hs : ℝ} (hκc : 0 ≤ κc) (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) {n : ℕ} (i₀ : Fin (n+2))
    (z : Fin (n+2) → JetLeg × Q[T]) :
    ENNReal.ofReal (if (z i₀).2 = 0 then uvChartWordWeight Γ[T] κc sc z *
        ‖uvNativeLongWindow F β ξ hT G S O ix cut r k V Rlong (n+2)
          (fun i => (z i).1) (fun i => (z i).2)‖ else 0) ≤
      ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
        ∑' j : UVSmallTupleCarrier F T k, if Rlong ≤ j.2.val.regularLength F hT j.1 then
          (if (z i₀).2 = 0 then ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r
            (uvSmallTupleToField j) (fun i => (z i).1) (fun i => (z i).2)‖ₑ else 0) else 0 := by
  by_cases hz : (z i₀).2 = 0
  · simp only [hz, if_true]
    rw [ENNReal.ofReal_mul (uvChartWordWeight_nonneg _ hsc0 z), ofReal_norm]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (uvChartWordWeight_le_exp_torus hκc hsc0 hsc1 hShape z)) le_rfl).trans ?_
    exact mul_le_mul' le_rfl (uvNativeLongWindow_enorm_le F β ξ hT G S O ix cut r k V Rlong
      (fun i => (z i).1) (fun i => (z i).2))
  · simp [hz]

/-- The pinned mass of the row of a carrier history under the length cut. -/
theorem uvNativeRow_pinned_cond_le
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
    {k : ℕ} (j : UVSmallTupleCarrier F T k) (Rlong : ℝ) (n : ℕ) (i₀ : Fin (n+2)) :
    (∑ z : Fin (n+2) → JetLeg × Q[T], if Rlong ≤ j.2.val.regularLength F hT j.1 then
      (if (z i₀).2 = 0 then ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r
        (uvSmallTupleToField j) (fun i => (z i).1) (fun i => (z i).2)‖ₑ else 0) else 0) ≤
    if Rlong ≤ j.2.val.regularLength F hT j.1 ∧ j.2.val.degree = n + 2 then
      ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
          Fin.elim0‖ *
        (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
            (j.2.val.emitter (uvSlotOfDegree n i₀ j)).2) *
          ENNReal.ofReal ((uvExternalL1 T cut G.twist *
            uvReceivingColumnConst c₁ s κ₀ κ₁) ^ (n+1)))
    else 0 := by
  by_cases hL : Rlong ≤ j.2.val.regularLength F hT j.1
  · simp only [hL, if_true, true_and]
    exact uvNativeRow_pinned_enorm_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr j n i₀
  · exact (le_of_eq (Finset.sum_eq_zero fun z _ => if_neg hL)).trans zero_le

/-- **The pinned chart mass of the native long window at degree `n + 2`.** The sum over the
receiving words, with the receiving site of the slot `i₀` at the origin, of the chart weight times
the modulus of the long window is at most the chart exponential of the torus (a bound on the
quotient diameter by `2 H N`) times the sum over the small-pattern tuple histories of degree `n + 2`
and regular length at least `R` of `‖b(h)‖` times the normalized pinned leg at the emitting vertex
of the slot times `(‖F‖₁ c)^{n+1}`. -/
theorem uvNativeLongWindow_pinned_chartMass_le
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
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (Rlong : ℝ)
    {κc sc Hs : ℝ} (hκc : 0 ≤ κc) (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) (n : ℕ) (i₀ : Fin (n+2)) :
    ENNReal.ofReal (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i₀).2 = 0 then
      uvChartWordWeight Γ[T] κc sc z *
        ‖uvNativeLongWindow F β ξ hT G S O ix cut r k V Rlong (n+2)
          (fun i => (z i).1) (fun i => (z i).2)‖ else 0) ≤
    ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
      ∑' j : UVSmallTupleCarrier F T k,
        if Rlong ≤ j.2.val.regularLength F hT j.1 ∧ j.2.val.degree = n + 2 then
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
        ‖uvNativeLongWindow F β ξ hT G S O ix cut r k V Rlong (n+2)
          (fun i => (z i).1) (fun i => (z i).2)‖ else 0) := by
    intro z _
    split_ifs
    · exact mul_nonneg (uvChartWordWeight_nonneg _ hsc0 z) (norm_nonneg _)
    · exact le_rfl
  rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
  exact uv_pinned_sum_swap _ _ _ _
    (fun z => uvNativeLongWindow_pointwise_le F β ξ hT G S O ix cut r k V Rlong hκc hsc0 hsc1
      hShape i₀ z)
    (fun j => uvNativeRow_pinned_cond_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr j Rlong
      n i₀)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
