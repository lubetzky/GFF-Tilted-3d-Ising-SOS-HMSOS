-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGen
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowMass
import Mathlib.Tactic

/-! # The summed pinned masses of the long window at a length with an extra term

The length of the cut is `regularLength j + ext j sl`, where `sl` is the slot of the pinned
receiving coordinate and `ext` is any real function of a carrier history and a slot (in the
application, the displacement of the emitter of the slot from the pinned root plus a margin). For
every degree `n + 2` and slot `i` the long window at length `lenF n i` has the pinned chart mass
`uvLongPinMassGen`; the sum over `n` of the scale-weighted largest pinned masses is at most the
chart exponential of the torus times `s^{-2} Ā^{-1}` times the sum over the carrier of the weights
`uvLongBodyGen`, as in `uvNativeLongWindow_chartMass_tsum_le`, which is the case `ext = 0`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The pinned chart mass at the slot `i` of the long window at degree `n + 2` and length
`lenF n i`. -/
@[expose] noncomputable def uvLongPinMassGen
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T))
    (lenF : ∀ n : ℕ, Fin (n + 2) → UVNativeFieldHistory T k → Option ℝ)
    (Rlong κc sc : ℝ) (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  ∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
    uvChartWordWeight Γ[T] κc sc z *
      ‖uvLongWindowGen F β ξ hT G S O ix cut r k V (lenF n i) Rlong (n+2)
        (fun i => (z i).1) (fun i => (z i).2)‖ else 0

/-- The per-degree weight of the carrier: the pinned row bound at degree `n + 2` and the slot `sl`,
for the histories whose extended length reaches `Rlong`. -/
@[expose] noncomputable def uvLongRowWeightGen
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (A Rlong : ℝ) (ext : ∀ j : UVSmallTupleCarrier F T k, Fin j.2.val.degree → ℝ) (n : ℕ)
    (j : UVSmallTupleCarrier F T k) (sl : Fin j.2.val.degree) : ℝ≥0∞ :=
  if Rlong ≤ j.2.val.regularLength F hT j.1 + ext j sl ∧ j.2.val.degree = n + 2 then
    ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
        Fin.elim0‖ *
      (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (j.2.val.emitter sl).2) *
        ENNReal.ofReal (A ^ (n + 1)))
  else 0

/-- The scale-weighted pinned chart mass at degree `n + 2` is at most the sum over the carrier of
the weighted row weights, for the slot `i₀` of largest pinned mass. -/
theorem uvLongPinMassGen_term_tsum_le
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
    (lenF : ∀ n : ℕ, Fin (n + 2) → UVNativeFieldHistory T k → Option ℝ) (Rlong : ℝ)
    (ext : ∀ j : UVSmallTupleCarrier F T k, Fin j.2.val.degree → ℝ)
    (hdom : ∀ n i (h : UVNativeFieldHistory T k) (L : ℝ), lenF n i h = some L →
      ∃ j : UVSmallTupleCarrier F T k, uvSmallTupleToField j = h)
    (hlen : ∀ n i (j : UVSmallTupleCarrier F T k),
      (lenF n i (uvSmallTupleToField j)).any (fun L => decide (Rlong ≤ L)) = true ↔
        Rlong ≤ j.2.val.regularLength F hT j.1 + ext j (uvSlotOfDegree n i j))
    {κc sc Hs : ℝ} (ρ : ℝ) (hρ : 0 < ρ) (hκc : 0 ≤ κc) (hsc : 0 < sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) (n : ℕ) (i₀ : Fin (n + 2)) :
    ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) *
        uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n i₀) ≤
      ∑' j : UVSmallTupleCarrier F T k,
        ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
          (ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
            uvLongRowWeightGen F β ξ hT G S O ix cut r
              (uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) Rlong ext n j
              (uvSlotOfDegree n i₀ j)) := by
  have h2 := uvLongWindowGen_pinned_chartMass_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr
    k V (lenF n i₀) Rlong (hdom n i₀)
    (fun j => Rlong ≤ j.2.val.regularLength F hT j.1 + ext j (uvSlotOfDegree n i₀ j))
    (hlen n i₀) hκc hsc.le hsc1 hShape n i₀
  have hc : 0 ≤ ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) := by positivity
  rw [ENNReal.ofReal_mul hc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl h2

/-- The collected weight of a carrier history whose extended length at the slot of largest pinned
mass reaches `Rlong`: weight `t^d` of the degree `d`, the modulus of the BBF factor and the
normalized pinned leg at the emitting vertex of that slot. -/
@[expose] noncomputable def uvLongBodyGen
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (t Rlong : ℝ) (ext : ∀ j : UVSmallTupleCarrier F T k, Fin j.2.val.degree → ℝ)
    (istar : ∀ n : ℕ, Fin (n + 2)) (j : UVSmallTupleCarrier F T k) : ℝ≥0∞ :=
  if Rlong ≤ j.2.val.regularLength F hT j.1 +
      ext j (uvDegreeSlot istar j.2.val.degree j.2.property) then
    (ENNReal.ofReal (t ^ j.2.val.degree) *
      ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
        Fin.elim0‖ₑ) *
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
        (j.2.val.emitter (uvDegreeSlot istar j.2.val.degree j.2.property)).2)
  else 0

theorem uvLongRowWeightGen_le_body_of_long
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} {ρ sc A Ā E : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hA : 0 ≤ A) (hĀ : 0 < Ā)
    (hAĀ : A ≤ Ā) (hE : 0 ≤ E) (Rlong : ℝ)
    (ext : ∀ j : UVSmallTupleCarrier F T k, Fin j.2.val.degree → ℝ)
    (istar : ∀ n : ℕ, Fin (n + 2))
    (j : UVSmallTupleCarrier F T k)
    (hL : Rlong ≤ j.2.val.regularLength F hT j.1 +
      ext j (uvDegreeSlot istar j.2.val.degree j.2.property))
    (hd : 2 ≤ j.2.val.degree) :
    ENNReal.ofReal (ρ ^ (j.2.val.degree - 2 + 2) *
        sc ^ (((j.2.val.degree - 2 + 2 : ℕ) : ℝ) / 2 - 2)) *
      (ENNReal.ofReal E * uvLongRowWeightGen F β ξ hT G S O ix cut r A Rlong ext
        (j.2.val.degree - 2) j
        (uvSlotOfDegree (j.2.val.degree - 2) (istar (j.2.val.degree - 2)) j)) ≤
    ENNReal.ofReal (E * (sc⁻¹ ^ 2 * Ā⁻¹)) *
      uvLongBodyGen F β ξ hT G S O ix cut r (ρ * Real.sqrt sc * Ā) Rlong ext istar j := by
  have hdeg : j.2.val.degree = j.2.val.degree - 2 + 2 := by omega
  have hslot : uvSlotOfDegree (j.2.val.degree - 2) (istar (j.2.val.degree - 2)) j =
      uvDegreeSlot istar j.2.val.degree j.2.property :=
    Fin.ext ((uvSlotOfDegree_val _ j hdeg).trans (uvDegreeSlot_val istar j.2.property hdeg).symm)
  rw [hslot]
  have e1 : uvLongRowWeightGen F β ξ hT G S O ix cut r A Rlong ext (j.2.val.degree - 2) j
      (uvDegreeSlot istar j.2.val.degree j.2.property) =
      ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
        Fin.elim0‖ *
      (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
          (j.2.val.emitter (uvDegreeSlot istar j.2.val.degree j.2.property)).2) *
        ENNReal.ofReal (A ^ (j.2.val.degree - 2 + 1))) :=
    if_pos ⟨hL, hdeg⟩
  have e2 : uvLongBodyGen F β ξ hT G S O ix cut r (ρ * Real.sqrt sc * Ā) Rlong ext istar j =
      (ENNReal.ofReal ((ρ * Real.sqrt sc * Ā) ^ j.2.val.degree) *
      ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
        Fin.elim0‖ₑ) *
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
        (j.2.val.emitter (uvDegreeSlot istar j.2.val.degree j.2.property)).2) :=
    if_pos hL
  rw [e1, e2]
  exact uv_scalar_combine_deg hρ hsc hA hĀ hAĀ hE _
    (uvPinnedLegNorm_nonneg G S O ix cut r
      (j.2.val.emitter (uvDegreeSlot istar j.2.val.degree j.2.property)).2) hd

/-- The row weight vanishes unless the extended length reaches `R` and the degree is `n + 2`. -/
theorem uvLongRowWeightGen_eq_zero
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (A Rlong : ℝ) (ext : ∀ j : UVSmallTupleCarrier F T k, Fin j.2.val.degree → ℝ)
    (n : ℕ) (j : UVSmallTupleCarrier F T k) (sl : Fin j.2.val.degree)
    (h : ¬ (Rlong ≤ j.2.val.regularLength F hT j.1 + ext j sl ∧ j.2.val.degree = n + 2)) :
    uvLongRowWeightGen F β ξ hT G S O ix cut r A Rlong ext n j sl = 0 :=
  if_neg h

/-- **The summed scale-weighted pinned masses of the long window at an extended length.** For a torus
of shape norm at most `Hs`, the sum over `n` of `ρ^(n+2) s^((n+2)/2-2)` times the largest pinned
chart mass of the long window at degree `n + 2` is at most `exp(κ sqrt(s (2 Hs N))) s^{-2} Ā^{-1}`
times the sum over the carrier of the weights `uvLongBodyGen`, `t = ρ sqrt(s) Ā`,
`Ā ≥ ‖F‖₁ c`. -/
theorem uvLongWindowGen_pinMass_tsum_le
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
    (lenF : ∀ n : ℕ, Fin (n + 2) → UVNativeFieldHistory T k → Option ℝ) (Rlong : ℝ)
    (ext : ∀ j : UVSmallTupleCarrier F T k, Fin j.2.val.degree → ℝ)
    (hdom : ∀ n i (h : UVNativeFieldHistory T k) (L : ℝ), lenF n i h = some L →
      ∃ j : UVSmallTupleCarrier F T k, uvSmallTupleToField j = h)
    (hlen : ∀ n i (j : UVSmallTupleCarrier F T k),
      (lenF n i (uvSmallTupleToField j)).any (fun L => decide (Rlong ≤ L)) = true ↔
        Rlong ≤ j.2.val.regularLength F hT j.1 + ext j (uvSlotOfDegree n i j))
    {κc sc Hs : ℝ} (ρ : ℝ) (hρ : 0 < ρ) (hκc : 0 ≤ κc) (hsc : 0 < sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) {Ā : ℝ} (hĀ : 0 < Ā)
    (hA : uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Ā) :
    ∃ istar : ∀ n : ℕ, Fin (n + 2),
      (∀ n i, uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n i ≤
        uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n (istar n)) ∧
      ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) *
          uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n (istar n)) ≤
        ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) *
            (sc⁻¹ ^ 2 * Ā⁻¹)) *
          ∑' j : UVSmallTupleCarrier F T k,
            uvLongBodyGen F β ξ hT G S O ix cut r (ρ * Real.sqrt sc * Ā) Rlong ext istar j := by
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hk0 0)
  have hκ₁ : 0 ≤ κ₁ := ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hk1 0))
  have hA0 : 0 ≤ uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ :=
    mul_nonneg (uvExternalL1_nonneg T cut _)
      (uvReceivingColumnConst_nonneg H.line_pos H.scale_pos hκ₀ hκ₁ hq)
  have hex : ∀ n : ℕ, ∃ i₀ : Fin (n + 2), ∀ i,
      uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n i ≤
        uvLongPinMassGen F β ξ hT G S O ix cut r k V lenF Rlong κc sc n i₀ :=
    fun n => Finite.exists_max _
  choose istar hist using hex
  refine ⟨istar, hist, ?_⟩
  have hE : 0 ≤ Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) := (Real.exp_pos _).le
  exact uv_collect_by_degree (fun n j => ENNReal.ofReal (ρ ^ (n + 2) *
      sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
      (ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
        uvLongRowWeightGen F β ξ hT G S O ix cut r
          (uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) Rlong ext n j
          (uvSlotOfDegree n (istar n) j)))
    (fun n => uvLongPinMassGen_term_tsum_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr k V
      lenF Rlong ext hdom hlen ρ hρ hκc hsc hsc1 hShape n (istar n))
    (fun n j hn => by
      rw [uvLongRowWeightGen_eq_zero F β ξ hT G S O ix cut r _ Rlong ext n j _ (fun h => hn h.2),
        mul_zero, mul_zero])
    (fun j => by
      by_cases hc : Rlong ≤ j.2.val.regularLength F hT j.1 +
          ext j (uvDegreeSlot istar j.2.val.degree j.2.property) ∧ 2 ≤ j.2.val.degree
      · exact uvLongRowWeightGen_le_body_of_long F β ξ hT G S O ix cut r hρ hsc hA0 hĀ hA hE Rlong
          ext istar j hc.1 hc.2
      · have hz : uvLongRowWeightGen F β ξ hT G S O ix cut r
            (uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) Rlong ext
            (j.2.val.degree - 2) j (uvSlotOfDegree (j.2.val.degree - 2)
              (istar (j.2.val.degree - 2)) j) = 0 := by
          refine uvLongRowWeightGen_eq_zero F β ξ hT G S O ix cut r _ Rlong ext _ j _ (fun h => ?_)
          have hdeg : j.2.val.degree = j.2.val.degree - 2 + 2 := h.2
          have hslot : uvSlotOfDegree (j.2.val.degree - 2) (istar (j.2.val.degree - 2)) j =
              uvDegreeSlot istar j.2.val.degree j.2.property :=
            Fin.ext ((uvSlotOfDegree_val _ j hdeg).trans
              (uvDegreeSlot_val istar j.2.property hdeg).symm)
          have h1 := h.1
          rw [hslot] at h1
          exact hc ⟨h1, by omega⟩
        rw [hz, mul_zero, mul_zero]
        exact zero_le)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
