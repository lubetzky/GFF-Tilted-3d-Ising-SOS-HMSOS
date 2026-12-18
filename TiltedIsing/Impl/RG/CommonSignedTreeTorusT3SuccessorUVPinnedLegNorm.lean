-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedProduct
import Mathlib.Tactic

/-! # The normalized pinned leg on the emitting vertices

The pinned leg of an emitting slot divided by its volume factor `κ_c` is a function of the emitting
vertex, a pair of a site of the quotient and a colour. Its sum over all vertices is at most
`#JetLeg ‖F‖₁ (Λ_W + Λ_B)`, uniformly in the volume, by the column bounds of
`uvPinnedLeg_sum_white_le` and `uvPinnedLeg_sum_black_le`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Z[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The normalized pinned leg of an emitting vertex: the colour is white for the `true` flag. -/
@[expose] noncomputable def uvPinnedLegNorm {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T])
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ :=
  uvPinnedLeg G S O ix cut r ((rgBerezinCoordinateIndex T).symm x.1, if x.2 then 0 else 1) /
    uvSlotKappa T (if x.2 then 0 else 1)

theorem uvPinnedLegNorm_nonneg {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T])
    (cut : TorusFirstStepCutoff) (r : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    0 ≤ uvPinnedLegNorm G S O ix cut r x :=
  div_nonneg (uvPinnedLeg_nonneg _ _ _ _ _ _ _) (uvSlotKappa_pos _ _).le

/-- At the vertex of an emitting label the normalized leg is the pinned leg of the label divided
by its volume factor. -/
theorem uvPinnedLegNorm_label {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T])
    (cut : TorusFirstStepCutoff) (r : ℝ) (p : Fin (Fintype.card X[T]) × Fin 2) :
    uvPinnedLegNorm G S O ix cut r (rgBerezinCoordinateIndex T p.1, decide (p.2 = 0)) =
      uvPinnedLeg G S O ix cut r p / uvSlotKappa T p.2 := by
  have hc : (if decide (p.2 = 0) = true then (0 : Fin 2) else 1) = p.2 := by
    have : ∀ c : Fin 2, (if decide (c = 0) = true then (0 : Fin 2) else 1) = c := by decide
    exact this _
  unfold uvPinnedLegNorm
  simp only [Equiv.symm_apply_apply]
  rw [hc]

/-- The sum of the normalized pinned leg over the emitting vertices. -/
theorem uvPinnedLegNorm_tsum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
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
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
        ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x)) ≤
      ENNReal.ofReal (Fintype.card JetLeg * uvExternalL1 T cut G.twist *
        ((1 + (κ₀ + κ₁) * (2 * (Fintype.card JetMultiIndex * (c₁ / s))) *
          (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹) +
        (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹)) := by
  have hW := uvPinnedLeg_sum_white_le G S O hR hC H hs1 hk0 hk1 hq ix cut hr
  have hB := uvPinnedLeg_sum_black_le G S O hR hC H hs1 hk0 hk1 hq ix cut hr
  have hk0' := uvSlotKappa_pos T 0
  have hk1' := uvSlotKappa_pos T 1
  have e0 : uvSlotKappa T 0 = Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) := by
    simp [uvSlotKappa]
  have e1 : uvSlotKappa T 1 = (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) := by
    simp [uvSlotKappa]
  have hsplit : (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
        ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x)) =
      ∑' (a : X[T]), ∑' (b : Bool), ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (a, b)) :=
    ENNReal.tsum_prod (f := fun a b => ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (a, b)))
  rw [hsplit]
  simp_rw [tsum_fintype, Fintype.sum_bool]
  have hadd : ∀ x : X[T], ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (x, true)) +
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (x, false)) =
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (x, true) +
        uvPinnedLegNorm G S O ix cut r (x, false)) := fun x =>
    (ENNReal.ofReal_add (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _)
      (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _)).symm
  simp_rw [hadd]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
      exact add_nonneg (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _) (uvPinnedLegNorm_nonneg _ _ _ _ _ _ _))]
  · refine ENNReal.ofReal_le_ofReal ?_
    simp only [uvPinnedLegNorm, ite_true, Bool.false_eq_true, ite_false]
    rw [Finset.sum_add_distrib]
    have hs0 : ∑ q : X[T], uvPinnedLeg G S O ix cut r ((rgBerezinCoordinateIndex T).symm q, 0) /
        uvSlotKappa T 0 = (∑ i : Fin (Fintype.card X[T]), uvPinnedLeg G S O ix cut r (i, 0)) /
          uvSlotKappa T 0 := by
      rw [Finset.sum_div]
      exact Equiv.sum_comp (rgBerezinCoordinateIndex T).symm
        (fun i => uvPinnedLeg G S O ix cut r (i, 0) / uvSlotKappa T 0)
    have hs1' : ∑ q : X[T], uvPinnedLeg G S O ix cut r ((rgBerezinCoordinateIndex T).symm q, 1) /
        uvSlotKappa T 1 = (∑ i : Fin (Fintype.card X[T]), uvPinnedLeg G S O ix cut r (i, 1)) /
          uvSlotKappa T 1 := by
      rw [Finset.sum_div]
      exact Equiv.sum_comp (rgBerezinCoordinateIndex T).symm
        (fun i => uvPinnedLeg G S O ix cut r (i, 1) / uvSlotKappa T 1)
    rw [hs0, hs1']
    have hA : (∑ i : Fin (Fintype.card X[T]), uvPinnedLeg G S O ix cut r (i, 0)) /
        uvSlotKappa T 0 ≤ Fintype.card JetLeg * uvExternalL1 T cut G.twist *
        (1 + (κ₀ + κ₁) * (2 * (Fintype.card JetMultiIndex * (c₁ / s))) *
          (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹) := by
      rw [div_le_iff₀ hk0', e0]
      calc _ ≤ _ := hW
        _ = _ := by ring
    have hB' : (∑ i : Fin (Fintype.card X[T]), uvPinnedLeg G S O ix cut r (i, 1)) /
        uvSlotKappa T 1 ≤ Fintype.card JetLeg * uvExternalL1 T cut G.twist *
        (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹ := by
      rw [div_le_iff₀ hk1', e1]
      calc _ ≤ _ := hB
        _ = _ := by ring
    linarith

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
