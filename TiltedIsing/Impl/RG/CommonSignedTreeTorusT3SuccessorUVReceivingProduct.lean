-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLiftMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionReceivingRows
import Mathlib.Tactic

/-! # The receiving product of a native history

The `ℓ¹` norm over the receiving indices `(α_i, x_i)`, `i < d`, of the product of the receiving
coefficients of the `d` emitting slots of a native history is the product of the `ℓ¹` norms of the
single slots (`Finset.prod_univ_sum`). Each is bounded by `uvNativeFieldHistoryReceiving_l1_le`
and the volume factors of the lift masses cancel over the colour balanced emitting word
(`uvSlotLiftMass_prod_emitting`). Hence the product is at most `(‖F‖₁ · 2Λ)^d`, uniformly in the
history, the volume and the receiving sites. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Summing a product over the product index set factors into the product of the sums. -/
theorem uvPi_sum_prod {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
    (f : ∀ i, κ i → ℝ) :
    ∑ z : ∀ i, κ i, ∏ i, f i (z i) = ∏ i, ∑ w, f i w := by
  rw [Finset.prod_univ_sum]
  simp

/-- The `ℓ¹` norm over the receiving indices of the product of the receiving coefficients of the
`d` emitting slots of a native history. -/
theorem uvNativeFieldHistoryReceiving_product_l1_le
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
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n) :
    ∑ z : Fin (physicalT3OuterEmittedDegree h) → JetLeg × Q[T],
        ∏ i, ‖uvNativeFieldHistoryReceiving G S O ix cut r (physicalT3OuterEmittingLabel h i) (z i)‖ ≤
      (uvExternalL1 T cut G.twist *
        (2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
          (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹))) ^
        physicalT3OuterEmittedDegree h := by
  set c : ℝ := 2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
    (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹) with hc
  rw [uvPi_sum_prod (fun i w => ‖uvNativeFieldHistoryReceiving G S O ix cut r
    (physicalT3OuterEmittingLabel h i) w‖)]
  calc ∏ i : Fin (physicalT3OuterEmittedDegree h),
        ∑ w, ‖uvNativeFieldHistoryReceiving G S O ix cut r (physicalT3OuterEmittingLabel h i) w‖
      ≤ ∏ i : Fin (physicalT3OuterEmittedDegree h),
          (uvSlotLiftMass cut G.twist r G.sites (physicalT3OuterEmittingLabel h i) * c) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun w _ => norm_nonneg _)
          fun i _ => ?_
        exact uvNativeFieldHistoryReceiving_l1_le G S O hR hC H hs1 hk0 hk1 hq ix cut r _
    _ = (∏ i : Fin (physicalT3OuterEmittedDegree h),
          uvSlotLiftMass cut G.twist r G.sites (physicalT3OuterEmittingLabel h i)) *
          c ^ physicalT3OuterEmittedDegree h := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by
        rw [uvSlotLiftMass_prod_emitting h cut G.twist hr G.sites]
        exact (mul_pow _ _ _).symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
