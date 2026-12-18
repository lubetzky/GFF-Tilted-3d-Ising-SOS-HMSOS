-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReceivingProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLeg
import Mathlib.Tactic

/-! # The pinned receiving product of a native history

The sum over the receiving indices of the product of the receiving coefficients of the `d` emitting
slots of a native history, with the receiving site of one slot `i₀` pinned at the origin, factors
into the pinned leg of `i₀` and the `ℓ¹` norms of the other `d - 1` slots. The latter are
`κ_c ‖F‖₁ · 2Λ` with the volume factors `κ_0 = √V / N` for a white and `κ_1 = V / √V` for a black
slot; over a colour balanced emitting word `∏ κ_c = 1`, so the product over `d - 1` slots is
`κ_{c(i₀)}⁻¹ (‖F‖₁ · 2Λ)^{d-1}`. Hence the pinned product is at most the normalized pinned leg
`uvPinnedLeg / κ_{c(i₀)}`, whose sum over the emitting vertices is `≤ #JetLeg ‖F‖₁ (Λ_W + Λ_B)`,
times `(‖F‖₁ · 2Λ)^{d-1}`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Z[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The pinned sum of a product over the product index set: the pinned factor times the sums of
the other factors. -/
theorem uvPinned_sum_prod {β : Type*} [Fintype β] {d : ℕ} (f : Fin d → β → ℝ) (i₀ : Fin d)
    (pin : β → Prop) [DecidablePred pin] :
    ∑ z : Fin d → β, (if pin (z i₀) then ∏ i, f i (z i) else 0) =
      (∑ w, if pin w then f i₀ w else 0) * ∏ i ∈ Finset.univ.erase i₀, ∑ w, f i w := by
  classical
  let g (i : Fin d) (w : β) : ℝ := if i = i₀ then (if pin w then f i w else 0) else f i w
  have hpt (z : Fin d → β) : ∏ i, g i (z i) = if pin (z i₀) then ∏ i, f i (z i) else 0 := by
    by_cases hp : pin (z i₀)
    · rw [if_pos hp]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simp [g, hp]
      · simp [g, hi]
    · rw [if_neg hp]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hp])
  simp_rw [← hpt]
  rw [uvPi_sum_prod (fun i w => g i w), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  · simp [g]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [g, hi']

/-- The volume factor of an emitting slot of colour `c`. -/
@[expose] noncomputable def uvSlotKappa (T : RGTorusShape) (c : Fin 2) : ℝ :=
  if c = 0 then Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ)
  else (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ)

theorem uvSlotKappa_pos (T : RGTorusShape) (c : Fin 2) : 0 < uvSlotKappa T c := by
  have hN : (0 : ℝ) < Fintype.card X[T] := by exact_mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card Q[T] := by
    have : Fintype.card Q[T] = Fintype.card X[T] :=
      Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
    rw [this]; exact hN
  have hs : 0 < Real.sqrt (Fintype.card Q[T] : ℝ) := Real.sqrt_pos.mpr hV
  unfold uvSlotKappa
  split_ifs
  · positivity
  · positivity

theorem uvSlotLiftMass_eq_kappa {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card X[T]) × Fin 2) :
    uvSlotLiftMass cut y r out p = uvSlotKappa T p.2 * uvExternalL1 T cut y := by
  rw [uvSlotLiftMass_eq cut y hr out p]
  rfl

/-- Over a colour balanced emitting word the volume factors cancel. -/
theorem uvSlotKappa_prod_emitting {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) :
    ∏ i : Fin (physicalT3OuterEmittedDegree h),
        uvSlotKappa T (physicalT3OuterEmittingLabel h i).2 = 1 := by
  have hcard : Fintype.card Q[T] = Fintype.card X[T] :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hV : (0 : ℝ) < Fintype.card Q[T] := by
    rw [hcard]; exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card Q[T] : ℝ) := Real.sqrt_pos.mpr hV
  set κ0 : ℝ := Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) with hκ0
  set κ1 : ℝ := (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) with hκ1
  have hκ : κ0 * κ1 = 1 := by
    rw [hκ0, hκ1, ← hcard]
    field_simp
  unfold uvSlotKappa
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hbal := uvEmittingLabel_colour_card_eq h
  have hne : (Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
      ¬ (physicalT3OuterEmittingLabel h i).2 = 0) =
      Finset.univ.filter fun i : Fin (physicalT3OuterEmittedDegree h) =>
        (physicalT3OuterEmittingLabel h i).2 = 1 := by
    have hfin : ∀ c : Fin 2, (¬ c = 0) ↔ c = 1 := by decide
    exact Finset.filter_congr fun i _ => hfin _
  rw [hne, ← hbal, ← mul_pow, hκ, one_pow]

/-- The pinned receiving product of a native history: the normalized pinned leg of the pinned slot
times `(‖F‖₁ · 2Λ)^{d-1}`, uniformly in the history and the volume. -/
theorem uvNativeHistory_pinnedProduct_le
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
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ} (h : PhysicalTorusOuterHistory J k n)
    (i₀ : Fin (physicalT3OuterEmittedDegree h)) :
    ∑ z : Fin (physicalT3OuterEmittedDegree h) → JetLeg × Z[T],
        (if (z i₀).2 = 0 then ∏ i, ‖uvNativeFieldHistoryReceiving G S O ix cut r
          (physicalT3OuterEmittingLabel h i) (z i)‖ else 0) ≤
      (uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel h i₀) /
          uvSlotKappa T (physicalT3OuterEmittingLabel h i₀).2) *
        (uvExternalL1 T cut G.twist *
          (2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
            (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹))) ^
          (physicalT3OuterEmittedDegree h - 1) := by
  set c : ℝ := 2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
    (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹) with hc
  rw [uvPinned_sum_prod (fun i w => ‖uvNativeFieldHistoryReceiving G S O ix cut r
    (physicalT3OuterEmittingLabel h i) w‖) i₀ (fun w => w.2 = 0)]
  have hfirst : (∑ w : JetLeg × Z[T], if w.2 = 0 then ‖uvNativeFieldHistoryReceiving G S O ix cut r
      (physicalT3OuterEmittingLabel h i₀) w‖ else 0) =
      uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel h i₀) := by
    unfold uvPinnedLeg
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
  have hκpos (i) : 0 < uvSlotKappa T (physicalT3OuterEmittingLabel h i).2 := uvSlotKappa_pos _ _
  have hsecond : ∏ i ∈ Finset.univ.erase i₀, ∑ w, ‖uvNativeFieldHistoryReceiving G S O ix cut r
      (physicalT3OuterEmittingLabel h i) w‖ ≤
      (uvSlotKappa T (physicalT3OuterEmittingLabel h i₀).2)⁻¹ *
        (uvExternalL1 T cut G.twist * c) ^ (physicalT3OuterEmittedDegree h - 1) := by
    calc _ ≤ ∏ i ∈ Finset.univ.erase i₀,
          (uvSlotKappa T (physicalT3OuterEmittingLabel h i).2 *
            (uvExternalL1 T cut G.twist * c)) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun w _ => norm_nonneg _)
            fun i _ => ?_
          have h1 := uvNativeFieldHistoryReceiving_l1_le G S O hR hC H hs1 hk0 hk1 hq ix cut r
            (physicalT3OuterEmittingLabel h i)
          have h2 := uvSlotLiftMass_eq_kappa cut G.twist hr G.sites (physicalT3OuterEmittingLabel h i)
          unfold uvSlotLiftMass at h2
          rw [h2] at h1
          calc _ ≤ _ := h1
            _ = _ := by rw [hc]; ring
      _ = (∏ i ∈ Finset.univ.erase i₀, uvSlotKappa T (physicalT3OuterEmittingLabel h i).2) *
          (uvExternalL1 T cut G.twist * c) ^ (physicalT3OuterEmittedDegree h - 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
      _ = _ := by
          congr 1
          have hall := uvSlotKappa_prod_emitting h
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)] at hall
          exact eq_inv_of_mul_eq_one_right hall
  rw [hfirst]
  calc _ ≤ uvPinnedLeg G S O ix cut r (physicalT3OuterEmittingLabel h i₀) *
        ((uvSlotKappa T (physicalT3OuterEmittingLabel h i₀).2)⁻¹ *
          (uvExternalL1 T cut G.twist * c) ^ (physicalT3OuterEmittedDegree h - 1)) :=
        mul_le_mul_of_nonneg_left hsecond (uvPinnedLeg_nonneg _ _ _ _ _ _ _)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
