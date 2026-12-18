-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowPinned
import Mathlib.Tactic

/-! # The chart mass of the native long window, summed over the degrees

The weighted chart mass of the alternating pinned coefficients of the long window at degree `n + 2`
is `ρ^(n+2) s^((n+2)/2 - 2)` times the largest pinned mass over the `n + 2` slots
(`uvPinnedWindow_chartMass_le`). The largest pinned mass is at most the chart exponential of the
torus times the sum over the carrier of degree `n + 2` of the pinned row masses
(`uvNativeLongWindow_pinned_chartMass_le`). Summing over `n` and collecting by the degree of the
history gives the weight `t^d` with `t = ρ sqrt(s) Ā`, `Ā ≥ ‖F‖₁ c`, of the tuple lemma, times
`s^{-2} Ā^{-1}`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The column constant is nonnegative under the hypotheses of the pinned row bound. -/
theorem uvReceivingColumnConst_nonneg {c₁ s κ₀ κ₁ : ℝ} (hc₁ : 0 < c₁) (hs : 0 < s)
    (hκ₀ : 0 ≤ κ₀) (hκ₁ : 0 ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1) :
    0 ≤ uvReceivingColumnConst c₁ s κ₀ κ₁ := by
  unfold uvReceivingColumnConst
  have hx : 0 < 1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) := by linarith
  positivity

/-- The slot of a tuple history of degree `d` at which the pinned mass is largest: the slot
`istar (d - 2)` of the largest pinned mass at degree `d`, and the slot `0` below degree `2`. -/
noncomputable def uvDegreeSlot (istar : ∀ n : ℕ, Fin (n+2)) (d : ℕ) (hd : 0 < d) : Fin d :=
  if h : 2 ≤ d then Fin.cast (by omega) (istar (d - 2)) else ⟨0, hd⟩

/-- At degree `n + 2` the slot of largest pinned mass is `istar n`. -/
theorem uvDegreeSlot_val (istar : ∀ n : ℕ, Fin (n+2)) {d n : ℕ} (hd : 0 < d) (e : d = n + 2) :
    (uvDegreeSlot istar d hd).val = (istar n).val := by
  subst e
  unfold uvDegreeSlot
  rw [dif_pos (by omega)]
  simp only [Fin.val_cast]
  congr 2

/-- Collecting a double sum by the degree. -/
theorem uv_tsum_by_degree {C : Type*} (deg : C → ℕ) (f : ℕ → C → ℝ≥0∞)
    (hf : ∀ n j, deg j ≠ n + 2 → f n j = 0) :
    ∑' n, ∑' j, f n j ≤ ∑' j, f (deg j - 2) j := by
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  refine (tsum_eq_single (deg j - 2) fun n hn => ?_).le
  by_cases h : deg j = n + 2
  · exact absurd (by omega) hn
  · exact hf n j h

/-- The powers of the scale and of the leg constants at degree `d ≥ 2`. -/
theorem uv_weight_algebra {ρ sc A Ā : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hA : 0 ≤ A) (hĀ : 0 < Ā)
    (hAĀ : A ≤ Ā) {d : ℕ} (hd : 2 ≤ d) :
    ρ ^ d * sc ^ ((d : ℝ) / 2 - 2) * A ^ (d - 1) ≤
      (sc⁻¹ ^ 2 * Ā⁻¹) * (ρ * Real.sqrt sc * Ā) ^ d := by
  have h0 : sc ^ ((d : ℝ) / 2) = (Real.sqrt sc) ^ d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsc.le]
    congr 1
    ring
  have h1 : sc ^ ((d : ℝ) / 2 - 2) = (Real.sqrt sc) ^ d * sc⁻¹ ^ 2 := by
    rw [Real.rpow_sub hsc, Real.rpow_two, h0, inv_pow, div_eq_mul_inv]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h2 : (ρ * Real.sqrt sc * Ā) ^ (m + 1) =
      ρ ^ (m + 1) * Real.sqrt sc ^ (m + 1) * Ā * Ā ^ (m + 1 - 1) := by
    rw [mul_pow, mul_pow, Nat.add_sub_cancel, pow_succ Ā m]
    ring
  rw [h1, h2]
  have h3 : A ^ (m + 1 - 1) ≤ Ā ^ (m + 1 - 1) := pow_le_pow_left₀ hA hAĀ _
  have h4 : 0 ≤ ρ ^ (m + 1) * Real.sqrt sc ^ (m + 1) * sc⁻¹ ^ 2 := by positivity
  calc ρ ^ (m + 1) * (Real.sqrt sc ^ (m + 1) * sc⁻¹ ^ 2) * A ^ (m + 1 - 1)
      = (ρ ^ (m + 1) * Real.sqrt sc ^ (m + 1) * sc⁻¹ ^ 2) * A ^ (m + 1 - 1) := by ring
    _ ≤ (ρ ^ (m + 1) * Real.sqrt sc ^ (m + 1) * sc⁻¹ ^ 2) * Ā ^ (m + 1 - 1) :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by field_simp

/-- The scalar bookkeeping of one degree: the weight of the window, the chart exponential, the
pinned constants, and the weight `t^(n+2)` of the tuple lemma. -/
theorem uv_scalar_combine {ρ sc A Ā E nb lg : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hA : 0 ≤ A)
    (hĀ : 0 < Ā) (hAĀ : A ≤ Ā) (hE : 0 ≤ E) (hnb : 0 ≤ nb) (hlg : 0 ≤ lg) (n : ℕ) :
    ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
        (ENNReal.ofReal E * (ENNReal.ofReal nb * (ENNReal.ofReal lg * ENNReal.ofReal (A ^ (n + 1))))) ≤
      ENNReal.ofReal (E * (sc⁻¹ ^ 2 * Ā⁻¹)) *
        ((ENNReal.ofReal ((ρ * Real.sqrt sc * Ā) ^ (n + 2)) * ENNReal.ofReal nb) *
          ENNReal.ofReal lg) := by
  have hc : 0 ≤ ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) := by positivity
  have hAn : 0 ≤ A ^ (n + 1) := pow_nonneg hA _
  have hconst : 0 ≤ sc⁻¹ ^ 2 * Ā⁻¹ := by positivity
  have ht : 0 ≤ (ρ * Real.sqrt sc * Ā) ^ (n + 2) := by positivity
  rw [← ENNReal.ofReal_mul hlg, ← ENNReal.ofReal_mul hnb, ← ENNReal.ofReal_mul hE,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul (mul_nonneg ht hnb),
    ← ENNReal.ofReal_mul (mul_nonneg hE hconst)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := uv_weight_algebra hρ hsc hA hĀ hAĀ (d := n + 2) (by omega)
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg hE hnb) hlg)
  calc _ = (E * nb * lg) * (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) * A ^ (n + 2 - 1)) := by
        rw [show n + 2 - 1 = n + 1 from by omega]
        ring
    _ ≤ _ := by
        refine h'.trans (le_of_eq ?_)
        ring

/-- The weighted chart mass at degree `n + 2` of the alternating pinned coefficients of the native
long window. -/
@[expose] noncomputable def uvNativeLongChartMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (Rlong κc ρ sc : ℝ) (n : ℕ) : ℝ :=
  ∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → Q[T],
    finiteVolumeJetChartWeight Γ[T] κc ρ sc ⟨n, α, q⟩ *
      ‖physicalT3UVPinSiteCoefficient G (physicalNativeShellChart (movingNativeChart O))
        (fun j => physicalT3UVFieldAlternatingImageFibre
          ((fun d (z : Fin d → JetLeg × Q[T]) =>
            uvNativeLongWindow F β ξ hT G S O ix cut r k V Rlong d
              (fun i => (z i).1) (fun i => (z i).2)) (j.1 + 2))
          (fun i => (j.2.1 i, (Fin.cons 0 j.2.2 : Fin (j.1 + 2) → _) i))) ⟨n, α, q⟩‖

/-- The pinned mass of the long window at the slot `i` of degree `n + 2`. -/
@[expose] noncomputable def uvNativeLongPinMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (Rlong κc sc : ℝ) (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  ∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
    uvChartWordWeight Γ[T] κc sc z *
      ‖uvNativeLongWindow F β ξ hT G S O ix cut r k V Rlong (n+2)
        (fun i => (z i).1) (fun i => (z i).2)‖ else 0

/-- The chart mass at degree `n + 2` is `ρ^(n+2) s^((n+2)/2 - 2)` times the pinned mass at any slot
`i₀` of largest pinned mass. -/
theorem uvNativeLongChartMass_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (k : ℕ) (V : Finset (UVNativeFieldEndpoint T)) (Rlong κc ρ sc : ℝ) (hρ : 0 < ρ) (hsc : 0 < sc)
    (n : ℕ) (i₀ : Fin (n + 2))
    (hmax : ∀ i, uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i ≤
      uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i₀) :
    uvNativeLongChartMass F β ξ hT G S O ix cut r k V Rlong κc ρ sc n ≤
      ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) *
        uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i₀ :=
  uvPinnedWindow_chartMass_le G (physicalNativeShellChart (movingNativeChart O))
    (uvFlavorTwist_norm_eq_one G _) κc ρ sc hρ hsc
    (fun d (z : Fin d → JetLeg × Q[T]) => uvNativeLongWindow F β ξ hT G S O ix cut r k V Rlong d
      (fun i => (z i).1) (fun i => (z i).2)) n hmax

/-- The per-degree weight of the carrier: the pinned row bound at degree `n + 2` and slot `i₀`. -/
@[expose] noncomputable def uvLongRowWeight
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (A : ℝ) (Rlong : ℝ) (n : ℕ) (j : UVSmallTupleCarrier F T k)
    (sl : Fin j.2.val.degree) : ℝ≥0∞ :=
  if Rlong ≤ j.2.val.regularLength F hT j.1 ∧ j.2.val.degree = n + 2 then
    ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
        Fin.elim0‖ *
      (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r (j.2.val.emitter sl).2) *
        ENNReal.ofReal (A ^ (n + 1)))
  else 0

/-- The chart mass of the long window at degree `n + 2`, in `ℝ≥0∞`: at most `ρ^(n+2) s^((n+2)/2-2)`
times the chart exponential times the sum of the row weights, for a slot of largest pinned mass. -/
theorem uvNativeLongChartMass_term_le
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
    {κc sc Hs : ℝ} (ρ : ℝ) (hρ : 0 < ρ) (hκc : 0 ≤ κc) (hsc : 0 < sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) (n : ℕ) (i₀ : Fin (n + 2))
    (hmax : ∀ i, uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i ≤
      uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i₀) :
    ENNReal.ofReal (uvNativeLongChartMass F β ξ hT G S O ix cut r k V Rlong κc ρ sc n) ≤
      ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
        (ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
          ∑' j : UVSmallTupleCarrier F T k,
            uvLongRowWeight F β ξ hT G S O ix cut r
              (uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) Rlong n j
              (uvSlotOfDegree n i₀ j)) := by
  have h1 := uvNativeLongChartMass_le F β ξ hT G S O ix cut r k V Rlong κc ρ sc hρ hsc n i₀ hmax
  have h2 := uvNativeLongWindow_pinned_chartMass_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr
    k V Rlong hκc hsc.le hsc1 hShape n i₀
  have hc : 0 ≤ ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) := by positivity
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul' le_rfl h2

/-- The scalar bookkeeping at a degree `d ≥ 2`, with the modulus of a complex number in `ℝ≥0∞`. -/
theorem uv_scalar_combine_deg {ρ sc A Ā E lg : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hA : 0 ≤ A)
    (hĀ : 0 < Ā) (hAĀ : A ≤ Ā) (hE : 0 ≤ E) (x : ℂ) (hlg : 0 ≤ lg) {d : ℕ} (hd : 2 ≤ d) :
    ENNReal.ofReal (ρ ^ (d - 2 + 2) * sc ^ (((d - 2 + 2 : ℕ) : ℝ) / 2 - 2)) *
        (ENNReal.ofReal E * (ENNReal.ofReal ‖x‖ *
          (ENNReal.ofReal lg * ENNReal.ofReal (A ^ (d - 2 + 1))))) ≤
      ENNReal.ofReal (E * (sc⁻¹ ^ 2 * Ā⁻¹)) *
        ((ENNReal.ofReal ((ρ * Real.sqrt sc * Ā) ^ d) * ‖x‖ₑ) * ENNReal.ofReal lg) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have h := uv_scalar_combine hρ hsc hA hĀ hAĀ hE (norm_nonneg x) hlg n
  rw [Nat.add_sub_cancel, ofReal_norm] at *
  exact h

/-- The collected weight of a carrier history of regular length at least `R`: weight `t^d`,
`t = ρ sqrt(s) Ā`, of the degree `d`, the modulus of the BBF factor and the normalized pinned leg at
the emitting vertex of the slot of largest pinned mass at degree `d`. -/
@[expose] noncomputable def uvLongBody
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (t Rlong : ℝ) (istar : ∀ n : ℕ, Fin (n + 2)) (j : UVSmallTupleCarrier F T k) : ℝ≥0∞ :=
  if Rlong ≤ j.2.val.regularLength F hT j.1 then
    (ENNReal.ofReal (t ^ j.2.val.degree) *
      ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
        Fin.elim0‖ₑ) *
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
        (j.2.val.emitter (uvDegreeSlot istar j.2.val.degree j.2.property)).2)
  else 0

theorem uvLongRowWeight_le_body_of_long
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} {ρ sc A Ā E : ℝ} (hρ : 0 < ρ) (hsc : 0 < sc) (hA : 0 ≤ A) (hĀ : 0 < Ā)
    (hAĀ : A ≤ Ā) (hE : 0 ≤ E) (Rlong : ℝ) (istar : ∀ n : ℕ, Fin (n + 2))
    (j : UVSmallTupleCarrier F T k) (hL : Rlong ≤ j.2.val.regularLength F hT j.1)
    (hd : 2 ≤ j.2.val.degree) :
    ENNReal.ofReal (ρ ^ (j.2.val.degree - 2 + 2) *
        sc ^ (((j.2.val.degree - 2 + 2 : ℕ) : ℝ) / 2 - 2)) *
      (ENNReal.ofReal E * uvLongRowWeight F β ξ hT G S O ix cut r A Rlong (j.2.val.degree - 2) j
        (uvSlotOfDegree (j.2.val.degree - 2) (istar (j.2.val.degree - 2)) j)) ≤
    ENNReal.ofReal (E * (sc⁻¹ ^ 2 * Ā⁻¹)) *
      uvLongBody F β ξ hT G S O ix cut r (ρ * Real.sqrt sc * Ā) Rlong istar j := by
  have hdeg : j.2.val.degree = j.2.val.degree - 2 + 2 := by omega
  have hslot : uvSlotOfDegree (j.2.val.degree - 2) (istar (j.2.val.degree - 2)) j =
      uvDegreeSlot istar j.2.val.degree j.2.property :=
    Fin.ext ((uvSlotOfDegree_val _ j hdeg).trans (uvDegreeSlot_val istar j.2.property hdeg).symm)
  rw [hslot]
  have e1 : uvLongRowWeight F β ξ hT G S O ix cut r A Rlong (j.2.val.degree - 2) j
      (uvDegreeSlot istar j.2.val.degree j.2.property) =
      ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) (uvSmallTupleToField j).val
        Fin.elim0‖ *
      (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
          (j.2.val.emitter (uvDegreeSlot istar j.2.val.degree j.2.property)).2) *
        ENNReal.ofReal (A ^ (j.2.val.degree - 2 + 1))) :=
    if_pos ⟨hL, hdeg⟩
  have e2 : uvLongBody F β ξ hT G S O ix cut r (ρ * Real.sqrt sc * Ā) Rlong istar j =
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

/-- The row weight vanishes unless the regular length is at least `R` and the degree is at least
`2`. -/
theorem uvLongRowWeight_eq_zero
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k : ℕ} (A Rlong : ℝ) (n : ℕ) (j : UVSmallTupleCarrier F T k) (sl : Fin j.2.val.degree)
    (h : ¬ (Rlong ≤ j.2.val.regularLength F hT j.1 ∧ j.2.val.degree = n + 2)) :
    uvLongRowWeight F β ξ hT G S O ix cut r A Rlong n j sl = 0 :=
  if_neg h

/-- Collecting the sums by the degree, abstractly. -/
theorem uv_collect_by_degree {C : Type*} {deg : C → ℕ} {a : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    {body : C → ℝ≥0∞} (f : ℕ → C → ℝ≥0∞) (hterm : ∀ n, a n ≤ ∑' j, f n j)
    (hf : ∀ n j, deg j ≠ n + 2 → f n j = 0) (hj : ∀ j, f (deg j - 2) j ≤ L * body j) :
    ∑' n, a n ≤ L * ∑' j, body j := by
  calc ∑' n, a n ≤ ∑' n, ∑' j, f n j := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' j, f (deg j - 2) j := uv_tsum_by_degree deg f hf
    _ ≤ ∑' j, L * body j := ENNReal.tsum_le_tsum hj
    _ = L * ∑' j, body j := ENNReal.tsum_mul_left

/-- The chart mass at degree `n + 2` is at most the sum over the carrier of the weighted row
weights, with the pinned slot `i₀` of largest pinned mass. -/
theorem uvNativeLongChartMass_term_tsum_le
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
    {κc sc Hs : ℝ} (ρ : ℝ) (hρ : 0 < ρ) (hκc : 0 ≤ κc) (hsc : 0 < sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) (n : ℕ) (i₀ : Fin (n + 2))
    (hmax : ∀ i, uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i ≤
      uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i₀) :
    ENNReal.ofReal (uvNativeLongChartMass F β ξ hT G S O ix cut r k V Rlong κc ρ sc n) ≤
      ∑' j : UVSmallTupleCarrier F T k,
        ENNReal.ofReal (ρ ^ (n + 2) * sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
          (ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
            uvLongRowWeight F β ξ hT G S O ix cut r
              (uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) Rlong n j
              (uvSlotOfDegree n i₀ j)) := by
  refine (uvNativeLongChartMass_term_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr k V Rlong
    ρ hρ hκc hsc hsc1 hShape n i₀ hmax).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- **The summed chart mass of the native long window.** For a torus of shape norm at most `Hs`,
the sum over `n` of the weighted chart masses of the alternating pinned coefficients of the long
window at degree `n + 2` is at most `exp(κ sqrt(s (2 Hs N))) s^{-2} Ā^{-1}` times the sum over the
carrier of the regular long histories of the weight `t^d ‖b(h)‖ ·` normalized pinned leg at the
emitting vertex of the slot `istar`, `t = ρ sqrt(s) Ā`, `Ā ≥ ‖F‖₁ c`. -/
theorem uvNativeLongWindow_chartMass_tsum_le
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
    {κc sc Hs : ℝ} (ρ : ℝ) (hρ : 0 < ρ) (hκc : 0 ≤ κc) (hsc : 0 < sc) (hsc1 : sc ≤ 1)
    (hShape : rgTorusShapeNorm T ≤ Hs) {Ā : ℝ} (hĀ : 0 < Ā)
    (hA : uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Ā) :
    ∃ istar : ∀ n : ℕ, Fin (n + 2),
      ∑' n : ℕ, ENNReal.ofReal (uvNativeLongChartMass F β ξ hT G S O ix cut r k V Rlong κc ρ sc n) ≤
        ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) *
            (sc⁻¹ ^ 2 * Ā⁻¹)) *
          ∑' j : UVSmallTupleCarrier F T k,
            uvLongBody F β ξ hT G S O ix cut r (ρ * Real.sqrt sc * Ā) Rlong istar j := by
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hk0 0)
  have hκ₁ : 0 ≤ κ₁ := ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hk1 0))
  have hA0 : 0 ≤ uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ :=
    mul_nonneg (uvExternalL1_nonneg T cut _)
      (uvReceivingColumnConst_nonneg H.line_pos H.scale_pos hκ₀ hκ₁ hq)
  have hex : ∀ n : ℕ, ∃ i₀ : Fin (n + 2), ∀ i,
      uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i ≤
        uvNativeLongPinMass F β ξ hT G S O ix cut r k V Rlong κc sc n i₀ :=
    fun n => Finite.exists_max _
  choose istar hist using hex
  refine ⟨istar, ?_⟩
  have hE : 0 ≤ Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ)))) := (Real.exp_pos _).le
  exact uv_collect_by_degree (fun n j => ENNReal.ofReal (ρ ^ (n + 2) *
      sc ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
      (ENNReal.ofReal (Real.exp (κc * Real.sqrt (sc * (2 * Hs * (T.scale : ℝ))))) *
        uvLongRowWeight F β ξ hT G S O ix cut r
          (uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) Rlong n j
          (uvSlotOfDegree n (istar n) j)))
    (fun n => uvNativeLongChartMass_term_tsum_le F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr k V
      Rlong ρ hρ hκc hsc hsc1 hShape n (istar n) (hist n))
    (fun n j hn => by
      rw [uvLongRowWeight_eq_zero F β ξ hT G S O ix cut r _ Rlong n j _ (fun h => hn h.2), mul_zero,
        mul_zero])
    (fun j => by
      by_cases hc : Rlong ≤ j.2.val.regularLength F hT j.1 ∧ 2 ≤ j.2.val.degree
      · exact uvLongRowWeight_le_body_of_long F β ξ hT G S O ix cut r hρ hsc hA0 hĀ hA hE Rlong
          istar j hc.1 hc.2
      · rw [uvLongRowWeight_eq_zero F β ξ hT G S O ix cut r _ Rlong _ j _ (fun h => by
          have := j.2.property
          exact hc ⟨h.1, by omega⟩), mul_zero, mul_zero]
        exact zero_le)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
