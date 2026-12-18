-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionReceivingRows
import Mathlib.Tactic

/-! # Column sums of the section resolvent of the native receiving layer

The receiving coefficient `uvFieldNativeSection_receive ix C J u v` is the `(u, v)` entry of
`(1 + C Jᵀ)⁻¹` for a black `u` and of `((1 + Jᵀ C)ᵀ)⁻¹` for a white `u`. The sum over the emitting
index `u` of its modulus at a fixed receiving index `v` is a column sum of the black resolvent and a
row sum of `(1 + Jᵀ C)⁻¹`. The latter is the `ℓ¹` row bound of `uvWhiteResolvent_rowSum_le` with the
roles of `C` and `J` exchanged, since `((1 + Cᵀ J)ᵀ) = 1 + Jᵀ C`. These column sums bound the
pinned receiving leg of a native history (the emitter varies, the receiving site is the origin). -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51
open scoped Matrix

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Column sums of the receiving coefficient over the black and over the white emitters, from the
row and column sums of `C Jᵀ`, the column sums of `J` and the row sums of `C`. -/
theorem uvFieldNativeSection_receive_colSum_le_of_products
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    {q bJ cr : ℝ} (hq : q < 1)
    (hrowA : ∀ u, ∑ v, ‖(C * J.transpose) u v‖ ≤ q)
    (hcolA : ∀ v, ∑ u, ‖(C * J.transpose) u v‖ ≤ q)
    (hcolJ : ∀ l, ∑ w, ‖J w l‖ ≤ bJ) (hrowC : ∀ w, ∑ l, ‖C w l‖ ≤ cr) (v : JetLeg × Q[T]) :
    (∑ u : JetLeg × Q[T], if u.1.1.val % 2 = 0 then
        ‖uvFieldNativeSection_receive ix C J u v‖ else 0) ≤ (1 - q)⁻¹ ∧
    (∑ u : JetLeg × Q[T], if u.1.1.val % 2 = 0 then 0 else
        ‖uvFieldNativeSection_receive ix C J u v‖) ≤ 1 + bJ * cr * (1 - q)⁻¹ := by
  classical
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hcr : 0 ≤ cr := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hrowC (ix.symm v))
  have hbJ : 0 ≤ bJ := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hcolJ (ix.symm v))
  constructor
  · rw [← ix.sum_comp]
    calc _ ≤ ∑ a, ‖(1 + C * J.transpose)⁻¹ a (ix.symm v)‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hu : (ix a).1.1.val % 2 = 0
          · simp only [hu, ite_true, uvFieldNativeSection_receive, Equiv.symm_apply_apply]
            exact le_rfl
          · simp only [hu, ite_false]
            exact norm_nonneg _
      _ ≤ (1 - q)⁻¹ := uvResolvent_colSum_le _ hq hcolA _
  · rw [← ix.sum_comp]
    have hrow := uvWhiteResolvent_rowSum_le J C (q := q) (bJ := cr) (ccol := bJ) hq hcr
      (fun v' => by
        have h := hrowA v'
        have e : (J * C.transpose) = (C * J.transpose).transpose := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simpa only [e, Matrix.transpose_apply] using h)
      hrowC hcolJ (ix.symm v)
    have e : ((1 + C.transpose * J).transpose) = 1 + J.transpose * C := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [e] at hrow
    calc _ ≤ ∑ a, ‖(1 + J.transpose * C)⁻¹ (ix.symm v) a‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hu : (ix a).1.1.val % 2 = 0
          · simp only [hu, ite_true]
            exact norm_nonneg _
          · simp only [hu, ite_false, uvFieldNativeSection_receive, Equiv.symm_apply_apply]
            rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
      _ ≤ 1 + bJ * cr * (1 - q)⁻¹ := hrow

/-- Column sums of the receiving coefficient of the native section: over the black emitters at most
`(1 - q)⁻¹`, over the white emitters at most `1 + b_J c_row (1 - q)⁻¹`, with `c_row = 2 #JetMultiIndex
(c₁ / s)`, `b_J = κ₀ + κ₁` and `q = c_row (κ₀ + s κ₁) < 1`, uniformly in the volume. -/
theorem uvNativeSection_receive_colSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) (P : PhysicalDispersionSetup) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient P w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient P w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient P w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (v : JetLeg × Q[T]) :
    (∑ u : JetLeg × Q[T], if u.1.1.val % 2 = 0 then
        ‖uvFieldNativeSection_receive ix (uvNativeSectionCovariance G O ix)
          (uvFieldNativeSectionCompensator P ix) u v‖ else 0) ≤
      (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹ ∧
    (∑ u : JetLeg × Q[T], if u.1.1.val % 2 = 0 then 0 else
        ‖uvFieldNativeSection_receive ix (uvNativeSectionCovariance G O ix)
          (uvFieldNativeSectionCompensator P ix) u v‖) ≤
      1 + (κ₀ + κ₁) * (2 * (Fintype.card JetMultiIndex * (c₁ / s))) *
        (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹ := by
  have hs : 0 < s := H.scale_pos
  have hc₁ : 0 ≤ c₁ := H.line_pos.le
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hk0 0)
  have hκ₁ : 0 ≤ κ₁ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hk1 0)
  have hcard : 1 ≤ Fintype.card JetMultiIndex := Fintype.card_pos_iff.mpr ⟨JetMultiIndex.zero⟩
  have hcard' : (1 : ℝ) ≤ Fintype.card JetMultiIndex := by exact_mod_cast hcard
  have hcs : 0 ≤ c₁ / s := div_nonneg hc₁ hs.le
  have hJs := (uvFieldNativeSectionCompensator_sums_le P ix (b := κ₀ + κ₁) (fun w => by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    have := hk0 w
    have := hk1 w
    linarith)).2
  refine uvFieldNativeSection_receive_colSum_le_of_products ix _ _ hq (fun u => ?_)
    (fun v' => uvNativeSectionCovariance_Jt_colSum_le G S O hR hC H hs1 P hk0 hk1 ix v')
    hJs (uvNativeSectionCovariance_sums_le G S O hR hC H hs1 ix).1 v
  refine (uvNativeSectionCovariance_Jt_rowSum_le G S O hR hC H hs1 P hk0 hk1 ix u).trans ?_
  have : 0 ≤ c₁ / s * (κ₀ + s * κ₁) := by positivity
  nlinarith

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
