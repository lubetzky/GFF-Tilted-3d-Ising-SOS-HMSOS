-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import TiltedIsing.Impl.Reference.PositionRowContactLimit
import Mathlib.Tactic

/-! # Signed probe convergence from the centred contact estimate -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A converging signed active contact determines the finite transfer
probe limit when the centred contact block has vanishing mass. The
same probe formula applies to the calibrated UV remainder and to a
birth, for which the direct carry is subtracted on the diagonal. -/
theorem nativeOutgoingProbe_tendsto_of_centeredContactMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : ℝ → NativePositionWords labels)
    (x : ∀ L, Alg (irDim (packet7InitialRadius D) L))
    (κ ρ : ℝ) (hρ : 0 < ρ) (hd : nativeDivisor D g (j+1) ≠ 0) (v : ℂ) :
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let T (L : {L : ℝ // 0 < L}) := (packet7InitialRadius D/2)*L.val
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
    let α (L : {L : ℝ // 0 < L}) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
        (nativePositionTrimGeometryT (T L) R hR) (nativeDivisor D g j)
        (nativeDivisor D g (j+1)) (U L.val) 1 b
    let contactMass (L : {L : ℝ // 0 < L}) :=
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      haveI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
      haveI : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionColumnRowsT labels D g w j L.val (U L.val) (x L.val)
      ∑' a : NativePositionLocalLabel 1,
        nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 (.contact a)) (rows 1 (.contact a))
    Tendsto α l (𝓝 v) → Tendsto contactMass l (𝓝 0) →
    Tendsto (fun L => nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j (x L)))
      atTop (𝓝 (v / nativeSourceUnitAtomAmplitude D g (j+1))) := by
  intro R T hR b l α contactMass hα hMass
  let u := nativeSourceUnitAtomAmplitude D g (j+1)
  let p (L : ℝ) := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j (x L))
  have hu : u ≠ 0 := nativeSourceUnitAtomAmplitude_ne_zero D g (j+1) hd
  let δ (L : {L : ℝ // 0 < L}) := α L - p L.val * u
  have hUpper : Tendsto (fun L => ENNReal.ofReal ((ρ^2)⁻¹) * contactMass L) l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hMass (Or.inr ENNReal.ofReal_ne_top :
        (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal ((ρ^2)⁻¹) ≠ ⊤)
  have hδ : Tendsto δ l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun L => ?_)
    let : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
    let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
    have hRow := nativePositionColumnRowsT_contact labels D g w j L.val (U L.val) (x L.val) b
    have hSub : nativePositionColumnContactSubtraction D g w j L.val (x L.val) 1 b = p L.val * u :=
      ite_eq_left rfl
    rw [hSub] at hRow
    have hAtom : ENNReal.ofReal (ρ^2) * ‖δ L‖ₑ ≤ contactMass L := by
      dsimp only [contactMass]
      refine le_trans ?_ (ENNReal.le_tsum b)
      rw [hRow]
      exact (nativeJetMass_markedPairAtom (T L) κ ρ (R/2) (R/2) (half_pos hR) (δ L)).ge
    calc
      ‖δ L‖ₑ = ENNReal.ofReal ((ρ^2)⁻¹) * (ENNReal.ofReal (ρ^2) * ‖δ L‖ₑ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hAtom
  have hRead : Tendsto (fun L : {L : ℝ // 0 < L} => p L.val) l (𝓝 (v/u)) := by
    have h := (hα.sub hδ).div_const u
    rw [sub_zero] at h
    refine h.congr fun L => ?_
    rw [show α L - δ L = p L.val * u from sub_sub_cancel _ _,
      mul_div_cancel_right₀ _ hu]
  refine (tendsto_dite_pos_of_subtype hRead).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with L hL
  exact dite_eq_left hL

end TiltedIsing.Impl.Reference.Packet7R1
