-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedChild
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
import Mathlib.Tactic

/-! # Spatial reweighting of the sourced history chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Lowering the spatial weight decreases the absolute row norm. -/
theorem sourcedJetRowNorm_mono_spatialWeight
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (K : SourcedJetRows Γ) (σ κ κ' ρ s : ℝ)
    (hκ : κ ≤ κ') (hρ : 0 < ρ) (hs : 0 < s) :
    sourcedJetRowNorm Γ e K σ κ ρ s ≤ sourcedJetRowNorm Γ e K σ κ' ρ s := by
  unfold sourcedJetRowNorm
  refine ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold sourcedJetChartWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))

/-- Spend a spatial reserve by re-encoding the same coefficient array.
The weaker-weight chart preserves every coefficient and its norm is
at most the original weighted norm. -/
theorem sourcedJetChart_exists_of_spatialWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (e : Fin m → Q[Γ])
    (σ κ κ' ρ s : ℝ) (hκ : κ ≤ κ') (hρ : 0 < ρ) (hs : 0 < s)
    (v : SourcedJetChart Γ) :
    ∃ u : SourcedJetChart Γ,
      sourcedJetChartDecode Γ e σ κ ρ s u = sourcedJetChartDecode Γ e σ κ' ρ s v ∧
      ‖u‖ ≤ ‖v‖ := by
  let K := sourcedJetChartDecode Γ e σ κ' ρ s v
  have hK' : sourcedJetRowNorm Γ e K σ κ' ρ s = ENNReal.ofReal ‖v‖ :=
    sourcedJetChartDecode_norm Γ e σ κ' ρ s hρ hs v
  have hmono := sourcedJetRowNorm_mono_spatialWeight Γ e K σ κ κ' ρ s hκ hρ hs
  have hK : sourcedJetRowNorm Γ e K σ κ ρ s < ⊤ := by
    apply hmono.trans_lt
    rw [hK']
    exact ENNReal.ofReal_lt_top
  let u := sourcedJetChartEncode Γ e σ κ ρ s hρ hs K hK
  refine ⟨u, sourcedJetChartDecode_encode Γ e σ κ ρ s hρ hs K hK, ?_⟩
  rw [hK', ← sourcedJetChartEncode_norm Γ e σ κ ρ s hρ hs K hK] at hmono
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg v)).mp hmono

/-- Changing the encoding weight of a sourced child leaves its BBF input
unchanged at every even degree used by the selection sum. -/
theorem sourcedBBFRescaledInput_eq_of_spatialDecode
    (Γ : AddSubgroup (ℤ × ℤ)) {m n : ℕ} (e : Fin m → Q[Γ])
    (κ κ' ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (u v : SourcedJetChart Γ)
    (h : sourcedJetChartDecode Γ e 2 κ ρ s u = sourcedJetChartDecode Γ e 2 κ' ρ s v)
    (hn : Even (n + 2)) (b : Fin (n + 2) → Bool) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → Q[Γ]) :
    sourcedBBFRescaledInput Γ e κ s u n b a x = sourcedBBFRescaledInput Γ e κ' s v n b a x := by
  rw [sourcedBBFRescaledInput_eq_scaled_decode Γ e κ ρ s hρ hs u hn b a x,
    sourcedBBFRescaledInput_eq_scaled_decode Γ e κ' ρ s hρ hs v hn b a x, h]

/-- The bulk child uses relative decoded rows and the same twist in both
encodings. Changing only the encoding weight preserves its BBF input. -/
theorem finiteVolumeBBFRescaledInput_eq_of_spatialDecode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ κ' ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (u v : FiniteVolumeJetChart Γ)
    (h : finiteVolumeJetChartDecode Γ κ ρ s u = finiteVolumeJetChartDecode Γ κ' ρ s v)
    (hn : Even (n + 2)) (b : Fin (n + 2) → Bool) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → Q[Γ]) :
    finiteVolumeBBFRescaledInput Γ τ κ s u n b a x =
      finiteVolumeBBFRescaledInput Γ τ κ' s v n b a x := by
  rw [finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs u n hn b a x,
    finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ' ρ s hρ hs v n hn b a x]
  simp only [finiteVolumeBBFPhysicalInput, h]

/-- Identify the reserved comparison chart with the ordinary chart once
the child rows have been transported. Only even incoming degrees are used. -/
theorem sourcedBBFReservedColorChartSum_eq_of_even_inputs
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (e : Fin m → Q[Γ])
    (κ κ' ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (dg : Fin (r + 1) → ℕ) (u v : Fin (r + 1) → SourcedBBFChild Γ)
    (h : ∀ i (n : ℕ), Even (n + 2) → (u i).input τ κ s n = (v i).input τ κ' s n) :
    sourcedBBFReservedColorChartSum Γ τ e κ κ' ρ s cg hρ hs ζ J dg v =
      sourcedBBFColorChartSum Γ τ e κ ρ s cg hρ hs ζ J dg u := by
  rw [← sourcedBBFReservedColorChartSum_same Γ τ e κ ρ s cg hρ hs ζ J dg u]
  unfold sourcedBBFReservedColorChartSum
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun a _ => ?_
  let d := jetKernelOneStepDatumOfFiber (by omega) dg b.val S a
  apply congrArg (sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ d.nonconstant d.family J)
  funext i
  unfold SourcedBBFChild.kernel
  rw [h i (d.degree i) (d.even i)]

end TiltedIsing.Impl.RG
