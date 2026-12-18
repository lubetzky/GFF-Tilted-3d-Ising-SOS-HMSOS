-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeHistoryBudget

/-! # Allocated Wick histories of a contracted lattice Fourier root -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The uncombined rows of a contracted root retain the source owner map,
the retained permutation, the internal word and the compatible history. -/
abbrev RouteBAllocatedFieldHistory {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (e : SourceWord) :=
  (Fin e.length → Fin (r+1)) ×
    (Equiv.Perm (Fin d.external) × ((Fin (d.pairs+d.pairs) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex))

/-- The branching and source factorials multiply each signed alternating
history before any of the allocations or contractions are summed. -/
@[expose] noncomputable def routeBAllocatedFieldHistoryRow
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U : SourceWord → Raw) (e : SourceWord)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (i : RouteBAllocatedFieldHistory d e) : ℂ :=
  (((r+1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹) *
    (∏ j, ((subword e i.1 j).length.factorial : ℂ)) *
      correctionAlternatingHistoryRow d.family G.value
        (sourceRGRawMaskedInput d.family d.mask (fun j => U (subword e i.1 j))) a x i.2

/-- At the datum's external degree the allocated root is the sum of its
signed histories. Their absolute sum is exactly the existing degree-reserve
envelope, so refining the root does not increase that envelope. -/
theorem packet9RouteB_allocatedFieldHistories_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {G : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ : ℝ}
    (hG : SourceMergerRowBounds (sourceRGRescaledPairing G s) κ s Ci Cg Cp) (hρ : 0 < ρ)
    (U : SourceWord → Raw)
    (hU : ∀ (v : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => x j+v)‖ =
        ‖U w n a x‖)
    (hSector : ∀ {m : ℕ} (c : Fin m → Fin 3), Summable (correctionSectorRow U c κ ρ s))
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (e : SourceWord)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    let row := routeBAllocatedFieldHistoryRow G d U e a x
    Summable (fun i => ‖row i‖) ∧
      HasSum row (((r+1).factorial : ℂ)⁻¹ *
        allocate e U (fun K => sourceRGRawColorContraction G (r+1) d K d.external a x)) ∧
      (∑' i, ‖row i‖) = vacuumPlanarAllocatedCorrectionEnvelope G d U e d.external a x := by
  classical
  intro row
  let H (owner : Fin e.length → Fin (r+1)) :=
    sourceRGRawMaskedInput d.family d.mask (fun j => U (subword e owner j))
  let C (owner : Fin e.length → Fin (r+1)) : ℂ :=
    (((r+1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹) *
      ∏ j, ((subword e owner j).length.factorial : ℂ)
  have hHist (owner : Fin e.length → Fin (r+1)) (π : Equiv.Perm (Fin d.external)) :=
    emittedNative_history_summable_of_relativeSectors hG hρ U hU hSector e d owner (a ∘ π) (x ∘ π)
  have hAbs : Summable (fun i => ‖row i‖) := by
    apply (summable_prod_of_nonneg (fun i => norm_nonneg (row i))).mpr
    refine ⟨fun owner => ?_, Summable.of_finite⟩
    apply (summable_prod_of_nonneg (fun i => norm_nonneg (row (owner,i)))).mpr
    refine ⟨fun π => ?_, Summable.of_finite⟩
    refine (((hHist owner π).mul_left
      ‖(d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)‖).mul_left ‖C owner‖).congr ?_
    intro i
    change ‖C owner‖ * (_ * ‖correctionRetainedHistoryRow d.family G.value (H owner)
      (a ∘ π) (x ∘ π) i‖) = ‖C owner * correctionAlternatingHistoryRow d.family G.value
        (H owner) a x (π,i)‖
    simp only [correctionAlternatingHistoryRow, norm_mul]
    rfl
  have hSum (owner : Fin e.length → Fin (r+1)) :
      HasSum (fun i => row (owner,i))
        (C owner * jetKernelOneStepAlternatingContraction d.family G.value (H owner) a x) :=
    (correctionAlternatingHistoryRows_hasSum_of_summable d.family
      (fun j => (d.length j).symm ▸ d.even j) G.value (H owner) a x (hHist owner)).mul_left _
  have hEval (F : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) :
      sourceRGRawSector F d.external a x = F a x := by
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  have hColor (K : Fin (r+1) → Raw) :
      sourceRGRawColorContraction G (r+1) d K d.external a x =
        jetKernelOneStepAlternatingContraction d.family G.value
          (sourceRGRawMaskedInput d.family d.mask K) a x := hEval _
  have hEnvelope (owner : Fin e.length → Fin (r+1)) :
      ‖vacuumPlanarCorrectionColorEnvelope G d (fun j => U (subword e owner j)) d.external a x‖ =
        ∑' i, ‖correctionAlternatingHistoryRow d.family G.value (H owner) a x i‖ := by
    change ‖sourceRGRawSector
      (fun a x => (vacuumPlanarCorrectionDatumEnvelope d.family G.value (H owner) a x : ℂ))
      d.external a x‖ = _
    calc
      _ = ‖(vacuumPlanarCorrectionDatumEnvelope d.family G.value (H owner) a x : ℂ)‖ :=
        congrArg norm (hEval _)
      _ = _ := by
        rw [Complex.norm_real]
        exact Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))
  refine ⟨hAbs, hAbs.of_norm.hasSum_iff.mpr ?_, ?_⟩
  · rw [hAbs.of_norm.tsum_prod, tsum_fintype]
    simp only [fun owner => (hSum owner).tsum_eq, C, H, allocate,
      hColor, ← Finset.mul_sum, mul_assoc]
  · rw [hAbs.tsum_prod, tsum_fintype]
    unfold vacuumPlanarAllocatedCorrectionEnvelope
    simp_rw [hEnvelope]
    simp only [row, routeBAllocatedFieldHistoryRow, norm_mul, tsum_mul_left, H,
      ← Finset.mul_sum, mul_assoc]
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
