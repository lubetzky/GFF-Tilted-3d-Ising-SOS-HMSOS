-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionFixedHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeProfileMass
import Mathlib.Tactic

/-! # Pointwise history convergence from the same relative child budgets -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Absolute mass at any emitted positions in the literal native
history carrier. Unlike the complete degree sum, this uses only
finiteness of the child masses. -/
theorem emittedNative_history_summable_of_relativeSectors
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp) (hρ : 0 < ρ)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    (hSector : ∀ {m : ℕ}, ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s))
    (e : SourceWord) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (owner : Fin e.length → Fin (r+1)) (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    Summable (fun i => ‖correctionRetainedHistoryRow d.family g.value
      (sourceRGRawMaskedInput d.family d.mask (fun j => U (subword e owner j))) a x i‖) := by
  choose count labels hList using emittedNative_allocation_enumeration owner
  let typ (j : Fin e.length) := (e.get j).2
  let marks (j : Fin e.length) := selectedPatchFourierCoord (e.get j).1
  let K (v : Fin e.length → Pt) (i : Fin (r+1)) (a : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → Pt) :=
    if d.mask i a then U (List.ofFn fun j =>
      (selectedPatchFourierCoord (v (labels i j).val), typ (labels i j).val))
      (d.family.words i).length a x else 0
  have hK₀ : K marks = sourceRGRawMaskedInput d.family d.mask (fun j => U (subword e owner j)) := by
    funext i a x
    have hsite (j : Fin e.length) : (selectedPatchFourierCoord (marks j),typ j) = e.get j := by
      apply Prod.ext
      · change selectedPatchFourierCoord (selectedPatchFourierCoord (e.get j).1) = _
        ext <;> simp [selectedPatchFourierCoord, add_comm]
      · rfl
    unfold K sourceRGRawMaskedInput
    simp_rw [hsite, hList i e.get]
    rfl
  have hK (t : Pt) (v : Fin e.length → Pt) (i : Fin (r+1))
      (a : Fin (d.family.words i).length → JetLeg) (x : Fin (d.family.words i).length → Pt) :
      ‖K (fun j => v j+t) i a (fun j => x j+t)‖ = ‖K v i a x‖ := by
    unfold K
    by_cases hm : d.mask i a
    · simp only [ite_eq_left hm]
      rw [show (List.ofFn fun j => (selectedPatchFourierCoord (v (labels i j).val+t),
          typ (labels i j).val)) =
          (List.ofFn fun j => (selectedPatchFourierCoord (v (labels i j).val),
            typ (labels i j).val)).map
              (fun f => (f.1 + selectedPatchFourierCoord t,f.2)) by
            rw [List.map_ofFn]
            congr 1
            funext j
            apply Prod.ext
            · ext <;> simp [selectedPatchFourierCoord, add_comm]
            · rfl]
      exact hU t _ _ _ _
    · simp only [ite_eq_right hm]
  let pin : Fin d.external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two d.nonconstant⟩
  let start (i : Fin (r+1)) :=
    Fin.cast (d.length i).symm (0 : Fin (d.degree i+2))
  let child (i : Fin (r+1)) (z : CorrectionRetainedWord (start i) (count i)) :=
    if d.mask i (Prod.fst ∘ z.1.val) then
      correctionRelativeSourceMass U (start i) (fun j => typ (labels i j).val) κ s z
    else 0
  have hChild (i) : Summable (child i) := by
    have hF : Summable (correctionRelativeSourceMass U (start i)
        (fun j => typ (labels i j).val) κ s) := by
      let k := d.degree i
      let ty (j : Fin (count i)) := typ (labels i j).val
      have hE (n : ℕ) : 0 < ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2) := by
        have := G.scale_pos
        positivity
      have h₀ (u : Σ n, CorrectionPositiveWord n (count i)) :
          0 ≤ correctionSectorRow U ty κ ρ s u := by
        have := G.scale_pos
        unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
        positivity
      have hk := ((summable_sigma_of_nonneg h₀).mp (hSector ty)).1 k
      have hk' := (summable_mul_left_iff (hE k).ne').mp hk
      have hdeg : (d.family.words i).length = k+2 := d.length i
      have hc := emittedNative_maskedRelativeMass_cast U hdeg (0 : Fin (k+2)) ty κ s
        (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) (by simpa only [ite_true] using hk')
      simpa only [ite_true] using hc.1
    apply hF.of_nonneg_of_le
    · intro z
      have := G.scale_pos
      unfold child correctionRelativeSourceMass correctionRetainedWordWeight
      split_ifs <;> positivity
    · intro z
      have := G.scale_pos
      unfold child
      split_ifs
      · rfl
      · unfold correctionRelativeSourceMass correctionRetainedWordWeight
        positivity
  obtain ⟨root,pivot,hPin⟩ := d.retained_pivot_exists pin
  have hs := G.scale_pos
  have hHist (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :=
    (emittedNativeHistory_mass_le_of_maskedRelativeChildren G U hU d h pin root pivot hPin
      owner typ count labels start hChild).1
  have hRoot : Summable (correctionRootedHistoryMass d.family g.value K κ s pin) := by
    let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let D := CorrectionCompleteWord d.pairs pin e.length
    let row (u : H × D) := correctionRootedHistoryMass d.family g.value K κ s pin (u.2,u.1)
    have h₀ (u : H × D) : 0 ≤ row u := by
      unfold row correctionRootedHistoryMass correctionRetainedWordWeight
      positivity
    have h := (summable_prod_of_nonneg h₀).mpr ⟨hHist, Summable.of_finite⟩
    exact (Equiv.prodComm D H).summable_iff.mpr h
  rw [← hK₀]
  exact vacuumPlanarCorrectionDatum_histories_summable_of_translate_and_rootedMass
    d.family g.value K g.translate hK κ hs pin marks a x hRoot

end TiltedIsing.Impl.RG.Packet3

