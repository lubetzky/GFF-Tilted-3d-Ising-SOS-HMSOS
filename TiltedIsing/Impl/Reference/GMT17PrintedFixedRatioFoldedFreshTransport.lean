-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedQuarticWords
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
import Mathlib.Tactic

/-! # The fresh child of the fixed-ratio folded comparison -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped BigOperators

/-- No individual coefficient of the phased quartic carries flavor
charge. Both displaced white slots have the original quartic labels. -/
theorem preparedParentPrintedQuarticKernel_referenceFlavorNeutral (E : InfraredShellData)
    (l : ℕ) (u : ℂ) : (preparedParentPrintedQuarticKernel E l u).ReferenceFlavorNeutral := by
  have hc : (∑ i, referenceFlavorCharge (jetQuarticWord i).1) = 0 := by
    ext f
    fin_cases f <;> decide
  have hL : (jetLocalQuartic chartCellFermi (u / 2)).ReferenceFlavorNeutral := by
    apply referenceFlavorNeutral_onsite
    exact hc
  have hK : (preparedParentCarryKernel (chartCellSamplingRadius E l) u).ReferenceFlavorNeutral := by
    intro n a x h
    unfold preparedParentCarryKernel
    apply JetKernel.ofRelative_support_pred _ _
      (fun {_} a => ∑ i, referenceFlavorCharge (a i).1 = 0)
      (fun _ a π => by
        change (∑ i, (fun k => referenceFlavorCharge (a k).1) (π i)) = 0 ↔ _
        rw [Equiv.sum_comp π (fun i => referenceFlavorCharge (a i).1)]) ?_ n a x h
    intro n a x h
    rcases n with _ | _ | _ | _ | n
    all_goals try rfl
    have hn : a ≠ jetQuarticWord := fun ha => h (ha ▸ hc)
    simp [preparedParentCarryRelative, hn]
  exact referenceFlavorNeutral_add hL hK

/-- Exact ordinary conservation and the folded plateau imply the
physical carrier condition at the same positive shell. The neutrality
condition concerns the same ordered word in both field conventions. -/
theorem foldedTaylorPhysicalCarrier_of_exact (D : AdaptedInfraredCutoffData)
    (E : InfraredShellData) {l n : ℕ} (hl : 1 ≤ l)
    (α : Fin n → Fin 4) (q : Fin n → Momentum)
    (hq : ∀ i, momentumNorm (q i) ≤ chartCellSamplingRadius E l)
    (hC : (∑ i, infraredPhysicalMomenta chartCellFermi α q i) = 0)
    (hα : (∑ i, referenceFlavorCharge (α i)) = 0) :
    JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D l) α (foldedCellToPhysicalMomentum D ∘ q) := by
  let T := foldedCellToPhysicalMomentum D
  refine ⟨fun i => foldedCellToPhysicalMomentum_mem_samplingPlateau D E hl _ (hq i), ?_⟩
  have hword (p : Fin 2 → Momentum) :
      jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) = 0 :=
    referenceWordMomentum_eq_zero_of_flavorNeutral p _ hα
  rw [jetPhysicalMomentum_sum, hword, zero_add] at hC ⊢
  have hqT : jetQuasiMomentum α (T ∘ q) = T (jetQuasiMomentum α q) := by
    simp only [jetQuasiMomentum, map_sum, map_smul, Function.comp_apply]
  rw [hqT, hC, map_zero]
  exact ⟨0, 0, by ext <;> simp⟩

/-- At the original fresh address the physical and folded symbols
match in every degree. This uses the phased quartic on the folded
side and the physical coefficient on the canonical side. -/
theorem foldedTaylorFresh_symbol_transport (D : AdaptedInfraredCutoffData)
    (E : InfraredShellData) {l : ℕ} (hl : 1 ≤ l) (c : ℂ)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → Momentum)
    (hq : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E l) α q)
    (hα : ∑ i, referenceFlavorCharge (α i) = 0) :
    let T := foldedCellToPhysicalMomentum D
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    (preparedParentPrintedQuarticKernel E l (4 * c)).symbol n α q =
      ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (α i) (q i)) *
        (jetLocalQuartic D.shell.p ((Δ : ℂ) * c)).symbol n α (T ∘ q) := by
  intro T Δ J
  by_cases hd : n = 3
  · subst n
    have hC := foldedVertex_momentum_eq_zero_of_degree_le_four E hl (le_refl 4) α q
      (referenceWordMomentum_eq_zero_of_flavorNeutral chartCellFermi _ hα) hq
    exact foldedTaylorLocalQuartic_word_transport D E l c α q hq
      (foldedTaylorPhysicalCarrier_of_exact D E hl α q hq.1 hC hα).2
  · have hdeg : n + 1 ≠ 4 := by omega
    have hK (m : Fin (n + 1) → JetMultiIndex) (x : Fin (n + 1) → Position) :
        (preparedParentPrintedQuarticKernel E l (4 * c)).value (n + 1) (fun i => (α i, m i)) x = 0 :=
      freshQuartic_degree E l _ _ _ _ hdeg
    have hU (m : Fin (n + 1) → JetMultiIndex) (x : Fin (n + 1) → Position) :
        (jetLocalQuartic D.shell.p ((Δ : ℂ) * c)).value (n + 1) (fun i => (α i, m i)) x = 0 := by
      simp [jetLocalQuartic, JetKernel.onsite, hdeg]
    simp only [JetKernel.symbol, hK, hU, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
