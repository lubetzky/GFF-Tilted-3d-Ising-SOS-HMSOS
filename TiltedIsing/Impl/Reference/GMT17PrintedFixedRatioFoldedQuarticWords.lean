-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedQuarticTransport
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
import Mathlib.Tactic

/-! # Matching the quartic local terms on the incoming Wick words -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped BigOperators

private theorem localQuartic_value_zero_of_noninjective (p : Fin 2 → Momentum) (c : ℂ)
    (α : Fin 4 → Fin 4) (hα : ¬ Function.Injective α)
    (m : Fin 4 → JetMultiIndex) (x : Fin 4 → Position) :
    (jetLocalQuartic p c).value 4 (fun i => (α i, m i)) x = 0 := by
  by_contra hn
  unfold jetLocalQuartic at hn
  obtain ⟨h, π, hπ⟩ := JetKernel.onsite_nonzero_word p 4 _ _ _ _ _ c 4 _ _ hn
  have he (i : Fin 4) : α (π i) = i :=
    congrArg Prod.fst (congrFun hπ i)
  have heq : α = π.symm := funext fun i => by
    simpa only [Equiv.apply_symm_apply] using he (π.symm i)
  exact hα (heq.symm ▸ π.symm.injective)

private theorem phasedQuartic_symbol_zero_of_noninjective (E : InfraredShellData)
    (l : ℕ) (c : ℂ) (α : Fin 4 → Fin 4) (hα : ¬ Function.Injective α) (q : Fin 4 → Momentum) :
    (preparedParentPrintedQuarticKernel E l c).symbol 3 α q = 0 := by
  have hC (m : Fin 4 → JetMultiIndex) (x : Fin 4 → Position) :
      (preparedParentCarryKernel (chartCellSamplingRadius E l) c).value 4
        (fun i => (α i, m i)) x = 0 := by
    unfold preparedParentCarryKernel
    apply JetKernel.ofRelative_support_pred _ _
      (fun {_} a => Function.Injective (Prod.fst ∘ a)) ?_ ?_ 4 (fun i => (α i, m i)) x hα
    · intro n a π
      change Function.Injective ((Prod.fst ∘ a) ∘ π) ↔ Function.Injective (Prod.fst ∘ a)
      refine ⟨fun h i j hij => ?_, fun h => h.comp π.injective⟩
      have eq : π.symm i = π.symm j := h (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij)
      exact π.symm.injective eq
    · intro n a z ha
      rcases n with _ | _ | _ | _ | n
      all_goals try rfl
      have hn : a ≠ jetQuarticWord := by
        rintro rfl
        exact ha Function.injective_id
      simp [preparedParentCarryRelative, hn]
  have hv (m : Fin 4 → JetMultiIndex) (x : Fin 4 → Position) :
      (preparedParentPrintedQuarticKernel E l c).value 4 (fun i => (α i, m i)) x = 0 := by
    change (jetLocalQuartic chartCellFermi (c / 2)).value 4 (fun i => (α i, m i)) x + _ = _
    rw [localQuartic_value_zero_of_noninjective _ _ α hα, hC, add_zero]
  simp only [JetKernel.symbol, hv, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- The fresh and inherited quartic vertices transport on the original
retained word. The exterior sign is shared by the two symbols, with the
phase and Jacobian evaluated in the given slot order (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorLocalQuartic_word_transport (D : AdaptedInfraredCutoffData)
    (E : InfraredShellData) (l : ℕ) (u : ℂ) (α : Fin 4 → Fin 4) (q : Fin 4 → Momentum)
    (hC : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E l) α q)
    (hP : InfraredReciprocalMomentum (∑ i,
      infraredPhysicalMomenta D.shell.p α (foldedCellToPhysicalMomentum D ∘ q) i)) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let J := |(foldedCellToPhysicalFrequency D).toLinearEquiv.toLinearMap.det|⁻¹
    (preparedParentPrintedQuarticKernel E l (4 * u)).symbol 3 α q =
      ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) (α i) (q i)) *
        (jetLocalQuartic D.shell.p ((Δ : ℂ) * u)).symbol 3 α (foldedCellToPhysicalMomentum D ∘ q) := by
  intro Δ J
  let T := foldedCellToPhysicalMomentum D
  let F (i : Fin 4) (p : Momentum) := foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D) i p
  let K := preparedParentPrintedQuarticKernel E l (4 * u)
  let U := jetLocalQuartic D.shell.p ((Δ : ℂ) * u)
  change K.symbol 3 α q = ((J : ℂ) * ∏ i, F (α i) (q i)) * U.symbol 3 α (T ∘ q)
  by_cases hα : Function.Injective α
  · let σ := Equiv.ofBijective α ⟨hα, Finite.surjective_of_injective hα⟩
    let q₀ := q ∘ σ.symm
    have hα' : α = id ∘ σ := rfl
    have hq : q = q₀ ∘ σ := by funext i; simp [q₀]
    have hC₀ :
        InfraredReciprocalMomentum (jetWordMomentum chartCellFermi (fun i => (id i, JetMultiIndex.zero)) +
          jetQuasiMomentum id q₀) := by
      have h := hC.2
      rw [jetPhysicalMomentum_sum, hα', hq, jetQuasiMomentum_permute] at h
      rw [show (fun i => ((id ∘ σ) i, JetMultiIndex.zero)) =
        (fun i => (id i, JetMultiIndex.zero)) ∘ σ from rfl, jetWordMomentum_comp] at h
      exact h
    have hpq : T ∘ q = (T ∘ q₀) ∘ σ := congrArg (T ∘ ·) hq
    have hP₀ :
        InfraredReciprocalMomentum (jetWordMomentum D.shell.p (fun i => (id i, JetMultiIndex.zero)) +
          jetQuasiMomentum id (T ∘ q₀)) := by
      rw [jetPhysicalMomentum_sum, hα', hpq, jetQuasiMomentum_permute] at hP
      rw [show (fun i => ((id ∘ σ) i, JetMultiIndex.zero)) =
        (fun i => (id i, JetMultiIndex.zero)) ∘ σ from rfl, jetWordMomentum_comp] at hP
      exact hP
    have hprod : (∏ i, F (α i) (q i)) = ∏ i, F i (q₀ i) := by
      calc
        _ = ∏ i, (fun k => F k (q₀ k)) (σ i) :=
          Finset.prod_congr rfl (fun i _ => congrArg (F (α i)) (congrFun hq i))
        _ = _ := Equiv.prod_comp σ (fun i => F i (q₀ i))
    have hordered : K.symbol 3 id q₀ =
        ((J : ℂ) * ∏ i, F i (q₀ i)) * U.symbol 3 id (T ∘ q₀) :=
      foldedTaylorLocalQuartic_symbol_transport D E l u q₀ (fun i => hC.1 (σ.symm i))
    rw [hprod, hα', hpq, hq, K.symbol_permute 3 id q₀ hC₀ σ,
      U.symbol_permute 3 id (T ∘ q₀) hP₀ σ, hordered]
    ring
  · have hz : U.symbol 3 α (T ∘ q) = 0 := by
      simp only [JetKernel.symbol, U, localQuartic_value_zero_of_noninjective _ _ α hα,
        zero_mul, tsum_zero, Finset.sum_const_zero]
    rw [phasedQuartic_symbol_zero_of_noninjective E l _ α hα, hz, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
