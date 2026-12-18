-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticLocalSeries
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import Mathlib.Tactic

/-! # The signed quadratic local column on the running source chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The localized bilinear word is exactly the masked centered raw
endpoint for charge-balanced input. The zero-momentum subtraction
takes place in the original marked word before its contraction
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawPhysicalBilinearWord_eq_masked_marginalRemainder
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (hcharge : ∀ (α : Fin (d.family.words root).length → JetLeg) x,
      (∑ i, jetKernelOneStepColorCharge (α i)) ≠ 0 →
      U root (d.family.words root).length α x = 0) :
    sourceRGRawPhysicalBilinearWord d root order U =
      sourceRGRawMaskedInput d.family d.mask
        (Function.update U root (sourceRGRawMarginalRemainder (U root))) root := by
  funext α x
  have hlen : (d.family.words root).length = 2 := by
    have h := Fintype.card_congr order
    simpa only [Fintype.card_fin] using h.symm
  have hj : jetWordOrder α = 0 ↔ (fun i => (α i).2) = fun _ => JetMultiIndex.zero := by
    constructor
    · intro h
      funext i
      have hi : (α i).2.order ≤ jetWordOrder α :=
        Finset.single_le_sum (f := fun j => (α j).2.order)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [h] at hi
      exact (JetMultiIndex.order_eq_zero_iff _).mp (Nat.le_zero.mp hi)
    · intro h
      unfold jetWordOrder
      have hz (i : Fin (d.family.words root).length) : (α i).2.order = 0 :=
        (JetMultiIndex.order_eq_zero_iff _).mpr (congrFun h i)
      simp only [hz, Finset.sum_const_zero]
  let mixed := (((α (order 0)).1.val % 2 = 0) ≠ ((α (order 1)).1.val % 2 = 0))
  by_cases hm : d.mask root α
  · by_cases hc : mixed
    · unfold sourceRGRawPhysicalBilinearWord
      rw [if_pos (show mixed ∧ d.mask root α from ⟨hc, hm⟩)]
      simp only [sourceRGRawMaskedInput, hm, ite_true, Function.update_self,
        sourceRGRawMarginalRemainder, hlen, true_and, ← hj]
    · have hne : (∑ i, jetKernelOneStepColorCharge (α i)) ≠ 0 := by
        rw [← Equiv.sum_comp order (fun i => jetKernelOneStepColorCharge (α i)), Fin.sum_univ_two]
        unfold mixed at hc
        unfold jetKernelOneStepColorCharge
        by_cases h₀ : (α (order 0)).1.val % 2 = 0 <;>
          by_cases h₁ : (α (order 1)).1.val % 2 = 0 <;>
          simp [h₀, h₁] at hc ⊢
      have hz (y) : U root (d.family.words root).length α y = 0 := hcharge α y hne
      simp only [sourceRGRawPhysicalBilinearWord, show ¬
        (((α (order 0)).1.val % 2 = 0) ≠ ((α (order 1)).1.val % 2 = 0)) from hc,
        sourceRGRawMaskedInput, hm, ite_true, false_and, ite_false, Function.update_self,
        sourceRGRawMarginalRemainder, hz, tsum_zero, ite_self, sub_zero]
  · simp only [sourceRGRawPhysicalBilinearWord, sourceRGRawMaskedInput, hm, and_false, ite_false]

/-- The centered positive-degree coordinate in a quadratic local
column applies the actual canonical masked contraction. This
identifies the signed term before the position and color sums are
exchanged (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_quadratic_eq_physicalWord
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (V U : SourceRGRawKernel)
    (hU : ∀ n α x, (∑ i, jetKernelOneStepColorCharge (α i)) ≠ 0 → U n α x = 0) :
    let W := Function.update (fun _ => V) root U
    sourceRGRawColorContraction g (r + 1) d
        (Function.update (fun _ => V) root (sourceRGRawMarginalRemainder U)) =
      sourceRGRawSector (jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
        d.family g.value (Function.update (sourceRGRawMaskedInput d.family d.mask W) root
          (sourceRGRawPhysicalBilinearWord d root order W))) := by
  intro W
  have hW := sourceRGRawPhysicalBilinearWord_eq_masked_marginalRemainder d root order W
    (fun β y h => by simpa only [W, Function.update_self] using hU _ β y h)
  change sourceRGRawSector (n := d.external)
    (jetKernelOneStepAlternatingContraction d.family g.value
      (sourceRGRawMaskedInput d.family d.mask
        (Function.update (fun _ => V) root (sourceRGRawMarginalRemainder U)))) = _
  have hh :
      sourceRGRawMaskedInput d.family d.mask (Function.update (fun _ => V) root (sourceRGRawMarginalRemainder U)) =
        Function.update (sourceRGRawMaskedInput d.family d.mask W) root
          (sourceRGRawPhysicalBilinearWord d root order W) := by
    rw [hW]
    funext i β y
    by_cases hi : i = root
    · subst i
      simp only [sourceRGRawMaskedInput, Function.update_self, W]
    · simp only [sourceRGRawMaskedInput, Function.update_of_ne hi, W]
  rw [hh]
  rfl

/-- The bilinear position sum commutes with embedding a sector of degree two. -/
theorem sourceRGRawSector_bilinear_tsum {n : ℕ} (hn : n = 2)
    (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) (w w' : Fin 2) :
    (∑' x, sourceRGRawSector K 2 ![(jetBlackLabel w, JetMultiIndex.zero),
      (jetWhiteLabel w', JetMultiIndex.zero)] x) =
      ∑' y, K (fun i => (![jetBlackLabel w, jetWhiteLabel w'] (Fin.cast hn i), JetMultiIndex.zero)) y := by
  subst n
  apply tsum_congr
  intro y
  rw [sourceRGRawSector, dite_eq_left rfl]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The signed centered quadratic local term is the zero-momentum sum
of the same signed canonical datum with its centered endpoint.
Both sides keep the causal normalization and connected factorial
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawQuadraticLocalFiberTerm_eq_tsum_of_centeredWord
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) {r : ℕ} (d : Fin (r + 1) → ℕ)
    (root : Fin (r + 1)) (hroot : d root = 0) (w w' : Fin 2)
    (v : SourceRGRawQuadraticLocalFiber d)
    (hU : ∀ n α x, (∑ i, jetKernelOneStepColorCharge (α i)) ≠ 0 → U n α x = 0) :
    sourceRGRawQuadraticLocalFiberTerm g ζ V U d root hroot ![jetBlackLabel w, jetWhiteLabel w'] v =
      ∑' x, sourceRGRawLocalFiberTerm g ζ V (sourceRGRawMarginalRemainder U) d root w w' (v, x) := by
  let z := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d v.1.val v.2.1 v.2.2
  let order : Fin 2 ≃ Fin (z.family.words root).length :=
    finCongr ((by rw [hroot, zero_add] : d root + 2 = 2).symm.trans (z.length root).symm)
  let W := Function.update (fun _ => V) root U
  let K := jetKernelOneStepAlternatingContraction (q := z.pairs) (n := z.external) z.family g.value
    (Function.update (sourceRGRawMaskedInput z.family z.mask W) root
      (sourceRGRawPhysicalBilinearWord z root order W))
  have hdeg : z.external = 2 := z.external_eq.trans (Finset.mem_filter.mp v.1.property).2
  have h := sourceRGRawColorContraction_quadratic_eq_physicalWord g z root order V U hU
  change _ = ∑' (x : Fin 2 → ℤ × ℤ), ((r + 1).factorial : ℂ)⁻¹ *
    (ζ⁻¹ * sourceRGRawColorContraction g (r + 1) z
      (Function.update (fun _ => V) root (sourceRGRawMarginalRemainder U))
      2 ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] x)
  rw [tsum_mul_left, tsum_mul_left, h, sourceRGRawSector_bilinear_tsum hdeg K]
  rfl

end TiltedIsing.Impl.RG
