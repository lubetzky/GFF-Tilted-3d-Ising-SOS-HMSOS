-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneDatumSymbol
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # Lattice-side lemmas for the fibre sum

Step (b4-datum). The lattice routed sum vanishes if one leaf vanishes on its mask
(`latticeRoutedSumT_eq_zero_of_mask`), constants at the vertices factor out
(`latticeRoutedSumT_mul_const`), the symbol of the masked contraction of a datum vanishes outside
its external degree (`oneStepMaskedContraction_symbol_eq_zero_of_ne`), and the physical conservation
`hcons` and the flavour neutrality of the output word give the plane conservation `hκ`
(`planeRetained_sum_eq_zero_of_neutral`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section Lattice

variable {r q t : ℕ}

/-- The lattice routed sum vanishes if the leaf of one vertex vanishes on the mask of that vertex. -/
theorem latticeRoutedSumT_eq_zero_of_mask (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (ht : 0 < t) (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) (v₀ : Fin r)
    (h : ∀ β ℓ, mask v₀ β → F v₀ β ℓ = 0) :
    latticeRoutedSumT D z j ht A α u d hd F mask = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [latticeRoutedSumT_succ]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun w _ => ?_
  unfold packet7C3NativeWickRoutedIntegral
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · rw [dite_eq_left hc]
    dsimp only
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine integral_eq_zero_of_ae (ae_of_all _ fun k => ?_)
    dsimp only [Pi.zero_apply]
    split_ifs with hcons
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v₀) ?_)
      split_ifs with hm
      · exact h _ _ hm
      · rfl
    · rfl
  · rw [dite_eq_right hc]

/-- Constants at the vertices factor out of the lattice routed sum. -/
theorem latticeRoutedSumT_mul_const (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (ht : 0 < t) (A : GaussianOccurrenceFamily (Fin r) (q + q + t))
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2) (s : Fin r → ℂ)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) :
    latticeRoutedSumT D z j ht A α u d hd (fun v β p => s v * F v β p) mask =
      (∏ v, s v) * latticeRoutedSumT D z j ht A α u d hd F mask := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  simp only [latticeRoutedSumT_succ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w _ =>
    packet7C3NativeWickRoutedIntegral_mul_const D z j A σ w α u d hd mask s F

end Lattice

section Symbol

/-- The symbol of the masked contraction of a datum vanishes at every degree other than the degree
of its retained word. -/
theorem oneStepMaskedContraction_symbol_eq_zero_of_ne {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n)) (hn : 2 ≤ n)
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop) (K : Fin r → JetKernel p)
    {m : ℕ} (hm : m + 2 ≠ n) (α : Fin (m + 1 + 1) → Fin 4) (u : Fin (m + 1 + 1) → ℝ × ℝ) :
    (JetKernel.oneStepMaskedContraction g a hn heven mask K).symbol (m + 1) α u = 0 := by
  unfold JetKernel.symbol
  refine Finset.sum_eq_zero fun μ _ => ?_
  have h0 : ∀ x : RGAnchoredPositionTuple (m + 1),
      (JetKernel.oneStepMaskedContraction g a hn heven mask K).value (m + 1 + 1)
        (fun i => (α i, μ i)) x.val = 0 := by
    intro x
    simp only [JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector]
    rw [dite_eq_right (by omega)]
  simp only [h0, zero_mul, tsum_zero]

end Symbol

section Neutral

/-- The conservation of the physical momenta and the flavour neutrality of the output word give the
conservation of the plane momenta of the retained legs. -/
theorem planeRetained_sum_eq_zero_of_neutral (D : AdaptedInfraredCutoffData) {n : ℕ}
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hneut : ∑ i, referenceFlavorCharge (α i) = 0) :
    ∑ k, planeRetainedMomenta α u k = 0 := by
  have h1 : jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0 :=
    referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p _ hneut
  have h2 : ∑ i, jetLabelSign (α i) • u i = 0 := by
    have h3 : ∑ i, infraredPhysicalMomenta D.shell.p α u i =
        jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) +
          ∑ i, jetLabelSign (α i) • u i := by
      unfold jetWordMomentum infraredPhysicalMomenta
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold infraredSignedMomentum jetLabelSign
      split_ifs <;> simp [add_comm]
    rw [h3, h1, zero_add] at hcons
    exact hcons
  have h4 : ∑ k, planeRetainedMomenta α u k =
      ∑ i, referenceWickCenterMomentum (jetLabelSign (α i) • u i) := by
    unfold planeRetainedMomenta
    simp [Fintype.sum_sum_type]
  rw [h4]
  unfold referenceWickCenterMomentum
  rw [← Finset.smul_sum, ← map_sum, h2, map_zero, smul_zero]

end Neutral

end TiltedIsing.Impl.Reference.Packet7R1
