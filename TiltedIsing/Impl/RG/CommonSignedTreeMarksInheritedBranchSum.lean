-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeRootSeriesIdentities

import Mathlib.Tactic

/-! # Signed summation of the ordered children of a marked branch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

private def slotIndex {r : ℕ} (I M : Type) (slot i : Fin (r + 1)) : Type :=
  if i = slot then M else I

private theorem slotIndex_same {r : ℕ} (I M : Type) (slot : Fin (r + 1)) :
    slotIndex I M slot slot = M := ite_eq_left rfl

private theorem slotIndex_ne {r : ℕ} (I M : Type) (slot i : Fin (r + 1)) (h : i ≠ slot) :
    slotIndex I M slot i = I := ite_eq_right h

private def slotTerms {r : ℕ} {I M : Type} {Y : Type}
    (U : I → Y) (K : M → Y) (slot i : Fin (r + 1)) : slotIndex I M slot i → Y :=
  if h : i = slot then K ∘ cast (show slotIndex I M slot i = M by subst i; exact slotIndex_same I M slot)
  else U ∘ cast (slotIndex_ne I M slot i h)

private def slotEquiv {r : ℕ} (I M : Type) (slot : Fin (r + 1)) :
    M × (Fin r → I) ≃ ((i : Fin (r + 1)) → slotIndex I M slot i) :=
  ((Equiv.cast (slotIndex_same I M slot).symm).prodCongr
      (Equiv.piCongrRight fun i : Fin r =>
        Equiv.cast (slotIndex_ne I M slot (slot.succAbove i) (slot.succAbove_ne i)).symm)).trans
    (Fin.insertNthEquiv (slotIndex I M slot) slot)

private theorem slotTerms_cast_marked {r : ℕ} {I M Y : Type}
    (U : I → Y) (K : M → Y) (slot : Fin (r + 1)) (m : M) :
    slotTerms U K slot slot (cast (slotIndex_same I M slot).symm m) = K m := by
  unfold slotTerms
  rw [dite_eq_left rfl, Function.comp_apply, cast_cast]
  rfl

private theorem slotTerms_cast_ordinary {r : ℕ} {I M Y : Type}
    (U : I → Y) (K : M → Y) (slot : Fin (r + 1)) (i : Fin r) (a : I) :
    slotTerms U K slot (slot.succAbove i)
      (cast (slotIndex_ne I M slot (slot.succAbove i) (slot.succAbove_ne i)).symm a) = U a := by
  unfold slotTerms
  rw [dite_eq_right (slot.succAbove_ne i), Function.comp_apply, cast_cast]
  rfl

/-- At a fixed contraction datum, summing the ordered siblings and the
distinguished child's addresses substitutes the signed sums into their
original slots. The branch factorial remains on each term. -/
theorem oneStepColor_markedChildren_tsum_of_finiteMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 < b)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (slot : Fin (r + 1))
    {I M : Type} (U : I → JetKernel p) (K : M → JetKernel p)
    (hU : (∑' a, (U a).normAt κ b s) < ⊤) (hK : (∑' a, (K a).normAt κ b s) < ⊤) :
    JetKernel.tsum (fun a : M × (Fin r → I) =>
      (JetKernel.oneStepColorContraction g (r + 1) d (Fin.insertNth slot (K a.1) (U ∘ a.2))).smul
        ((r + 1).factorial : ℂ)⁻¹) =
      (JetKernel.oneStepColorContraction g (r + 1) d
        (Fin.insertNth slot (JetKernel.tsum K) (fun _ => JetKernel.tsum U))).smul
        ((r + 1).factorial : ℂ)⁻¹ := by
  let L := slotTerms U K slot
  let e := slotEquiv I M slot
  have hf : ∀ i, (∑' a, (L i a).normAt κ b s) < ⊤ := by
    intro i
    cases i using Fin.succAboveCases slot with
    | x =>
      rw [← (Equiv.cast (slotIndex_same I M slot).symm).tsum_eq]
      simpa only [Equiv.cast_apply, L, slotTerms_cast_marked] using hK
    | p i =>
      rw [← (Equiv.cast (slotIndex_ne I M slot (slot.succAbove i) (slot.succAbove_ne i)).symm).tsum_eq]
      simpa only [Equiv.cast_apply, L, slotTerms_cast_ordinary] using hU
  have heL (a : M × (Fin r → I)) :
      (fun i => L i (e a i)) = Fin.insertNth slot (K a.1) (U ∘ a.2) := by
    apply Fin.eq_insertNth_iff.mpr
    constructor
    · simpa only [e, slotEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Equiv.cast_apply, L] using
        slotTerms_cast_marked U K slot a.1
    · funext i
      change L (slot.succAbove i) (e a (slot.succAbove i)) = U (a.2 i)
      simpa only [e, slotEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove, Equiv.piCongrRight_apply, Pi.map_apply,
        Equiv.cast_apply, L] using slotTerms_cast_ordinary U K slot i (a.2 i)
  have hsum : (fun i => JetKernel.tsum (L i)) =
      Fin.insertNth slot (JetKernel.tsum K) (fun _ => JetKernel.tsum U) := by
    apply Fin.eq_insertNth_iff.mpr
    constructor
    · apply JetKernel.ext_value
      funext n α x
      simp only [jetKernelTree_tsum_value]
      rw [← (Equiv.cast (slotIndex_same I M slot).symm).tsum_eq]
      simp only [Equiv.cast_apply, L, slotTerms_cast_marked]
    · funext i
      change JetKernel.tsum (L (slot.succAbove i)) = JetKernel.tsum U
      apply JetKernel.ext_value
      funext n α x
      simp only [jetKernelTree_tsum_value]
      rw [← (Equiv.cast (slotIndex_ne I M slot (slot.succAbove i) (slot.succAbove_ne i)).symm).tsum_eq]
      simp only [Equiv.cast_apply, L, slotTerms_cast_ordinary]
  rw [← hsum, S.vertex_tsum b hb d (slotIndex I M slot) L hf, jetKernelTree_smul_tsum]
  apply JetKernel.ext_value
  funext n α x
  simp only [jetKernelTree_tsum_value]
  rw [← e.tsum_eq]
  simp only [heL]

end TiltedIsing.Impl.RG.Packet3
