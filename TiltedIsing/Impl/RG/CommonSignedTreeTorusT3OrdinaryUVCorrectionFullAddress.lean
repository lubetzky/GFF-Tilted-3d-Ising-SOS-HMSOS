-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullLabels
import Mathlib.Tactic

/-! # Realizing the full correction labels at a physical cut -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem equiv_of_block {a b N : ℕ} (h : a = b)
    (f : Fin a → Fin N) (hf : Function.Injective f) (g : Fin b → Fin N)
    (hg : Function.Injective g) (hfg : ∀ j, ∃ k, f j = g k) :
    ∃ e : Fin a ≃ Fin b, ∀ j, f j = g (e j) := by
  choose p hp using hfg
  have hi : Function.Injective p := by
    intro i j hij
    exact hf ((hp i).trans ((congrArg g hij).trans (hp j).symm))
  have hs : Function.Surjective p := by
    subst b
    exact Finite.injective_iff_surjective.mp hi
  exact ⟨Equiv.ofBijective p ⟨hi, hs⟩, hp⟩

/-- Recover the black, white and receiving permutations independently
from a role-preserving label equivalence. -/
theorem quarticCorrectionLabelBlocks {b d q : ℕ} (hb : b = q) (hd : d = 4)
    (e : Fin (b+b+d) ≃ Fin (q+q+4))
    (hB : ∀ i : Fin b,
      quarticCorrectionBlockRole q (e (Fin.castAdd d (Fin.castAdd b i))) = .fastBlack)
    (hW : ∀ i : Fin b,
      quarticCorrectionBlockRole q (e (Fin.castAdd d (Fin.natAdd b i))) = .fastWhite)
    (hE : ∀ i : Fin d,
      quarticCorrectionBlockRole q (e (Fin.natAdd (b+b) i)) = .external) :
    ∃ (σ τ : Fin b ≃ Fin q) (π : Fin d ≃ Fin 4),
      (∀ i, e (Fin.castAdd d (Fin.castAdd b i)) = Fin.castAdd 4 (Fin.castAdd q (σ i))) ∧
      (∀ i, e (Fin.castAdd d (Fin.natAdd b i)) = Fin.castAdd 4 (Fin.natAdd q (τ i))) ∧
      (∀ i, e (Fin.natAdd (b+b) i) = Fin.natAdd (q+q) (π i)) := by
  have black (i : Fin b) :
      ∃ j : Fin q, e (Fin.castAdd d (Fin.castAdd b i)) = Fin.castAdd 4 (Fin.castAdd q j) := by
    let k := e (Fin.castAdd d (Fin.castAdd b i))
    have hk := hB i
    change quarticCorrectionBlockRole q k = .fastBlack at hk
    have hv : k.val < q := by
      unfold quarticCorrectionBlockRole at hk
      split_ifs at hk with h <;> simp_all
    exact ⟨⟨k.val, hv⟩, Fin.ext rfl⟩
  have white (i : Fin b) :
      ∃ j : Fin q, e (Fin.castAdd d (Fin.natAdd b i)) = Fin.castAdd 4 (Fin.natAdd q j) := by
    let k := e (Fin.castAdd d (Fin.natAdd b i))
    have hk := hW i
    change quarticCorrectionBlockRole q k = .fastWhite at hk
    have hv : q ≤ k.val ∧ k.val < q+q := by
      unfold quarticCorrectionBlockRole at hk
      split_ifs at hk <;> simp_all <;> omega
    exact ⟨⟨k.val-q, by omega⟩, Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)⟩
  have recv (i : Fin d) : ∃ j : Fin 4, e (Fin.natAdd (b+b) i) = Fin.natAdd (q+q) j := by
    let k := e (Fin.natAdd (b+b) i)
    have hk := hE i
    change quarticCorrectionBlockRole q k = .external at hk
    have hv : q+q ≤ k.val := by
      unfold quarticCorrectionBlockRole at hk
      split_ifs at hk <;> simp_all <;> omega
    exact ⟨⟨k.val-(q+q), by have := k.isLt; omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
  obtain ⟨σ, hσ⟩ := equiv_of_block hb _ (e.injective.comp
    ((Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)))
    _ ((Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)) black
  obtain ⟨τ, hτ⟩ := equiv_of_block hb _ (e.injective.comp
    ((Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _)))
    _ ((Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _)) white
  obtain ⟨π, hπ⟩ := equiv_of_block hd _ (e.injective.comp (Fin.natAdd_injective _ _))
    _ (Fin.natAdd_injective _ _) recv
  exact ⟨σ, τ, π, hσ, hτ, hπ⟩

/-- Reassemble all physical occurrences using the native internal tuple
and receiving permutation. The original label equivalence remains
available before any evaluation at coinciding sites. -/
theorem physicalT3_quarticCorrectionAddress_of_labels
    {r q : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (e : Fin (d.pairs+d.pairs+d.external) ≃ Fin (q+q+4))
    (π : Fin d.external ≃ Fin 4) (hπ : ∀ i,
      e (Fin.natAdd (d.pairs+d.pairs) i) = Fin.natAdd (q+q) (π i))
    (hn : d.external = 4)
    (full : Fin (q+q+4) → JetLeg × Pt) (F : PhysicalT3PlaneShellCutoff)
    (hist : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    let z (i : Fin (d.pairs+d.pairs)) := full (e (Fin.castAdd d.external i))
    let ext (i : Fin d.external) := full (Fin.natAdd (q+q) (Fin.cast hn i))
    ∀ hz : z ∈ F.internal d.pairs,
      ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
        v.2.2.1.val = z ∧ v.2.2.2 = hist ∧
        physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v = full ∘ e ∧
        ∀ i, Fin.cast hn (v.2.1 i) = π i := by
  intro z ext hz
  let v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs) :=
    ⟨Fin.elim0, π.trans (finCongr hn.symm), ⟨z,hz⟩, hist⟩
  refine ⟨v, rfl, rfl, ?_, fun i => ?_⟩
  · funext j
    refine Fin.addCases (m := d.pairs+d.pairs) (n := d.external) ?_ ?_ j
    · intro k
      change Fin.append z (ext ∘ v.2.1) (Fin.castAdd d.external k) = _
      exact Fin.append_left z (ext ∘ v.2.1) k
    · intro k
      change Fin.append z (ext ∘ v.2.1) (Fin.natAdd (d.pairs+d.pairs) k) = _
      refine (Fin.append_right z (ext ∘ v.2.1) k).trans ?_
      change ext (v.2.1 k) = full (e (Fin.natAdd (d.pairs+d.pairs) k))
      rw [hπ]
      exact congrArg (full ∘ Fin.natAdd (q+q)) (Fin.ext rfl)
  · exact Fin.ext rfl

end TiltedIsing.Impl.RG.Packet3
