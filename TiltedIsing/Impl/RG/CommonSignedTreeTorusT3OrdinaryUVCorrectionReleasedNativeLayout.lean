-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReleasedBridgeSign
import TiltedIsing.Impl.RG.TorusFirstStepImageExteriorOrdering
import Mathlib.Tactic.NormNum

/-! # Recovering the two owner orders from the native released bridge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Equiv

private abbrev referenceBridge := uvReleasedBridgeFastOrder 1 1 false

private theorem nativeBridgeOrder_as_append (σ τ : Perm (Fin 4)) (flip : Bool) :
    (⇑(uvReleasedBridgeFastOrder σ τ flip) : Fin 8 → Fin 8) =
      if flip then Fin.append (referenceBridge ∘ Fin.natAdd 4 ∘ τ)
        (referenceBridge ∘ Fin.castAdd 4 ∘ σ)
      else Fin.append (referenceBridge ∘ Fin.castAdd 4 ∘ σ)
        (referenceBridge ∘ Fin.natAdd 4 ∘ τ) := by
  let cross := (Equiv.swap (0 : Fin 8) 4 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 7)
  have hLeft (i : Fin 4) : cross (Fin.castAdd 4 i) = Fin.natAdd 4 i := by
    fin_cases i <;> decide
  have hRight (i : Fin 4) : cross (Fin.natAdd 4 i) = Fin.castAdd 4 i := by
    fin_cases i <;> decide
  let base : Perm (Fin 8) := Equiv.swap 0 1 * whiteTwoCompensatorBase
  have hs : (1 : Perm (Fin 4)).sumCongr (1 : Perm (Fin 4)) = 1 := by
    apply Equiv.ext
    rintro (i | i) <;> rfl
  have hbase : referenceBridge = base := by
    change base * finSumFinEquiv.permCongr ((1 : Perm (Fin 4)).sumCongr (1 : Perm (Fin 4))) * 1 = base
    rw [hs]
    have hperm : finSumFinEquiv.permCongr (1 : Perm (Fin 4 ⊕ Fin 4)) = 1 :=
      Equiv.permCongr_refl _
    rw [hperm, mul_one, mul_one]
  rw [show uvReleasedBridgeFastOrder σ τ flip =
    base * finSumFinEquiv.permCongr (σ.sumCongr τ) *
      (if flip then cross else 1) from rfl]
  funext i
  refine Fin.addCases (m := 4) (n := 4) (fun j => ?_) (fun j => ?_) i <;> cases flip <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Perm.mul_apply, Equiv.Perm.one_apply,
      hLeft, hRight, Equiv.permCongr_apply, Equiv.sumCongr_apply, Fin.append_left,
      Fin.append_right, Function.comp_apply, hbase]
  all_goals first
    | rw [show (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm (Fin.castAdd 4 j) = .inl j from
        finSumFinEquiv_symm_apply_castAdd j]; rfl
    | rw [show (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm (Fin.natAdd 4 j) = .inr j from
        finSumFinEquiv_symm_apply_natAdd j]; rfl

private theorem bridgeWord_as_order {α : Type*} {s : Fin 4 → α} (hs : Function.Injective s)
    {w : List α} (hw : w.Perm (List.ofFn s)) : ∃ σ : Perm (Fin 4), w = List.ofFn (s ∘ σ) := by
  have hn : w.Nodup := hw.nodup_iff.mpr (List.nodup_ofFn_ofInjective hs)
  have hlen : w.length = 4 := hw.length_eq.trans List.length_ofFn
  let f : Fin 4 → {a // a ∈ Set.range s} := fun i =>
    ⟨w.get (Fin.cast hlen.symm i), by
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hw.mem_iff.mp (List.get_mem _ _))
      exact ⟨j, hj⟩⟩
  have hf : Function.Injective f := fun i j h =>
    Fin.cast_injective _ (hn.injective_get (congrArg Subtype.val h))
  let σ : Perm (Fin 4) := Equiv.ofBijective ((Equiv.ofInjective s hs).symm ∘ f)
    (Finite.injective_iff_bijective.mp ((Equiv.ofInjective s hs).symm.injective.comp hf))
  refine ⟨σ, ?_⟩
  have he : (s ∘ σ) = w.get ∘ Fin.cast hlen.symm := by
    funext i
    exact Equiv.apply_ofInjective_symm hs (f i)
  rw [he]
  exact (List.ofFn_get w).symm.trans (List.ofFn_congr hlen w.get)

/-- The original native family determines the two primitive word
orders from its occurrence ownership. This covers both placements of
the owner with the residual self-pair. No condition is imposed on
physical label distinctness across owners. -/
theorem uvReleasedBridge_nativeLayout_of_owners
    (a : GaussianOccurrenceFamily (Fin 2) (2+2+4)) (flip : Bool)
    (hP : ∀ i : Fin 4, a.owner (uvReleasedBridgeFastOrder 1 1 false (Fin.castAdd 4 i)) = if flip then 1 else 0)
    (hQ : ∀ i : Fin 4, a.owner (uvReleasedBridgeFastOrder 1 1 false (Fin.natAdd 4 i)) = if flip then 0 else 1) :
    ∃ σ τ : Perm (Fin 4), ((Finset.univ.sort (· ≤ ·)).map a.words).flatten =
      List.ofFn (uvReleasedBridgeFastOrder σ τ flip) := by
  let P : Fin 4 → Fin 8 := referenceBridge ∘ Fin.castAdd 4
  let Q : Fin 4 → Fin 8 := referenceBridge ∘ Fin.natAdd 4
  let iP : Fin 2 := if flip then 1 else 0
  let iQ : Fin 2 := if flip then 0 else 1
  have hne : iP ≠ iQ := by cases flip <;> decide
  have hflat : ((Finset.univ.sort (· ≤ ·)).map a.words).flatten = a.words 0 ++ a.words 1 := by
    rw [Fin.sort_univ, show List.finRange 2 = [0,1] by rfl]
    simp
  have hall : (a.words 0 ++ a.words 1).Perm (List.finRange 8) := by
    rw [← hflat]
    exact a.partition
  have hn (i : Fin 2) : (a.words i).Nodup := by
    have happ := List.nodup_append.mp (hall.nodup_iff.mpr (List.nodup_finRange 8))
    fin_cases i
    · exact happ.1
    · exact happ.2.1
  have hmem (i : Fin 2) (j : Fin 8) : j ∈ a.words i ↔ a.owner j = i := by
    refine ⟨a.support i j, fun hj => ?_⟩
    have h := List.mem_append.mp (hall.mem_iff.mpr (List.mem_finRange j))
    rcases h with h | h
    · rw [← hj, a.support 0 j h]; exact h
    · rw [← hj, a.support 1 j h]; exact h
  have hsP : Function.Injective P := referenceBridge.injective.comp (Fin.castAdd_injective 4 4)
  have hsQ : Function.Injective Q := referenceBridge.injective.comp (Fin.natAdd_injective 4 4)
  have horigP : (a.words iP).Perm (List.ofFn P) := by
    apply (List.perm_ext_iff_of_nodup (hn iP) (List.nodup_ofFn_ofInjective hsP)).mpr
    intro j
    rw [hmem, List.mem_ofFn]
    refine ⟨fun hj => ?_, ?_⟩
    · have h (k : Fin 8) : a.owner (referenceBridge k) = iP → ∃ i, P i = referenceBridge k := by
        refine Fin.addCases (m := 4) (n := 4) (fun i _ => ⟨i, rfl⟩) (fun i hi => ?_) k
        exact (hne (hi.symm.trans (hQ i))).elim
      have he := h (referenceBridge.symm j)
      simpa only [referenceBridge.apply_symm_apply] using he (by simpa only [referenceBridge.apply_symm_apply])
    · rintro ⟨i, rfl⟩
      exact hP i
  have horigQ : (a.words iQ).Perm (List.ofFn Q) := by
    apply (List.perm_ext_iff_of_nodup (hn iQ) (List.nodup_ofFn_ofInjective hsQ)).mpr
    intro j
    rw [hmem, List.mem_ofFn]
    refine ⟨fun hj => ?_, ?_⟩
    · have h (k : Fin 8) : a.owner (referenceBridge k) = iQ → ∃ i, Q i = referenceBridge k := by
        refine Fin.addCases (m := 4) (n := 4) (fun i hi => ?_) (fun i _ => ⟨i, rfl⟩) k
        exact (hne ((hP i).symm.trans hi)).elim
      have he := h (referenceBridge.symm j)
      simpa only [referenceBridge.apply_symm_apply] using he (by simpa only [referenceBridge.apply_symm_apply])
    · rintro ⟨i, rfl⟩
      exact hQ i
  obtain ⟨σ, hσ⟩ := bridgeWord_as_order hsP horigP
  obtain ⟨τ, hτ⟩ := bridgeWord_as_order hsQ horigQ
  refine ⟨σ, τ, ?_⟩
  rw [hflat, nativeBridgeOrder_as_append]
  cases flip <;> simp only [iP, iQ, Bool.false_eq_true, ite_false, ite_true, List.ofFn_fin_append] at hσ hτ ⊢
  · exact congrArg₂ List.append hσ hτ
  · exact congrArg₂ List.append hτ hσ

end TiltedIsing.Impl.RG.Packet3
