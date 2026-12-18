-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSelections
import Mathlib.Tactic

/-! # Chirality exchange on the original ordinary UV slots -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The ordinary bare chirality exchange swaps the two adjacent
density blocks while preserving the order inside each block. -/
@[expose] def finiteWindow_bareDensitySwap : Equiv.Perm (Fin 4) :=
  (finProdFinEquiv (m := 2) (n := 2)).symm.trans
    ((Equiv.prodCongr (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) (Equiv.refl (Fin 2))).trans
      finProdFinEquiv)

private theorem bareDensitySwap_val (j : Fin 4) :
    (finiteWindow_bareDensitySwap j).val = if j.val < 2 then j.val+2 else j.val-2 := by
  fin_cases j <;> decide

/-- The complete quartic word has positive sign under exchange of
its two density blocks. -/
theorem finiteWindow_bareDensitySwap_sign : Equiv.Perm.sign finiteWindow_bareDensitySwap = 1 := by
  have h : finiteWindow_bareDensitySwap = Equiv.swap 0 2 * Equiv.swap 1 3 := by
    ext j
    fin_cases j <;> decide
  rw [h, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  simp

/-- Chirality exchange acts independently at every polarized coupling vertex
on the original Grassmann slots, before a retained subset is chosen. -/
noncomputable def finiteWindow_bareChiralitySwapSlots (r : ℕ) :
    Equiv.Perm (JetKernelOneStepInputSlots (referenceUV_bareDegree r 0)) :=
  Equiv.sigmaCongrRight fun i =>
    let h : referenceUV_bareDegree r 0 i = 4 := by
      have hi := i.isLt
      simp [referenceUV_bareDegree, show i.val < r by omega]
    (finCongr h).trans (finiteWindow_bareDensitySwap.trans (finCongr h.symm))

private theorem bareChiralitySwapSlots_snd_val {r : ℕ}
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r 0)) :
    (finiteWindow_bareChiralitySwapSlots r z).2.val =
      if z.2.val < 2 then z.2.val+2 else z.2.val-2 := by
  rcases z with ⟨i,j⟩
  have hi : i.val < r := by have := i.isLt; omega
  change (finiteWindow_bareDensitySwap (j.cast (by simp [referenceUV_bareDegree, hi]))).val = _
  exact bareDensitySwap_val _

/-- On a bare slot, the exchange fixes the owning vertex, flips chirality,
and preserves the field colour. -/
theorem finiteWindow_bareChiralitySwapSlots_labels {r : ℕ}
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r 0)) :
    let z' := finiteWindow_bareChiralitySwapSlots r z
    z'.1 = z.1 ∧
      z'.2.val % 2 = z.2.val % 2 ∧
      referenceUV_bareChirality Fin.elim0 z' = !referenceUV_bareChirality Fin.elim0 z := by
  intro z'
  rcases z with ⟨i,j⟩
  have hi : i.val < r := by have := i.isLt; omega
  have hval : z'.2.val = if j.val < 2 then j.val+2 else j.val-2 :=
    bareChiralitySwapSlots_snd_val ⟨i,j⟩
  refine ⟨rfl, ?_, ?_⟩
  · have hMod (n : ℕ) : (if n < 2 then n+2 else n-2) % 2 = n % 2 := by
      split_ifs <;> omega
    rw [hval]
    exact hMod j.val
  · have hi' : z'.1.val < r := hi
    have hj := j.isLt
    simp only [referenceUV_bareDegree, if_pos hi] at hj
    simp only [referenceUV_bareChirality, dif_pos hi, dif_pos hi', hval]
    by_cases h : j.val < 2
    · simp [h, show 2 ≤ j.val+2 by omega, show ¬ 2 ≤ j.val by omega]
    · simp [h, show ¬ 2 ≤ j.val-2 by omega, show 2 ≤ j.val by omega]

/-- The permutation induced on the enumerated slots preserves the selected
roles when the retained subset is transported by that same permutation. -/
theorem finiteWindow_bareRole_exchange (r : ℕ)
    (s : Finset (ReferenceUVBareSlot r 0)) (i : ReferenceUVBareSlot r 0) :
    let e := (jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)).symm.trans
      ((finiteWindow_bareChiralitySwapSlots r).trans (jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)))
    referenceUV_bareRole (s.map e.toEmbedding) (e i) = referenceUV_bareRole s i := by
  classical
  intro e
  have hi : e i ∈ s.map e.toEmbedding ↔ i ∈ s := by rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  let E := jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)
  have he : E.symm (e i) = finiteWindow_bareChiralitySwapSlots r (E.symm i) :=
    E.symm_apply_apply _
  have h : (finiteWindow_bareChiralitySwapSlots r (E.symm i)).2.val % 2 =
      (E.symm i).2.val % 2 := (finiteWindow_bareChiralitySwapSlots_labels (E.symm i)).2.1
  have h' : (E.symm (e i)).2.val % 2 = (E.symm i).2.val % 2 := by
    rw [he]
    exact h
  dsimp only [E] at h'
  simp only [referenceUV_bareRole, hi, h']

/-- Swapping the two density blocks transports the actual finite
selection set, including both fast-colour counts. -/
theorem finiteWindow_bareSelections_exchange_iff (r f : ℕ)
    (s : Finset (ReferenceUVBareSlot r 0)) :
    let e := (jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)).symm.trans
      ((finiteWindow_bareChiralitySwapSlots r).trans (jetKernelOneStepInputEnum (referenceUV_bareDegree r 0)))
    s.map e.toEmbedding ∈ referenceUV_bareSelections r 0 f ↔
      s ∈ referenceUV_bareSelections r 0 f := by
  classical
  intro e
  have hCount (c : FirstTreeFieldRole) :
      firstTreeRoleCount (referenceUV_bareRole (s.map e.toEmbedding)) c =
        firstTreeRoleCount (referenceUV_bareRole s) c := by
    unfold firstTreeRoleCount
    refine Fintype.card_congr (e.symm.subtypeEquiv (fun i => ?_))
    have h := finiteWindow_bareRole_exchange r s (e.symm i)
    change referenceUV_bareRole (s.map e.toEmbedding) (e (e.symm i)) =
      referenceUV_bareRole s (e.symm i) at h
    rw [Equiv.apply_symm_apply] at h
    rw [h]
  simp only [referenceUV_bareSelections, Finset.mem_filter, Finset.mem_univ, true_and, hCount]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
