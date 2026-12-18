-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import all TiltedIsing.Impl.Reference.W4MarkedVertexPermutation
import Mathlib.Tactic

/-! # Moving one marked raw input to the root of the connected order -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Classical TiltedIsing.Impl.RG
open scoped BigOperators

private theorem rawColorContraction_permute_vertices
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) (σ : Equiv.Perm (Fin (r+1)))
    (K : Fin (r+1) → SourceRGRawKernel) :
    sourceRGRawColorContraction g _ (permDatum σ d) (K ∘ σ) =
      sourceRGRawColorContraction g _ d K := by
  let b := permDatum σ d
  have hq : b.pairs = d.pairs := rolePerm d σ _
  have hn : b.external = d.external := rolePerm d σ _
  have hl (i) : (b.family.words i).length = (d.family.words (σ i)).length :=
    (b.length i).trans (d.length (σ i)).symm
  let read {m : ℕ} (U : SourceRGRawKernel) (color : Fin m → Bool)
      (w : List (JetLeg × (ℤ × ℤ))) : ℂ :=
    if h : w.length = m then
      if ∀ j, (w.get (Fin.cast h.symm j)).1.1.val % 2 = 0 ↔ color j = true then
        U m (fun j => (w.get (Fin.cast h.symm j)).1) (fun j => (w.get (Fin.cast h.symm j)).2)
      else 0
    else 0
  have hRead {m n : ℕ} (U : SourceRGRawKernel) (color : Fin m → Bool)
      (h : n = m) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      (if ∀ j, (α j).1.val % 2 = 0 ↔ color (Fin.cast h j) = true then U n α x else 0) =
        read U color (List.ofFn (fun j => (α j, x j))) := by
    subst m
    simp [read, List.get_eq_getElem]
  have hm (a : JetKernelOneStepColorDatum (r+1)) (U : Fin (r+1) → SourceRGRawKernel) :
      sourceRGRawMaskedInput a.family a.mask U =
        fun i α x => read (U i) (a.color i) (List.ofFn (fun j => (α j, x j))) := by
    funext i α x
    rw [← hRead (U i) (a.color i) (a.length i) α x]
    unfold sourceRGRawMaskedInput JetKernelOneStepColorDatum.mask
    split_ifs <;> rfl
  have hAlt : HEq
      (jetKernelOneStepAlternatingContraction b.family g.value
        (sourceRGRawMaskedInput b.family b.mask (K ∘ σ)))
      (jetKernelOneStepAlternatingContraction d.family g.value
        (sourceRGRawMaskedInput d.family d.mask K)) := by
    rw [hm, hm]
    refine vertexAlternating d.family b.family σ g.value (fun i => read (K i) (d.color i))
      (fun i => (d.length i).symm ▸ d.even i) hq hn hl ?_
    intro i j
    exact (datumSlot b i j).trans (datumSlot d (σ i) (Fin.cast (hl i) j)).symm
  have sectorCongr {m n : ℕ}
      {F : (Fin m → JetLeg) → (Fin m → ℤ × ℤ) → ℂ}
      {G : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ}
      (h : m = n) (he : HEq F G) : sourceRGRawSector F = sourceRGRawSector G := by
    subst n
    cases he
    rfl
  exact sectorCongr hn hAlt

/-- At a fixed order the marked coefficient can be moved to vertex zero.
The relabelling preserves the masks and the signed retained output for
arbitrary raw children. -/
theorem routeB_rawMarkedColorSum_eq_root
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (J V : SourceRGRawKernel) (i : Fin (r+1)) (n : ℕ) (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) :
    (∑' d : JetKernelOneStepColorDatum (r+1), sourceRGRawColorContraction g _ d
      (fun v => if v = i then J else V) n a x) =
    ∑' d : JetKernelOneStepColorDatum (r+1), sourceRGRawColorContraction g _ d
      (Fin.cons J (fun _ : Fin r => V)) n a x := by
  let σ := Equiv.swap (0 : Fin (r+1)) i
  let E : Equiv.Perm (JetKernelOneStepColorDatum (r+1)) :=
    ⟨permDatum σ, permDatum σ.symm, permDatum_inv σ, permDatum_inv σ.symm⟩
  let K : Fin (r+1) → SourceRGRawKernel := Fin.cons J (fun _ : Fin r => V)
  refine (E.tsum_eq _).symm.trans (tsum_congr fun d => ?_)
  have hK (v : Fin (r+1)) : K v = if v = 0 then J else V := by
    refine Fin.cases ?_ (fun v => ?_) v <;> simp [K]
  have h : (fun v => if v = i then J else V) = K ∘ σ := by
    funext v
    simp only [Function.comp_apply, hK, σ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  change sourceRGRawColorContraction g _ (permDatum σ d)
    (fun v => if v = i then J else V) n a x = _
  rw [h, rawColorContraction_permute_vertices]

/-- Summing all owners converts the branching factorial into the
factorial of the ordinary vertices of the rooted cumulant. -/
theorem routeB_rawMarkedBranch_eq_root_of_summable
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (J V : SourceRGRawKernel) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let row (i : Fin (r+1)) (d : JetKernelOneStepColorDatum (r+1)) :=
      sourceRGRawColorContraction g _ d (fun v => if v = i then J else V) n a x
    (∀ i, Summable (row i)) →
    (∑' d, (((r+1).factorial : ℂ)⁻¹ * ∑ i, row i d)) =
      (r.factorial : ℂ)⁻¹ * ∑' d : JetKernelOneStepColorDatum (r+1),
        sourceRGRawColorContraction g _ d (Fin.cons J (fun _ : Fin r => V)) n a x := by
  intro row hm
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => hm i)]
  simp only [row, routeB_rawMarkedColorSum_eq_root, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

end TiltedIsing.Impl.Reference.Packet7R1
