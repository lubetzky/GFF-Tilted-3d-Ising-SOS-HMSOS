-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteMaskSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteLabels
import Mathlib.Tactic

/-! # Sum of the shell-one plaquette coefficients at fixed retained sites -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

theorem printedPreparedPlaquette_orderedCoefficient_geometry
    (D : InfraredShellData) (a : ℝ) (v : Fin 4 → JetLeg × Position)
    (hV : printedPreparedPlaquetteOrderedCoefficient D a v ≠ 0) :
    (∀ j, (v j).1.2 = JetMultiIndex.zero) ∧
      ∃ (σ : Equiv.Perm (Fin 4)) (t : Position),
        ∀ j, t + plaquetteOffset (σ j) = chartCellSite (v j).1.1 (v j).2 := by
  have hB : (printedPreparedBareTerm a .plaquette).value 4 (fun j => (v j).1)
      (fun j => (v j).2) ≠ 0 := fun h => hV (by
    simp only [printedPreparedPlaquetteOrderedCoefficient, h, zero_mul])
  have hjet (j : Fin 4) : (v j).1.2 = JetMultiIndex.zero := by
    by_contra h
    exact hB (barePlaquette_value_zero_of_jet a _ _ (fun H => h (H j)))
  let b (j : Fin 4) := (v j).1.1
  have hb : (fun j => (v j).1) = fun j => (b j, JetMultiIndex.zero) := by
    funext j
    exact Prod.ext rfl (hjet j)
  have hgeom : ∃ (σ : Equiv.Perm (Fin 4)) (t : Position),
      ∀ j, t + plaquetteOffset (σ j) = chartCellSite (b j) (v j).2 := by
    by_contra h
    have hn (σ : Equiv.Perm (Fin 4)) (t : Position) :
        ¬ ∀ j, t + plaquetteOffset (σ j) = chartCellSite (b j) (v j).2 :=
      fun ht => h ⟨σ, t, ht⟩
    apply hB
    have H := printedPreparedBareTerm_eq_translatedPermutations a .plaquette (by decide) b
      (fun j => (v j).2)
    change (printedPreparedBareTerm a .plaquette).value 4 (fun j => (b j, JetMultiIndex.zero))
      (fun j => (v j).2) = _ at H
    rw [hb, H]
    change _ * (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      ∑' t : Position, if ∀ j, t + plaquetteOffset (σ j) = chartCellSite (b j) (v j).2 then
        (1 : ℂ) else 0) * _ = 0
    simp only [hn, if_false, tsum_zero, mul_zero, Finset.sum_const_zero, zero_mul]
  exact ⟨hjet, hgeom⟩

private theorem orderedCoefficient_support
    (D : InfraredShellData) (a : ℝ) (r : Fin 2 → JetLeg × Position) :
    (Function.support (fun f : Fin 2 → JetLeg × Position =>
      printedPreparedPlaquetteOrderedCoefficient D a (Fin.append f r))).Finite := by
  let P := chartCellSite (r 0).1.1 (r 0).2
  let decode (u : (Fin 2 → Fin 4) × Equiv.Perm (Fin 4)) (k : Fin 2) : JetLeg × Position :=
    ((u.1 k, JetMultiIndex.zero),
      chartSiteCell (P - plaquetteOffset (u.2 2) + plaquetteOffset (u.2 (Fin.castAdd 2 k))))
  refine (Set.finite_range decode).subset ?_
  intro f hf
  let v : Fin 4 → JetLeg × Position := Fin.append f r
  have hV : printedPreparedPlaquetteOrderedCoefficient D a v ≠ 0 := hf
  obtain ⟨hjet, hgeom⟩ := printedPreparedPlaquette_orderedCoefficient_geometry D a v hV
  obtain ⟨σ, t, ht⟩ := hgeom
  have ht' : t = P - plaquetteOffset (σ 2) := by
    apply eq_sub_of_add_eq
    exact ht 2
  refine ⟨⟨fun k => (f k).1.1, σ⟩, ?_⟩
  funext k
  apply Prod.ext
  · refine Prod.ext rfl ?_
    simpa only [decode, v, Fin.append_left] using (hjet (Fin.castAdd 2 k)).symm
  · have h := congrArg chartSiteCell (ht (Fin.castAdd 2 k))
    rw [ht', chartSiteCell_cellSite] at h
    simpa only [decode, v, Fin.append_left] using h

private theorem orderedMask_sum
    (D : InfraredShellData) (a : ℝ)
    (r : Fin 2 → JetLeg × Position) :
    (∑ i : PrintedPreparedPlaquetteOnePair, ∑' f : Fin 2 → JetLeg × Position,
      if printedPreparedPlaquetteOrderedMask i (Fin.append f r) then
        printedPreparedPlaquetteOrderedCoefficient D a (Fin.append f r) else 0) =
      12 * ∑' f : Fin 2 → JetLeg × Position,
        if (f 0).1.1.val % 2 = 0 ∧ (f 1).1.1.val % 2 ≠ 0 then
          printedPreparedPlaquetteOrderedCoefficient D a (Fin.append f r) else 0 := by
  let F (v : Fin 4 → JetLeg × Position) := printedPreparedPlaquetteOrderedCoefficient D a v
  let v (f : Fin 2 → JetLeg × Position) : Fin 4 → JetLeg × Position := Fin.append f r
  let T (i : PrintedPreparedPlaquetteOnePair) (f : Fin 2 → JetLeg × Position) :=
    if printedPreparedPlaquetteOrderedMask i (v f) then F (v f) else 0
  have hs (i : PrintedPreparedPlaquetteOnePair) : Summable (T i) := by
    have hsupp := orderedCoefficient_support D a r
    refine summable_of_ne_finset_zero (s := hsupp.toFinset) fun f hf => ?_
    have hzero : F (v f) = 0 := by
      by_contra h
      exact hf (hsupp.mem_toFinset.mpr h)
    simp [T, hzero]
  change (∑ i, ∑' f, T i f) = _
  rw [← Summable.tsum_finsetSum (fun i _ => hs i), ← tsum_mul_left]
  apply tsum_congr
  intro f
  rw [← printedPreparedPlaquette_onePairEquiv.sum_comp, Fintype.sum_sigma]
  let S := JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2)
  let I (s : S) := JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) s
  have hmask (s : S) :
      (∑ b : I s, T (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) f) =
        if (f 0).1.1.val % 2 = 0 ∧ (f 1).1.1.val % 2 ≠ 0 then 2 * F (v f) else 0 := by
    exact sum_maskOrderedRow s (v f) F
  have hcard : Fintype.card S = 6 := by
    unfold S
    rw [jetKernelOneStepSelections_card, Fin.prod_univ_one]
    decide
  change (∑ s : S, ∑ b : I s, _) = _
  rw [show (∑ s : S, ∑ b : I s, T (printedPreparedPlaquette_onePairEquiv ⟨s, b⟩) f) =
      ∑ _ : S, if (f 0).1.1.val % 2 = 0 ∧ (f 1).1.1.val % 2 ≠ 0 then 2 * F (v f) else 0 from
    Finset.sum_congr rfl fun s _ => hmask s]
  rw [Finset.sum_const, Finset.card_univ, hcard]
  split_ifs <;> simp [nsmul_eq_mul] <;> ring

/-- Both exterior assignments survive the sum over the actual one-pair
addresses. All twelve masks and selections for each ordered fast row
are collected at fixed retained sites before any Fourier readout. -/
theorem printedPreparedPlaquette_sum_onePair_value
    (D : InfraredShellData) (a z : ℝ) (α : Fin 2 → JetLeg) (x : Fin 2 → Position) :
    (∑ i : PrintedPreparedPlaquetteOnePair,
      (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
        (1 + (z : ℂ))).value 2 α x) =
      ((1 + (z : ℂ))⁻¹ / 2) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
        ∑' f : Fin 2 → JetLeg × Position,
          if (f 0).1.1.val % 2 = 0 ∧ (f 1).1.1.val % 2 ≠ 0 then
            printedPreparedPlaquetteOrderedCoefficient D a
              (Fin.append f (fun j => (α (π j), x (π j)))) else 0 := by
  simp_rw [printedPreparedPlaquette_normalizedOnePair_value D a z]
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply Eq.trans _ (show
    ((1 + (z : ℂ))⁻¹ / 24) * (12 * (∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
      ∑' f : Fin 2 → JetLeg × Position,
        if (f 0).1.1.val % 2 = 0 ∧ (f 1).1.1.val % 2 ≠ 0 then
          printedPreparedPlaquetteOrderedCoefficient D a
            (Fin.append f (fun j => (α (π j), x (π j)))) else 0)) = _ by ring)
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [← Finset.mul_sum, orderedMask_sum D a]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
