-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickChoiceSum

import Mathlib.Tactic

/-! # Choosing the signed sites on the actual two-leg support -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- A branching history provides the contracted slot in either ordering
of a two-leg input. The retained slot, when present, is the pivot. -/
theorem wickSineLeaf_exists_of_history {r q n : ℕ} [Nontrivial (Fin (r + 1))]
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (i : Fin (r + 1)) (hlen : (d.words i).length = 2)
    (π : Equiv.Perm (Fin 2)) (w a : Fin 2) (c : ℂ) :
    ∃ leaf : WickSineLeaf d i,
      leaf.order = π ∧ leaf.flavor = w ∧ leaf.axis = a ∧ leaf.coefficient = c := by
  obtain ⟨_, moving, j, _, hm, _⟩ := wickHistory_sineChild_slots d h i hlen
  let k := π.symm (Fin.cast hlen moving)
  have hk : Fin.cast hlen.symm (π k) = moving := by
    simp [k]
  have hb (k : Fin 2) : ∃ b : Bool, (if b then (0 : Fin 2) else 1) = k := by
    fin_cases k
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨b, hb⟩ := hb k
  exact ⟨⟨hlen, π, b, w, a, c, j, by rw [hb, hk, hm]⟩, rfl, rfl, rfl, rfl⟩

/-- The sine slope can only contribute at degree two. -/
theorem sineSlope_value_eq_zero_of_ne_two (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    {m : ℕ} (hm : m ≠ 2) (l : Fin m → JetLeg) (x : Fin m → Pt) :
    (sineSlope p w a).value m l x = 0 := by
  change jetAntisymmetrize _ m l x = 0
  cases m with
  | zero => simp [jetAntisymmetrize, jetRestoreRelative]
  | succ m =>
    cases m with
    | zero => simp [jetAntisymmetrize, jetRestoreRelative]
    | succ m =>
      cases m with
      | zero => exact (hm rfl).elim
      | succ m => simp [jetAntisymmetrize, jetRestoreRelative]

/-- The only nonzero positions of an oriented slope are its two signed
displacements relative to the fixed leg. This is a support statement
about the actual coefficient of the sine kernel. -/
theorem sineSlope_mem_site_support (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2))
    (hπ : l ∘ π = jetQuadraticWord w JetMultiIndex.zero) (moveBlack : Bool)
    (hv : (sineSlope p w a).value 2 l x ≠ 0) :
    ∃ b : Bool, x (π (if moveBlack then 0 else 1)) - x (π (if moveBlack then 1 else 0)) =
      sineWickSite (some a) 0 b := by
  rw [sineSlope_value_of_perm p w a l x π hπ] at hv
  have hd : x (π 1) - x (π 0) = sineAxis a ∨ x (π 1) - x (π 0) = -sineAxis a := by
    by_contra h
    push Not at h
    simp [h.1, h.2] at hv
  cases moveBlack
  · rcases hd with he | he
    · exact ⟨true, by simpa [sineWickSite] using he⟩
    · exact ⟨false, by simpa [sineWickSite] using he⟩
  · have hswap : x (π 0) - x (π 1) = -(x (π 1) - x (π 0)) := by abel
    rcases hd with he | he
    · exact ⟨false, by simp [sineWickSite, hswap, he]⟩
    · exact ⟨true, by simp [sineWickSite, hswap, he]⟩

/-- The original masked, rescaled product vanishes outside the geometric
support of any selected sine component, even if another child has the
same positions or leg labels. -/
theorem wickSineRelativeSupport_of_inputProduct_ne_zero {p : Fin 2 → ℝ × ℝ}
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i : Fin (r + 1)) (leaf : WickSineLeaf d i)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (s : ℝ)
    (hK : K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (hprod : jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun k => (K k).rescaleJets s)) z ≠ 0) :
    let l : Fin 2 → JetLeg := fun k => (z ((d.words i).get (Fin.cast leaf.length_eq.symm k))).1
    l ∘ leaf.order = jetQuadraticWord leaf.flavor JetMultiIndex.zero →
    wickSineRelativeSupport (some leaf)
      (fun k => ((z ((d.words i).get k)).1,
        (z ((d.words i).get k)).2 - (z ((d.words i).get leaf.fixed)).2)) := by
  intro l htags
  let x : Fin 2 → Pt := fun k => (z ((d.words i).get (Fin.cast leaf.length_eq.symm k))).2
  have hvalue : (sineSlope p leaf.flavor leaf.axis).value 2 l x ≠ 0 := by
    intro hv
    apply hprod
    rw [jetKernelOneStepInputProduct]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold jetKernelOneStepMaskedInput
    split_ifs with hm
    · change ((K i).rescaleJets s).value _ _ _ = 0
      rw [hK]
      change (s : ℂ) ^ _ * (leaf.coefficient * (sineSlope p leaf.flavor leaf.axis).value _ _ _) = 0
      rw [wickSineValue_cast _ leaf.length_eq]
      change (s : ℂ) ^ _ * (leaf.coefficient * (sineSlope p leaf.flavor leaf.axis).value 2 l x) = 0
      rw [hv, mul_zero, mul_zero]
    · rfl
  exact sineSlope_mem_site_support p leaf.flavor leaf.axis l x leaf.order htags leaf.moveBlack hvalue

end TiltedIsing.Impl.RG.Packet3
