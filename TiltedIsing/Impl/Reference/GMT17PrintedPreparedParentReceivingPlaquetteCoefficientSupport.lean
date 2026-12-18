-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCoefficientSum
import TiltedIsing.Impl.RG.JetKernelQuadraticReversal
import Mathlib.Tactic

/-! # Relative offsets of the actual one-pair plaquette fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem plaquette_complement_is_neighbor (σ : Equiv.Perm (Fin 4))
    (h : chartSiteParity (plaquetteOffset (σ 0)) ≠ chartSiteParity (plaquetteOffset (σ 1))) :
    let d := plaquetteOffset (σ 3) - plaquetteOffset (σ 2)
    d = e₁ ∨ d = -e₁ ∨ d = e₂ ∨ d = -e₂ := by
  revert σ
  decide

private theorem plaquette_nearest_retained
    (D : InfraredShellData) (a : ℝ) (v : Fin 4 → JetLeg × Position)
    (hV : printedPreparedPlaquetteOrderedCoefficient D a v ≠ 0) :
    let d := chartCellSite (v 3).1.1 (v 3).2 - chartCellSite (v 2).1.1 (v 2).2
    d = e₁ ∨ d = -e₁ ∨ d = e₂ ∨ d = -e₂ := by
  intro d
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  have hg : g (v 0) (v 1) ≠ 0 := by
    intro h
    apply hV
    change _ * g (v 0) (v 1) = 0
    rw [h, mul_zero]
  have hcolor : (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 = 1 := by
    change jetKernelOneStepShellPairing _ (v 0) (v 1) ≠ 0 at hg
    unfold jetKernelOneStepShellPairing at hg
    split_ifs at hg with h
    · exact ⟨h.1, h.2.1⟩
    · exact (hg rfl).elim
  obtain ⟨_, σ, t, ht⟩ := printedPreparedPlaquette_orderedCoefficient_geometry D a v hV
  have hpa (j : Fin 4) := (congrArg chartSiteParity (ht j)).trans
    (chartCellSite_parity (v j).1.1 (v j).2)
  have hp : chartSiteParity (plaquetteOffset (σ 0)) ≠ chartSiteParity (plaquetteOffset (σ 1)) := by
    intro he
    have H₀ := hpa 0
    have H₁ := hpa 1
    rw [hcolor.1] at H₀
    rw [hcolor.2] at H₁
    simp only [chartSiteParity, Prod.fst_add, Prod.snd_add, Nat.cast_zero, Nat.cast_one] at he H₀ H₁
    omega
  have hd : d = plaquetteOffset (σ 3) - plaquetteOffset (σ 2) := by
    dsimp only [d]
    rw [← ht 3, ← ht 2]
    abel
  rw [hd]
  exact plaquette_complement_is_neighbor σ hp

/-- At this top-shell address the retained legs are zero jets, since the
bare plaquette has only value slots. On the diagonal black–white row
all four possible cell displacements are the folded unit neighbors. -/
theorem printedPreparedPlaquette_normalizedOnePair_diagonal_support
    (D : InfraredShellData) (a z : ℝ) (i : PrintedPreparedPlaquetteOnePair)
    (w : Fin 2) (m : Fin 2 → JetMultiIndex) (x : Position)
    (h : (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
      (1 + (z : ℂ))).value 2 (fun j => (jetQuadraticLabels w j, m j)) ![0,x] ≠ 0) :
    m = (fun _ => JetMultiIndex.zero) ∧
      (x = 0 ∨ x = (-1, -1) ∨ x = (0, -1) ∨ x = (-1, 0)) := by
  let α (j : Fin 2) := (jetQuadraticLabels w j, m j)
  let X : Fin 2 → Position := ![0,x]
  let V (π : Equiv.Perm (Fin 2)) (f : Fin 2 → JetLeg × Position) : Fin 4 → JetLeg × Position :=
    Fin.append f (fun j => (α (π j), X (π j)))
  have hnz : ∃ (π : Equiv.Perm (Fin 2)) (f : Fin 2 → JetLeg × Position),
      printedPreparedPlaquetteOrderedCoefficient D a (V π f) ≠ 0 := by
    by_contra! hn
    apply h
    have hh := printedPreparedPlaquette_normalizedOnePair_value D a z i α X
    change _ = _ * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
      ∑' f : Fin 2 → JetLeg × Position, if printedPreparedPlaquetteOrderedMask i (V π f) then
        printedPreparedPlaquetteOrderedCoefficient D a (V π f) else 0 at hh
    change _ ≠ 0 at h
    change _ = 0
    rw [hh]
    simp [hn]
  obtain ⟨π, f, hf⟩ := hnz
  constructor
  · funext j
    have H := (printedPreparedPlaquette_orderedCoefficient_geometry D a (V π f) hf).1
      (Fin.natAdd 2 (π.symm j))
    simpa only [V, Fin.append_right, Equiv.apply_symm_apply] using H
  have hv := plaquette_nearest_retained D a (V π f) hf
  let Δ (d : Position) : Prop := d = e₁ ∨ d = -e₁ ∨ d = e₂ ∨ d = -e₂
  have hneg (d : Position) (hd : Δ (-d)) : Δ d := by
    rcases hd with h | h | h | h
    · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))
    · exact Or.inl (neg_inj.mp h)
    · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp h)))
    · exact Or.inr (Or.inr (Or.inl (neg_inj.mp h)))
  have hperms : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide
  have hπ := hperms π
  let d := chartCellSite (jetWhiteLabel w) x
  have hb : chartCellSite (jetBlackLabel w) 0 = 0 := by fin_cases w <;> rfl
  have hd : Δ d := by
    rcases hπ with rfl | rfl
    · change Δ (chartCellSite (jetWhiteLabel w) x - chartCellSite (jetBlackLabel w) 0) at hv
      simpa only [hb, sub_zero] using hv
    · apply hneg
      change Δ (chartCellSite (jetBlackLabel w) 0 - chartCellSite (jetWhiteLabel w) x) at hv
      simpa only [hb, zero_sub] using hv
  have hx : x = chartSiteCell d := (chartSiteCell_cellSite (jetWhiteLabel w) x).symm
  rcases hd with h | h | h | h
  · exact Or.inl (hx.trans (congrArg chartSiteCell h))
  · exact Or.inr (Or.inl (hx.trans (congrArg chartSiteCell h)))
  · exact Or.inr (Or.inr (Or.inl (hx.trans (congrArg chartSiteCell h))))
  · exact Or.inr (Or.inr (Or.inr (hx.trans (congrArg chartSiteCell h))))

end TiltedIsing.Impl.Reference.GMT17Printed
