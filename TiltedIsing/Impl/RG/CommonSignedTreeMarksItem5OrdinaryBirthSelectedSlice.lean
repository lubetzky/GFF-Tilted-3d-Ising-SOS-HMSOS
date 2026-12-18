-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedLabels
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedSlices

import Mathlib.Tactic

/-! # The dimensionless slice of a selected ordinary birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The actual selected child's fixed-label position sum pays the
incoming degree reserve once. The price keeps the original mask, tag
test and cutoff, and includes the full sine displacement radius. -/
theorem ordinaryBirthSelected_childSlice_le_of_mass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2)) (c : Item5InputComponent)
    (i : Fin (r + 2)) (p : Fin (d.family.words i).length)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let t := j + 1
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let s := infraredScale D.shell t
    let a := d.family
    let n := (a.words i).length
    let l := α ∘ (a.words i).get
    let l' := (Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)) l
    let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source t) [] c) i (fun u => (α u, 0))).1
    1 + KernelChart.z H ≠ 0 → 1 + KernelChart.z K ≠ 0 → ‖1 + KernelChart.z H‖ ≤ 2 →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s < ⊤ →
    ENNReal.ofReal (sineBranchDegreeWeight b s n) *
      (ENNReal.ofReal (L.elim 1 (fun _ => R)) *
        ∑' x : {x : Fin n → Pt // x p = 0},
          emptyBirthRelativeMass X H K (X.source t) (Y.source t) a d.mask i c α x.val F κ τ keep) ≤
      ‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖ₑ *
        (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
          if jetKernelOneStepWordColorMask (d.color i) l' then
            emptyBirthSelectedLabelMass X H K F κ τ b R keep c (d.degree i) l' else 0) := by
  intro t H K s a n l l' L hH hK hmax hmass
  have hn : n = d.degree i + 2 := d.length i
  have hn₂ : 2 ≤ n := by rw [hn]; omega
  have h := emptyBirthRelativeMass_pinned_sum_le X H K (X.source t) (Y.source t)
    hH hK hmax a d.mask i hn₂ p c α F κ τ b R hb hR keep hmass
  refine (mul_le_mul_right h _).trans_eq ?_
  let V {m : ℕ} (ell : Fin m → JetLeg) := emptyBirthRelativeLabelSlice X H K F κ τ R keep c ell
  let g (n : ℕ) := ENNReal.ofReal (sineBranchDegreeWeight b s n)
  have hm : d.mask i l ↔ jetKernelOneStepWordColorMask (d.color i) l' := by
    unfold JetKernelOneStepColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro h u
      simpa [l'] using h (Fin.cast (d.length i).symm u)
    · intro h u
      simpa [l'] using h (Fin.cast (d.length i) u)
  have hcast {n n' : ℕ} (e : n = n') (l : Fin n → JetLeg) :
      V l = V ((Equiv.arrowCongr (finCongr e) (Equiv.refl JetLeg)) l) := by
    subst n'
    rfl
  change g n * (‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖ₑ *
      (ENNReal.ofReal ((17 / 16 : ℝ) ^ n) * (if d.mask i l then V l else 0))) =
    ‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖ₑ *
      (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
        if jetKernelOneStepWordColorMask (d.color i) l' then g (d.degree i + 2) * V l' else 0)
  by_cases hl : d.mask i l
  · have hs : V l = V l' := hcast hn l
    have hg : g (d.degree i + 2) = g n := congrArg g hn.symm
    have hp : (17 / 16 : ℝ) ^ (d.degree i + 2) = (17 / 16 : ℝ) ^ n :=
      congrArg ((17 / 16 : ℝ) ^ ·) hn.symm
    rw [ite_eq_left hl, ite_eq_left (hm.mp hl), ← hs, hg, hp]
    ac_rfl
  · simp only [ite_eq_right hl, ite_eq_right (mt hm.mpr hl), mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
