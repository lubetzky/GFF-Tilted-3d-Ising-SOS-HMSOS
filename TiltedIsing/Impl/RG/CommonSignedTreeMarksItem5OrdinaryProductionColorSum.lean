-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionLabels
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionLabelSummable

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionLabelContraction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionLabelRegular
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingWickField
import Mathlib.Tactic

/-! # Ordinary production readback at each complete exterior probe -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A canonical ordinary color before restoring the exterior order and
translation character, including its sibling factorial. -/
@[expose] noncomputable def Item5FieldColor.unalternatedOrdinary {p : Fin 2 → ℝ × ℝ} {n : ℕ}
    (d : Item5FieldColor n) (g : JetKernelOneStepPairingData p) (K : Raw)
    (a : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  let c := d.datum
  ((d.siblings + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization c.family *
    jetKernelOneStepContraction c.family g.value
      (sourceRGRawMaskedInput c.family c.mask (fun _ => K))
      (fun i => a (Fin.cast d.external_eq i)) (fun i => x (Fin.cast d.external_eq i))

namespace Item5PrimitivePrefix

/-- Before exterior restoration, the signed ordinary series on the
original addresses is the sum of canonical unalternated color contractions
on both charts. The positive sine shells use the primitive shell budget
for the displaced raw rows that enter the production identification. -/
theorem tsum_ordinaryCenteredLabels_eq_production_of_summable
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j : ℕ)
    {n : ℕ} (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt)
    {κ b c₁ cΓ R : ℝ}
    (hShell : D.loc = .sine → j ≠ 0 →
      Nonempty (SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R))
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤) :
    let H : Hist j := fun k => B.history k.val
    let V := B.centeredProductionState j
    let g := B.paired j
    let f (i : Item5UnmarkedFieldAddress (n + 2) []) :=
      if Item5UnmarkedFieldAddress.ComponentsAllowed D j i then
        Item5UnmarkedFieldAddress.coefficient V H (B.source j) g a x i else 0
    let raw (d : Item5FieldColor (n + 2)) := d.unalternatedOrdinary g (B.sourcePrepared j []) a x
    Summable f → Summable raw ∧ (∑' i, f i) = ∑' d, raw d := by
  intro H V g f raw hs
  have hgroup (d : Item5FieldColor (n + 2)) : (∑' i, f ⟨d, i⟩) = raw d := by
    let c := d.datum
    let l (i : Fin c.external) := a (Fin.cast d.external_eq i)
    let y (i : Fin c.external) := x (Fin.cast d.external_eq i)
    let Sel := Finset.univ.pi (fun _ : Fin (d.siblings + 1) => Item5CenteredState.selection D j [])
    have hnil (owner : Fin ([] : SourceWord).length → Fin (d.siblings + 1)) (i) :
        subword [] owner i = [] := by simp [subword]
    let F (i : Item5CenteredUnmarkedAddress c.family []) :=
      if i.2.2.2 ∈ Sel then i.coefficient c.mask g.value (fun w _ => V.component H (B.source j) w)
        l y else 0
    have hF (i : Item5CenteredUnmarkedAddress c.family []) : f ⟨d, i⟩ = F i := by
      have hmem : Item5UnmarkedFieldAddress.ComponentsAllowed D j ⟨d, i⟩ ↔ i.2.2.2 ∈ Sel := by
        unfold Item5UnmarkedFieldAddress.ComponentsAllowed
        simp only [Sel, Finset.mem_pi, hnil]
        exact ⟨fun h k _ => h k, fun h k => h k (Finset.mem_univ k)⟩
      exact if_congr hmem rfl rfl
    have hsum : Summable F := (hs.sigma_factor d).congr hF
    have hEven (i : Fin (d.siblings + 1)) : Even (c.family.words i).length := by
      rw [c.length]
      exact c.even i
    have hEq :
        (∑' i, F i) = ((d.siblings + 1).factorial : ℂ)⁻¹ *
          jetKernelOneStepDatumNormalization c.family *
          allocate [] (V.prepared H (B.source j)) (fun K =>
            jetKernelOneStepContraction c.family g.value (sourceRGRawMaskedInput c.family c.mask K) l y) := by
      refine V.tsum_centeredAddresses_eq_contraction_of_readback H (B.source j) [] c.family c.mask g.value l y
        (fun owner hcenter => ?_) ?_
      · by_cases hS : D.loc = .sine ∧ j ≠ 0
        · obtain ⟨S⟩ := hShell hS.1 hS.2
          cases d with
          | inl u =>
            have hDegree : ∀ i : Fin 1, (c.family.words i).length ≠ 2 := by
              intro i hi
              have ht := c.total_degree
              have he := u.property
              have hp := u.val.pairs_pos
              change 0 < c.pairs at hp
              change c.external = n + 2 at he
              have hlen := c.length i
              have hi₀ : i = 0 := Subsingleton.elim _ _
              change (∑ k : Fin 1, (c.degree k + 2)) = _ at ht
              rw [Fin.sum_univ_one, ← hi₀] at ht
              omega
            exact V.preparedContraction_eq_tsum_centerRows_of_regularComponents
              H (B.source j) [] owner c.family hEven c.mask g.value l y (fun _ _ i => Or.inr (hDegree i)) hcenter
          | inr u =>
            let branchNontrivial : Nontrivial (Fin ((Item5FieldColor.siblings (.inr u : Item5FieldColor (n + 2))) + 1)) := by
              change Nontrivial (Fin (u.1 + 2))
              infer_instance
            exact V.preparedContraction_eq_tsum_centerRows_of_componentSummability
              H (B.source j) [] owner c.family hEven c.mask g.value 0 c.pivot l y
              (fun h α _ b _ => by
                simp only [hnil]
                exact B.summable_ordinaryRawWickLabel_sine_of_joinedNorm j hS.2 hS.1
                  (.inr u) S hκ hb hO h α y b) hcenter
        · refine V.preparedContraction_eq_tsum_centerRows_of_regularComponents
            H (B.source j) [] owner c.family hEven c.mask g.value l y (fun b hb i => Or.inl ?_) hcenter
          have hcomp := (Finset.mem_pi.mp hb) i (Finset.mem_univ i)
          rw [hnil] at hcomp
          have hi : b i (Finset.mem_univ i) = .regular := by
            simpa only [Item5CenteredState.selection, hS, and_true, ite_false, Finset.mem_singleton] using hcomp
          rw [hi]
          rfl
      · simpa only [F, Sel, hnil] using hsum
    rw [tsum_congr hF, hEq, B.centeredProductionState_prepared]
    simp only [allocate, hnil, List.length_nil, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      Finset.prod_const_one, Fintype.sum_unique]
    rfl
  exact ⟨hs.sigma.congr hgroup, hs.tsum_sigma.trans (tsum_congr hgroup)⟩

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
