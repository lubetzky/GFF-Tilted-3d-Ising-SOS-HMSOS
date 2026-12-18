-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptyRelativeSlice

/-! # Color slices on the original empty selected allocation -/

@[expose] public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Dimensionless label mass of the empty selected birth. The common
old field normalizer and the allowance for its change are supplied by
the fixed complete-color sum. -/
noncomputable def emptyBirthSelectedLabelMass {D : KernelChart} {j : ℕ}
    (X : Item5PrimitivePrefix D) (H K : Hist j) (F : Item5Cutoff) (κ τ b R : ℝ)
    (keep : List (Option ℕ) → Prop) (kind : Item5InputComponent)
    (n : ℕ) (l : Fin (n + 2) → JetLeg) : ENNReal :=
  ENNReal.ofReal (sineBranchDegreeWeight b (infraredScale D.shell j) (n + 2)) *
    emptyBirthRelativeLabelSlice X H K F κ τ R keep kind l

/-- Complete-color bound on the actual selected empty allocation of an
inherited-child birth. The same original cutoff is used for its
relative envelope, ratio change and remaining tag test. -/
theorem emptyBirthSelectedLabelSlices_of_regularMass
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
    (hi : item5AllocationSlots owner k = []) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let t := j + 1
    let X := P.replaceBefore Q t
    let Y := P.replaceBefore Q (t + 1)
    let s := infraredScale D.shell t
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => Y.history u.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let a := d.family
    let Z u := Item5ChildAllocation (L := JetLeg) a pivot owner u
    let n := (a.words k).length
    let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner k).length)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s < ⊤ →
    ∃ U U' : Z k → ENNReal,
      (∑' z, U' z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
        (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree k + 2)) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color k) l then
            emptyBirthSelectedLabelMass X H K F κ τ b R keep (c k) (d.degree k) l else 0) ∧
      ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ u, Z u) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let α u := (jetKernelOneStepRelativeOccurrence a pivot (fun u => (z u).1) u).1
        let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words k).get))
        let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
          (X.source t) ((item5AllocationSlots owner k).map (z k).2) (c k)) k
          (fun u => (α u, 0))).1
        Env (fun u p => e * rootedRequestMass X Y t d pivot v F κ τ k keep u p) (U (z k)) ∧
          ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z k) ≤ U' (z k) := by
  intro t X Y s H K ζ ξ a Z n g hζ hξ hmax hmass
  let ℓ (z : Z k) := Prod.fst ∘ z.1.val
  let D₀ := Item5CenteredState.localState D
  let J := {x : Fin n → Pt // x (pivot k) = 0}
  let G (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    emptyBirthRelativeMass X H K (X.source t) (Y.source t) a d.mask k (c k)
      (extendChildLegs a k l) x F κ τ keep
  let L (l : Fin n → JetLeg) :=
    (item5CenteredChild a d.mask (D₀.component H (X.source t) [] (c k)) k
      (fun u => (extendChildLegs a k l u, 0))).1
  let C (l : Fin n → JetLeg) := ENNReal.ofReal ((L l).elim 1 (fun _ => R))
  let U (z : Z k) := ENNReal.ofReal g * G (ℓ z) (Prod.snd ∘ z.1.val)
  let U' (z : Z k) := C (ℓ z) * U z
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : 0 ≤ g := by unfold g; positivity
  have hn : n = d.degree k + 2 := d.length k
  have hdeg : 2 ≤ n := by omega
  have hζ' : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ)
  have hξ' : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hξ)
  refine ⟨U, U', ?_, ?_⟩
  · let N := ‖ζ⁻¹ ^ (n / 2)‖ₑ
    let S := ENNReal.ofReal ((17 / 16 : ℝ) ^ n)
    let A (l : Fin n → JetLeg) := emptyBirthRelativeLabelSlice X H K F κ τ R keep (c k) l
    have hbound (l : Fin n → JetLeg) :
        (∑' z : {z : Z k // ℓ z = l}, U' z.val) ≤
          N * (S * if d.mask k l then ENNReal.ofReal g * A l else 0) := by
      let toPosition (z : {z : Z k // ℓ z = l}) : J :=
        ⟨Prod.snd ∘ z.val.1.val, z.val.1.property⟩
      have hinj : Function.Injective toPosition := by
        intro u v huv
        have hpos := congrArg Subtype.val huv
        have hleg : ℓ u.val = ℓ v.val := u.property.trans v.property.symm
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact funext fun f => Prod.ext (congrFun hleg f) (congrFun hpos f)
        · funext e
          have he := item5AllocationSlots_mem owner k e
          rw [hi] at he
          exact False.elim (List.not_mem_nil he)
      have hp (z : {z : Z k // ℓ z = l}) :
          U' z.val = ENNReal.ofReal g * (C l * G l (toPosition z).val) := by
        change C (ℓ z.val) * (ENNReal.ofReal g * G (ℓ z.val) _) = _
        rw [z.property]
        ac_rfl
      simp_rw [hp, ENNReal.tsum_mul_left]
      have hinter := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun x : J => G l x.val)
      refine (mul_le_mul_right (mul_le_mul_right hinter (C l)) (ENNReal.ofReal g)).trans ?_
      have h := emptyBirthRelativeMass_pinned_sum_le X H K (X.source t) (Y.source t) hζ' hξ'
        (hmax.trans (by norm_num)) a d.mask k hdeg (pivot k) (c k) (extendChildLegs a k l)
        F κ τ b R hb hR keep hmass
      have hslice : C l * (∑' x : J, G l x.val) ≤ N * (S * if d.mask k l then A l else 0) := by
        simpa only [C, L, N, S, A, G, extendChildLegs_word a k l] using h
      refine (mul_le_mul_right hslice _).trans_eq ?_
      by_cases hm : d.mask k l <;> simp only [hm, ite_true, ite_false, mul_zero] <;> ac_rfl
    rw [← ENNReal.tsum_fiberwise U' ℓ, tsum_fintype]
    refine (Finset.sum_le_sum fun l _ => hbound l).trans_eq ?_
    simp only [← Finset.mul_sum, N, S, hn]
    congr 2
    let E := Equiv.arrowCongr (finCongr (d.length k)) (Equiv.refl JetLeg)
    refine Fintype.sum_equiv E _ _ fun l => ?_
    have hm : d.mask k l ↔ jetKernelOneStepWordColorMask (d.color k) (E l) := by
      unfold JetKernelOneStepColorDatum.mask jetKernelOneStepWordColorMask
      constructor
      · intro h f
        simpa [E] using h (Fin.cast (d.length k).symm f)
      · intro h f
        simpa [E] using h (Fin.cast (d.length k) f)
    refine if_congr hm ?_ rfl
    have hg' : g = sineBranchDegreeWeight b s n := by
      unfold g sineBranchDegreeWeight engineeringDimension
      rw [hi, List.length_nil]
      ring_nf
    rw [hg']
    have hcast {n n' : ℕ} (h : n = n') (f : Fin n → JetLeg)
        (B : (n : ℕ) → (Fin n → JetLeg) → ENNReal) :
        B n f = B n' ((Equiv.arrowCongr (finCongr h) (Equiv.refl JetLeg)) f) := by
      subst n'
      rfl
    exact hcast (d.length k) l fun n f =>
      ENNReal.ofReal (sineBranchDegreeWeight b s n) * emptyBirthRelativeLabelSlice X H K F κ τ R keep (c k) f
  · intro π h z x α v e L'
    have hα : α ∘ (a.words k).get = ℓ (z k) :=
      relativeOccurrence_childLegs a pivot owner z k
    have hα' := extendChildLegs_word a k (ℓ (z k))
    have hL : L' = L (ℓ (z k)) := by
      change (item5CenteredChild a d.mask (D₀.component H (X.source t)
        ((item5AllocationSlots owner k).map (z k).2) (c k)) k _).1 = _
      rw [hi, List.map_nil]
      exact congrArg Prod.fst (item5CenteredChild_eq_of_wordSlots a d.mask _ k
        (funext fun f => Prod.ext (congrFun (hα.trans hα'.symm) f) rfl))
    constructor
    · have he : e = ENNReal.ofReal (g * s ^ jetWordOrder (extendChildLegs a k (ℓ (z k)) ∘ (a.words k).get)) :=
        congrArg (fun l : Fin n → JetLeg => ENNReal.ofReal (g * s ^ jetWordOrder l)) (hα.trans hα'.symm)
      rw [he]
      exact rootedRequestMass_emptyBirthSelected_env_of_relativeMass P Q t d pivot v k rfl hi
        (extendChildLegs a k (ℓ (z k))) hα' F κ τ g hg keep hζ hξ hmax
    · rw [hL]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
