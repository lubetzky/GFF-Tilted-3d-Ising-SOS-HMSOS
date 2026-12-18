-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthEmptyChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import Mathlib.Tactic

/-! # Color slices for empty selected scalar births -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- The empty selected child uses its ordinary predecessor label array.
Both the local change and the ratio change use the original cutoff and
the same array for every scalar color, history and relative placement. -/
theorem vacuumEmptyBirthChild_labelSlices_of_regularMass
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1))
    (hi : item5AllocationSlots owner k = []) (c : Fin (r + 1) → Item5InputComponent)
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
    let Z u := Item5ChildAllocation (L := JetLeg) a d.vacuumPivot owner u
    let n := (a.words k).length
    let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner k).length)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s < ⊤ →
    ∃ U U' : Z k → ENNReal,
      (∑' z, U' z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
        (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree k + 2)) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color k) l then
            emptyBirthSelectedLabelMass X H K F κ τ b R keep (c k) (d.degree k) l else 0) ∧
      ∀ (h : ChannelIx a) (u : Pt) (z : ∀ i, Z i) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        let S := item5RootedBranchChildRequest a d.vacuumPivot owner u z x k
        childRequestWeight S b s * childMass X Y t d u v F κ τ k keep ≤ U (z k) ∧
          ENNReal.ofReal ((parentOrientations X t d owner z c k).elim 1 (fun _ => R)) * U (z k) ≤ U' (z k) := by
  intro t X Y s H K ζ ξ a Z n g hζ hξ hmax hmass
  let ℓ (z : Z k) := Prod.fst ∘ z.1.val
  let D₀ := Item5CenteredState.localState D
  let J := {x : Fin n → Pt // x (d.vacuumPivot k) = 0}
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
        (hmax.trans (by norm_num)) a d.mask k hdeg (d.vacuumPivot k) (c k) (extendChildLegs a k l)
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
      unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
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
  · intro h u z x v S
    let α i := (jetKernelOneStepRelativeOccurrence a d.vacuumPivot (fun t => (z t).1) i).1
    have hα : α ∘ (a.words k).get = ℓ (z k) :=
      relativeOccurrence_childLegs a d.vacuumPivot owner z k
    have hα' := extendChildLegs_word a k (ℓ (z k))
    have hlegs : α ∘ (a.words k).get = extendChildLegs a k (ℓ (z k)) ∘ (a.words k).get :=
      hα.trans hα'.symm
    have hL : parentOrientations X t d owner z c k = L (ℓ (z k)) := by
      unfold parentOrientations
      rw [hi, List.map_nil]
      exact congrArg Prod.fst (item5CenteredChild_eq_of_wordSlots a d.mask _ k
        (funext fun f => Prod.ext (congrFun hlegs f) rfl))
    refine ⟨?_, by rw [hL]⟩
    have hbound := vacuumEmptyBirthChild_le_relativeMass P Q t d owner h c k hi z x u F κ τ b hb.le keep
      hζ hξ hmax
    have hg : g = sineBranchDegreeWeight b s n := by
      unfold g sineBranchDegreeWeight engineeringDimension
      rw [hi, List.length_nil]
      ring_nf
    have hrel :
        emptyBirthRelativeMass X H K (X.source t) (Y.source t) a d.mask k (c k) α
          (Prod.snd ∘ (z k).1.val) F κ τ keep =
        G (ℓ (z k)) (Prod.snd ∘ (z k).1.val) := by
      let β := extendChildLegs a k (ℓ (z k))
      let q (i : Fin n) := ((β ∘ (a.words k).get) i, (Prod.snd ∘ (z k).1.val) i)
      let f (J : Hist t) Γ := (Item5CenteredState.localState D).component J Γ [] (c k)
      have hc (J : Hist t) Γ :
          (item5CenteredChild a d.mask (f J Γ) k (item5CentresForChild a k α q)).2 =
          (item5CenteredChild a d.mask (f J Γ) k (item5CentresForChild a k β q)).2 := by
        apply congrArg Prod.snd
        apply item5CenteredChild_eq_of_wordSlots
        funext i
        apply Prod.ext
        · exact congrFun hlegs i
        · exact (item5CentresForChild_word a k α q i).trans
            (item5CentresForChild_word a k β q i).symm
      simp only [f, q, β] at hc
      unfold G emptyBirthRelativeMass
      dsimp only
      rw [hlegs, hc K (Y.source t), hc H (X.source t)]
    change _ ≤ ENNReal.ofReal g * G (ℓ (z k)) _
    rw [hg, ← hrel]
    exact hbound

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
