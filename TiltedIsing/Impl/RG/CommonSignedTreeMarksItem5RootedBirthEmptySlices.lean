-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySibling
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSiblingSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFibreIdentity

/-! # Color slices of the untouched empty allocation at a positive birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Transfer the diagonal ordinary color estimate to the actual empty
sibling at a birth. Both its local part and its recursive slot use the
chronological side, and its displacement orientation depends only on
the label. -/
theorem emptyBirthSiblingLabelSlices_of_regularMass
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 2) → Item5InputComponent)
    (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let t := j + 1
    let s := infraredScale D.shell t
    let A := if i < k then Y else X
    let H : Hist t := fun u => X.history u.val
    let K : Hist t := fun u => A.history u.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let a := d.family
    let Z u := Item5ChildAllocation (L := JetLeg) a pivot owner u
    let n := (a.words i).length
    let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
    ζ ≠ 0 → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 → ‖ζ‖ ≤ 97 / 96 →
    Item5OrdinaryRow.mass (A.inheritedOrdinaryRegularRows A t F τ keep k i) κ b s s < ⊤ →
    ∃ U U' : Z i → ENNReal,
      (∑' z, U' z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
        (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
            emptyChildLabelMass A A j F κ τ b R keep k i (c i) (d.degree i) l else 0) ∧
      ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ u, Z u) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let α u := (jetKernelOneStepRelativeOccurrence a pivot (fun u => (z u).1) u).1
        let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
        let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
          (X.source t) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
          (fun u => (α u, 0))).1
        Env (fun u p => e * rootedRequestMass X Y t d pivot v F κ τ i keep u p) (U (z i)) ∧
          ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z i) ≤ U' (z i) := by
  intro t s A H K ζ ξ a Z n g hζ hξ hξmax hmax hregular
  have hTaylor (hD : D.loc = .taylor) :
      Item5OrdinaryRow.mass (fun v => A.inheritedTaylorChild A t F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    rw [A.inheritedTaylorChild_mass A t F κ b τ keep k i]
    refine ENNReal.add_lt_top.mpr ⟨hregular, ?_⟩
    split
    · have hnorm : ‖ξ‖ ≤ 2 := hξmax.trans (by norm_num)
      simpa only [ite_self] using
        (D.item5TaylorOldLocal_joined_le hD K κ b hnorm).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hξ' : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hξ)
  obtain ⟨U, V, hrow, hsum⟩ := rootedRequestMass_empty_env_and_colorSum_of_regularMass
    A A j rfl rfl d pivot owner k i hi c hc F κ τ b R hb hR keep hξ' hregular hTaylor
  refine ⟨U, V, hsum.trans ?_, ?_⟩
  · have hnorm := item5_birthSiblingNormalizer_enorm_le hξ hζ hmax (d.degree i + 2)
    have hn : n = d.degree i + 2 := d.length i
    have hprice : ‖ξ⁻¹ ^ (n / 2)‖ₑ ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
        ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) := by
      rw [hn]
      exact hnorm
    rw [← mul_assoc]
    exact mul_le_mul_left hprice _
  · intro π h z x α v e L
    let g' := sineBranchDegreeWeight b s n
    let e' := ENNReal.ofReal (g' * s ^ jetWordOrder (α ∘ (a.words i).get))
    have hg : g = g' := by
      unfold g g' sineBranchDegreeWeight engineeringDimension
      rw [hi, List.length_nil]
      ring_nf
    have he : e = e' := congrArg (fun q => ENNReal.ofReal (q * s ^ jetWordOrder (α ∘ (a.words i).get))) hg
    obtain ⟨hdiag, hprice⟩ := hrow π h z x
    let K₀ := (Item5CenteredState.localState D).component K (A.source t) [] (c i)
    let H₀ := (Item5CenteredState.localState D).component H
      (X.source t) ((item5AllocationSlots owner i).map (z i).2) (c i)
    have horient : H₀.slope.map Prod.fst = K₀.slope.map Prod.fst := by
      cases hkind : c i <;> simp only [H₀, K₀, hkind, Item5CenteredState.component, Option.map]
    have hL : L = (item5CenteredChild a d.mask K₀ i (fun u => (α u, 0))).1 :=
      item5_centeredChild_orientation_congr a d.mask H₀ K₀ i _ horient
    refine ⟨?_, ?_⟩
    · rw [he]
      refine ⟨fun p => e' * rootedRequestMass X Y t d pivot v F κ τ i keep 0 p, ?_, ?_⟩
      · intro u p
        exact (congrArg (e' * ·) (rootedRequestMass_emptyBirthSibling_eq_zeroAnchor X Y t
          d pivot v k i rfl hik hi F κ τ keep u p)).le
      · have heq := rootedRequestMass_birthSibling_tsum_eq_diagonal X Y t d pivot v k i
          rfl hik F κ τ keep 0
        rw [ENNReal.tsum_mul_left, heq, ← ENNReal.tsum_mul_left]
        exact hdiag.tsum_le 0
    · rw [hL]
      exact hprice

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
