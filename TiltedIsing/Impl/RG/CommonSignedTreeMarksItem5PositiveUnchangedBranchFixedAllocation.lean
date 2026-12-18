-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRelativeEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchGrouped

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFixedAllocation

/-! # The complete untouched branch at a fixed allocation and component tuple -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (inheritedFixedAllocation_colorFactor env_sigma_columns)

/-- The actual untouched row in one allocation and component tuple. -/
@[expose] noncomputable def fixedAllocationRow
    {D : KernelChart} {r m : ℕ} {X : Item5PrimitivePrefix D} {j : ℕ}
    {pivot : ∀ d : JetKernelOneStepColorDatum (r + 2), ∀ i, Fin (d.family.words i).length}
    {owner : Fin (m + 1) → Fin (r + 2)} {c : Fin (r + 2) → Item5InputComponent}
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (u : Pt) (p : Item5UntouchedRootedColumn.FixedAllocationColumn X j pivot owner c) :
    ENNReal :=
  let ⟨d, π, h, z, x, a⟩ := p
  let v : Item5UntouchedRootedLabel d.family m (pivot d) := ⟨π, owner, h, c, z, x⟩
  let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) (pivot d)).symm v
  item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
    (X.unchangedWickTransport j m) F w κ b (infraredScale D.shell j)
    (infraredScale D.shell (j + 1)) u (p₀.originalColumn X j d a)

/-- Sum the whole original rooted column at a fixed allocation using
color-independent arrays of charged relative child slices. The tag
is supplied by one child in each product. -/
theorem untouchedFixedAllocation_env_of_childLabelSlices
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1)
    (Pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (A : Bool → (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hfinite : ∀ tag i, (∑' n, ∑ l, A tag i n l) < ⊤) :
    let pivot := Pivot r
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let ζ := 1 + KernelChart.z H
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    let labelMass tag (d : JetKernelOneStepColorDatum (r + 2)) i :=
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A tag i (d.degree i) l else 0
    let total tag i := ∑' n, ∑ l, A tag i n l
    let cap := ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (c₁ / cΓ) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
    ζ ≠ 0 →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    (∀ (d : JetKernelOneStepColorDatum (r + 2)) (tag : Bool) i,
      let a := d.family
      let Z t := Item5ChildAllocation (L := JetLeg) a (pivot d) owner t
      let n := (a.words i).length
      let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
      ∃ U U' : Z i → ENNReal,
        (∑' z, U' z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * labelMass tag d i ∧
        ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
          (z : ∀ t, Z t)
          (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
          let α t := (jetKernelOneStepRelativeOccurrence a (pivot d) (fun t => (z t).1) t).1
          let v : Item5UntouchedRootedLabel a m (pivot d) := ⟨π, owner, h, c, z, x⟩
          let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
          let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
            (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
            (fun t => (α t, 0))).1
          ((∀ t, c t ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner t).map (z t).2)) →
            Env (fun u p => e * rootedRequestMass X j d (pivot d) v F κ τ i (keep tag) u p) (U (z i))) ∧
            ENNReal.ofReal (L.elim 1 (fun _ => M * s)) * U (z i) ≤ U' (z i)) →
    let row tag := fixedAllocationRow (X := X) (j := j) (pivot := pivot) (owner := owner) (c := c)
      F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b
    Env (row false) (cap * ∏ i, total false i) ∧
    Env (row true) (cap * ∑ p, ∏ i, total (i == p) i) := by
  intro pivot s H ζ keep labelMass total cap hζ hreserve hchildren row
  let coef (d : JetKernelOneStepColorDatum (r + 2)) :=
    ENNReal.ofReal (item5InheritedColorFactor (r := r + 1) d word (owner ∘ Fin.cast hw)
      b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ)
  let prod (f : Fin (r + 2) → Bool) d := ∏ i, labelMass (f i) d i
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hcolors (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
      (h : ChannelIx d.family) :
      Env (fun u p => row false u ⟨d, π, h, p⟩) (coef d * prod (fun _ => false) d) ∧
      Env (fun u p => row true u ⟨d, π, h, p⟩)
        (∑ p, coef d * prod (fun i => i == p) d) := by
    choose U V hV hU using hchildren d
    let x₀ : {x : Fin (r + 2) → Pt // x (owner 0) = 0} := ⟨fun _ => 0, rfl⟩
    have ht := originalColumn_untouchedRelative_env_of_childSlices X j d (pivot d) π owner h c
      F tags hκ hτ hb hc₁ hcΓ.le hM hg 1 (U false) (U true) (V false) (V true)
      (fun z hz x i => (hU false i π h z x).1 hz)
      (fun z hz x i => by rw [one_mul]; exact (hU true i π h z x).1 hz)
      (fun z i => (hU false i π h z x₀).2)
      (fun z i => (hU true i π h z x₀).2)
    obtain ⟨h₀, h₁⟩ := ht
    rw [one_mul] at h₁
    have hcoef : _ := inheritedFixedAllocation_colorFactor d word hw owner ζ hb hs hc₁ hcΓ.le hζ
    have ht' : infraredScale D.shell (j + 1) = s / 2 := infraredScale_succ D.shell j
    refine ⟨?_, ?_⟩
    · refine h₀.of_le (fun u p => ?_) ?_
      · rcases p with ⟨z, x, a⟩
        exact le_rfl
      · rw [ht']
        refine (mul_le_mul_right (Finset.prod_le_prod fun i _ => hV false i) _).trans_eq ?_
        rw [Finset.prod_mul_distrib, ← mul_assoc, hcoef]
    · refine h₁.of_le (fun u p => ?_) ?_
      · rcases p with ⟨z, x, a⟩
        exact le_rfl
      · rw [ht', Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p _
        have hprod :
            (∏ i, ∑' w, if i = p then V true i w else V false i w) ≤
              ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ * labelMass (i == p) d i := by
          apply Finset.prod_le_prod
          intro i _
          by_cases hi : i = p
          · subst i
            simpa using hV true p
          · have he : (i == p) = false := beq_eq_false_iff_ne.mpr hi
            simpa only [hi, ite_false, he] using hV false i
        refine (mul_le_mul_right hprod _).trans_eq ?_
        rw [Finset.prod_mul_distrib, ← mul_assoc, hcoef]
  let pref d := ∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family, coef d
  have hcount (f : Fin (r + 2) → Bool) :
      (∑' d, pref d * prod f d) ≤ cap * ∏ i, total (f i) i := by
    have hratio : (c₁ / ‖ζ‖) / (cΓ / ‖ζ‖) = c₁ / cΓ := by field_simp [hn.ne', hcΓ.ne']
    have hcount := item5_rootedInherited_arity_le_of_labelMass (r := r + 1) (by omega) word
      (owner ∘ Fin.cast hw) ζ hb hs (div_nonneg hc₁ hn.le) (div_pos hcΓ hn) hζ hreserve
      (fun i => A (f i) i) (fun i => hfinite (f i) i)
    rw [hratio, ← mul_assoc] at hcount
    exact hcount
  constructor
  · have henv := env_sigma_columns (row false) _ fun d =>
      env_sigma_columns _ _ fun π => env_sigma_columns _ _ fun h => (hcolors d π h).1
    refine henv.of_le (fun _ _ => le_rfl) ?_
    simp only [tsum_fintype, ← Finset.sum_mul]
    exact hcount _
  · have henv := env_sigma_columns (row true) _ fun d =>
      env_sigma_columns _ _ fun π => env_sigma_columns _ _ fun h => (hcolors d π h).2
    refine henv.of_le (fun _ _ => le_rfl) ?_
    simp only [tsum_fintype]
    rw [Finset.mul_sum]
    calc
      _ = ∑' d, ∑ p, pref d * prod (fun i => i == p) d := by
        apply tsum_congr
        intro d
        calc
          _ = ∑ _ : Equiv.Perm (Fin d.external),
              ∑ p : Fin (r + 2), ∑ _ : ChannelIx d.family, coef d * prod (fun i => i == p) d :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p _
            unfold pref
            simp only [Finset.sum_mul]
      _ ≤ _ := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_le_sum fun p _ => hcount _

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
