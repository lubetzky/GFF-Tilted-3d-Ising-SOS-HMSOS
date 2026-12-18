-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedRelativeEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedArityCount

/-! # The complete inherited branch at a fixed allocation and component tuple -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The original rooted columns for a fixed ordered allocation,
component tuple and marked child. The color, exterior permutation,
complete channel and relative placements are still free. -/
abbrev InheritedFixedAllocationColumn {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : (d : JetKernelOneStepColorDatum (r + 2)) → (i : Fin (r + 2)) →
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) :=
  Σ d : JetKernelOneStepColorDatum (r + 2), Σ π : Equiv.Perm (Fin d.external),
    Σ h : ChannelIx d.family,
    Σ z : ((i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family (pivot d) owner i),
    Σ x : {x : Fin (r + 2) → Pt // x (owner 0) = 0},
    (childFamily X Y j d ((rootedEquiv (u := 0) (pivot d)).symm
      (⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ : Item5BranchRootedLabel d.family m (pivot d)))).Ix

/-- Read the fixed-allocation column on the original Wick cutoff. -/
@[expose] noncomputable def InheritedFixedAllocationColumn.row {D : KernelChart} {r m : ℕ}
    {X Y : Item5PrimitivePrefix D} {j : ℕ}
    {pivot : (d : JetKernelOneStepColorDatum (r + 2)) → (i : Fin (r + 2)) →
      Fin (d.family.words i).length}
    {owner : Fin (m + 1) → Fin (r + 2)} {c : Fin (r + 2) → Item5InputComponent} {k : Fin (r + 2)}
    (F : Item5Cutoff) (κ τ b : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Pt) (p : InheritedFixedAllocationColumn X Y j pivot owner c k) : ENNReal :=
  let ⟨d, π, h, z, x, a⟩ := p
  let v : Item5BranchRootedLabel d.family m (pivot d) := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
    (D.item5PositiveAddressTransport.wick X Y j false m)
    F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s t u
    (originalColumn X Y j d ((rootedEquiv (u := 0) (pivot d)).symm v) a)

private theorem env_sigma_columns {P I : Type*} {J : I → Type*}
    (row : P → Sigma J → ENNReal) (cap : I → ENNReal)
    (h : ∀ i, Env (fun u j => row u ⟨i, j⟩) (cap i)) :
    Env row (∑' i, cap i) := by
  choose B hB hsum using h
  refine ⟨fun p => B p.1 p.2, fun u p => hB p.1 u p.2, ?_⟩
  exact (ENNReal.tsum_sigma' _).trans_le (ENNReal.tsum_le_tsum hsum)

/-- Reassemble the actual engineering factor with the field divisor
in the complete color count. Both primitive constants are read in the
old field units on the column side. -/
theorem inheritedFixedAllocation_colorFactor {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2))
    (e : SourceWord) (he : e.length = m + 1) (owner : Fin (m + 1) → Fin (r + 2))
    {b s c₁ cΓ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ) (hζ : ζ ≠ 0) :
    let a := d.family
    let n (i : Fin (r + 2)) := (a.words i).length
    let g i := b ^ n i / (n i).factorial *
      s ^ (-engineeringDimension (n i) (item5AllocationSlots owner i).length)
    let W : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let C := (d.external.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (b ^ d.external / d.external.factorial *
        (s / 2) ^ (-engineeringDimension d.external (m + 1))) * ‖W‖ₑ *
      ENNReal.ofReal ((cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1)) *
      ∏ i, (ENNReal.ofReal (g i))⁻¹
    C * (∏ i, ‖ζ⁻¹ ^ (n i / 2)‖ₑ) =
      ENNReal.ofReal (item5InheritedColorFactor (r := r + 1) d e
        (owner ∘ Fin.cast he) b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ) := by
  intro a n g W C
  have hord (i : Fin (r + 2)) :
      (item5AllocationSlots (owner ∘ Fin.cast he) i).length =
        (item5AllocationSlots owner i).length := by
    let E : {l : Fin e.length // (owner ∘ Fin.cast he) l = i} ≃
        {l : Fin (m + 1) // owner l = i} :=
      (finCongr he).subtypeEquivOfSubtype (p := fun t => owner t = i)
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (((item5AllocationSlotsEquiv (owner ∘ Fin.cast he) i).trans E).trans
        (item5AllocationSlotsEquiv owner i).symm)
  have hN : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hΓ' : ‖ζ‖ * (cΓ / ‖ζ‖) = cΓ := by field_simp
  have h₁' : ‖ζ‖ * (c₁ / ‖ζ‖) = c₁ := by field_simp
  have hg (i : Fin (r + 2)) : 0 < g i := by unfold g; positivity
  have hfac : 0 < (d.external.factorial : ℝ) := by positivity
  have hprod (f : Fin (r + 2) → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i, f i) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ => hf i).symm
  unfold C item5InheritedColorFactor
  simp only [he, hord, hΓ', h₁', ← ofReal_norm]
  rw [← ENNReal.ofReal_natCast d.external.factorial, ← ENNReal.ofReal_inv_of_pos hfac]
  simp_rw [← ENNReal.ofReal_inv_of_pos (hg _)]
  rw [hprod _ (fun i => inv_nonneg.mpr (hg i).le), hprod _ (fun _ => norm_nonneg _)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]

/-- Sum the whole original rooted column at a fixed allocation using
color-independent arrays of charged relative child slices. The tag
is supplied by one child in each product. -/
theorem inheritedFixedAllocation_env_of_childLabelSlices
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : (d : JetKernelOneStepColorDatum (r + 2)) → (i : Fin (r + 2)) →
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (A : Bool → (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hfinite : ∀ tag i, (∑' n, ∑ l, A tag i n l) < ⊤) :
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let ζ := 1 + KernelChart.z H
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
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
          let v : Item5BranchRootedLabel a m (pivot d) := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
          let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
          let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
            (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
            (fun t => (α t, 0))).1
          ((∀ t, c t ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner t).map (z t).2)) →
            Env (fun u p => e * rootedRequestMass X Y j d (pivot d) v F κ τ i (keep tag) u p) (U (z i))) ∧
            ENNReal.ofReal (L.elim 1 (fun _ => M * s)) * U (z i) ≤ U' (z i)) →
    Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := j)
      (pivot := pivot) (owner := owner) (c := c) (k := k) F κ τ b (keep false))
      (cap * ∏ i, total false i) ∧
    Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := j)
      (pivot := pivot) (owner := owner) (c := c) (k := k) F κ τ b (keep true))
      (cap * ∑ p, ∏ i, total (i == p) i) := by
  intro s H ζ keep labelMass total cap hζ hreserve hchildren
  let I := InheritedFixedAllocationColumn X Y j pivot owner c k
  let row tag : Pt → I → ENNReal := InheritedFixedAllocationColumn.row F κ τ b (keep tag)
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
    have hkeep₀ : keep false = (fun _ => True) := by funext ts; simp [keep]
    have hkeep₁ : keep true = (fun ts => ∃ v ∈ ts, v ∈ tags) := by funext ts; simp [keep]
    let x₀ : {x : Fin (r + 2) → Pt // x (owner 0) = 0} := ⟨fun _ => 0, rfl⟩
    have ht := originalColumn_inheritedRelative_env_of_childSlices X Y j d (pivot d) π owner h c k
      F tags hκ hτ hb hc₁ hcΓ.le hM hg 1 (U false) (U true) (V false) (V true)
      (fun z hz x i => by simpa only [hkeep₀] using (hU false i π h z x).1 hz)
      (fun z hz x i => by simpa only [hkeep₁, one_mul] using (hU true i π h z x).1 hz)
      (fun z i => (hU false i π h z x₀).2)
      (fun z i => (hU true i π h z x₀).2)
    obtain ⟨h₀, h₁⟩ := ht
    rw [one_mul] at h₁
    have hcoef : _ := inheritedFixedAllocation_colorFactor d word hw owner ζ hb hs hc₁ hcΓ.le hζ
    have ht' : infraredScale D.shell (j + 1) = s / 2 := infraredScale_succ D.shell j
    refine ⟨?_, ?_⟩
    · refine h₀.of_le (fun u p => ?_) ?_
      · rw [← hkeep₀]
        exact le_rfl
      · rw [ht']
        refine (mul_le_mul_right (Finset.prod_le_prod fun i _ => hV false i) _).trans_eq ?_
        rw [Finset.prod_mul_distrib, ← mul_assoc, hcoef]
    · refine h₁.of_le (fun u p => ?_) ?_
      · rw [← hkeep₁]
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

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
