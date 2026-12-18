-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceCoefficient

/-! # Complete color envelopes from the charged covariance child slices -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The original covariance occurrence at fixed ordered allocation,
color and component tuple, summed over complete exterior permutations,
histories and the relative requests with their recursive occurrences. -/
abbrev CovarianceColorColumn {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length) (owner : Fin (m + 1) → Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) :=
  Σ π : Equiv.Perm (Fin d.external), Σ h : ChannelIx d.family,
    Σ z : (∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i),
      CovariancePlacementColumn X Y j d pivot π owner h c z

/-- The sliced column uses the original row and its common cutoff. -/
@[expose] noncomputable def CovarianceColorColumn.row {D : KernelChart} {r m : ℕ}
    {X Y : Item5PrimitivePrefix D} {j : ℕ} {d : JetKernelOneStepColorDatum (r + 2)}
    {pivot : ∀ i, Fin (d.family.words i).length} {owner : Fin (m + 1) → Fin (r + 2)}
    {c : Fin (r + 2) → Item5InputComponent}
    (F : Item5Cutoff) (κ τ b : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Pt) (p : CovarianceColorColumn X Y j d pivot owner c) : ENNReal :=
  let ⟨π, h, z, x, mark, a⟩ := p
  let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
  item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
    (D.item5PositiveAddressTransport.wick X Y j false m)
    F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b
    (infraredScale D.shell j) (infraredScale D.shell (j + 1)) u
    (originalColumn X Y j d ((rootedEquiv (u := 0) pivot).symm v) a)

private theorem covarianceEnv_sigma {P I : Type*} {J : I → Type*}
    (row : P → Sigma J → ENNReal) (cap : I → ENNReal)
    (h : ∀ i, Env (fun u j => row u ⟨i, j⟩) (cap i)) :
    Env row (∑' i, cap i) := by
  choose B hB hsum using h
  exact ⟨fun p => B p.1 p.2, fun u p => hB p.1 u p.2,
    (ENNReal.tsum_sigma' _).trans_le (ENNReal.tsum_le_tsum hsum)⟩

private theorem covarianceEnv_sigma₂ {P I J : Type*} [Fintype I] [Fintype J]
    {K : I → J → Type*}
    (row : P → (Σ i, Σ j, K i j) → ENNReal) (C p cap : ENNReal)
    (h : ∀ i j, Env (fun u k => row u ⟨i, j, k⟩) (C * p))
    (hcap : (∑ _ : I, ∑ _ : J, C) ≤ cap) :
    Env row (cap * p) := by
  refine (covarianceEnv_sigma row _ fun i =>
    covarianceEnv_sigma _ _ fun j => h i j).of_le (fun _ _ => le_rfl) ?_
  simp only [tsum_fintype]
  calc
    _ = (∑ _ : I, ∑ _ : J, C) * p := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_left hcap p

/-- Sum the exterior permutations and histories at the actual color,
keeping the ordered allocation and the tag provider in the cap. -/
theorem covarianceColor_env_of_labelSlices {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (word : SourceWord) (hw : word.length = m + 1) (owner : Fin (m + 1) → Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M Uratio relativeChange activity L : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M relativeChange)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ relativeChange) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hUratio : 1 ≤ Uratio)
    (hUX : ‖1 + (X.history j).2‖ ≤ Uratio) (hUY : ‖1 + (Y.history j).2‖ ≤ Uratio)
    (hact : ‖1 + (Y.history j).2‖ * relativeChange + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (hL : 0 < L) (hLζ : L ≤ ‖1 + (Y.history j).2‖)
    (B : Bool → (i : Fin (r + 2)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let s := infraredScale D.shell j
    let ζ := 1 + (Y.history j).2
    let H : Hist j := fun i => Y.history i.val
    let Z i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let mass (tag : Bool) i :=
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B tag i (d.degree i) l else 0
    let alloc := ((2 : ℝ) ^ word.length)⁻¹ *
      ((word.length.factorial : ℝ)⁻¹ *
        ∏ i, ((subword word (owner ∘ Fin.cast hw) i).length.factorial : ℝ))
    let coeff := if r + 1 ≤ d.pairs then
      ENNReal.ofReal activity * (ENNReal.ofReal alloc * ENNReal.ofReal
        (((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight d
          (1 / Real.sqrt (2 * L)) (Real.sqrt (Uratio / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ))) else 0
    (∀ (tag : Bool) i,
      let n := (d.family.words i).length
      let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
      ∃ U V : Z i → ENNReal,
        (∑' z, V z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * mass tag i ∧
        ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
          (z : ∀ k, Z k) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
          (mark : Fin h.1.val.toList.length ⊕
            (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
          let α k := (jetKernelOneStepRelativeOccurrence d.family pivot (fun k => (z k).1) k).1
          let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
          let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (d.family.words i).get))
          let L := (item5CenteredChild d.family d.mask ((Item5CenteredState.localState D).component H
            (Y.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
            (fun k => (α k, 0))).1
          ((∀ k, c k ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner k).map (z k).2)) →
            Env (fun u p => e * rootedRequestMass old new j d pivot v F κ τ i (keep tag) u p) (U (z i))) ∧
          ENNReal.ofReal (L.elim 1 (fun _ => M * s)) * U (z i) ≤ V (z i)) →
    let row (tag : Bool) := CovarianceColorColumn.row (X := old) (Y := new) (j := j) (d := d)
      (pivot := pivot) (owner := owner) (c := c) F κ τ b (keep tag)
    Env (row false) (coeff * ∏ i, mass false i) ∧
    Env (row true) (coeff * ∑ p, ∏ i, mass (i == p) i) := by
  intro old new s ζ H Z keep mass alloc coeff hchild row
  choose U V hV hU using hchild
  let t := infraredScale D.shell (j + 1)
  let N := ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ
  let C := covarianceColumnCoefficient d owner b s t c₁ cΓ Uratio activity
  let P (f : Fin (r + 2) → Bool) := ∏ i, mass (f i) i
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hact₀ : 0 ≤ activity :=
    (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hkeep₀ : keep false = (fun _ => True) := by funext ts; simp [keep]
  have hkeep₁ : keep true = (fun ts => ∃ v ∈ ts, v ∈ tags) := by funext ts; simp [keep]
  have hrows (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family) :
      Env (fun u p => row false u ⟨π, h, p⟩) (C * N * P (fun _ => false)) ∧
      Env (fun u p => row true u ⟨π, h, p⟩) (C * N * ∑ k, P (fun i => i == k)) := by
    have haxes (z : ∀ i, Z i) (i : Fin (r + 2)) :
        let α k := (jetKernelOneStepRelativeOccurrence d.family pivot (fun k => (z k).1) k).1
        let w := (item5AllocationSlots owner i).map (z i).2
        (item5CenteredChild d.family d.mask ((Item5CenteredState.localState D).component
            (fun k : Fin (j + 1) => X.history k.val) (X.source j) w (c i)) i (fun k => (α k, 0))).1 =
          (item5CenteredChild d.family d.mask ((Item5CenteredState.localState D).component
            H (Y.source j) w (c i)) i (fun k => (α k, 0))).1 := by
      intro α w
      exact item5_centeredChild_orientation_congr _ _ _ _ i _
        (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
    let x₀ : {x : Fin (r + 2) → Pt // x (owner 0) = 0} := ⟨fun _ => 0, rfl⟩
    let mark₀ : Fin h.1.val.toList.length ⊕
        (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)) :=
      .inl ⟨0, by
        have htree := renormalizedVertexBBF_residual_degree h.1.property h.2.val
        omega⟩
    have charge {u v x y : ENNReal} (he : u = v) (hp : v * x ≤ y) : u * x ≤ y :=
      he.symm ▸ hp
    have hcharge z i := congrArg (fun L : Option (WickSineLeaf d.family i) =>
      ENNReal.ofReal (L.elim 1 (fun _ => M * s))) (haxes z i)
    obtain ⟨h₀, h₁⟩ := originalColumn_covarianceRelative_env_of_childSlices X Y j d pivot π owner h c
      F tags hκ hτ hb hX hY hXY hζX hζY hd hc₁ hcΓ.le hM hUratio hUX hUY hact 1
      (U false) (U true) (V false) (V true)
      (fun z hz x k i => by simpa only [hkeep₀] using (hU false i π h z x k).1 hz)
      (fun z hz x k i => by simpa only [hkeep₁, one_mul] using (hU true i π h z x k).1 hz)
      (fun z i => by with_reducible exact charge (hcharge z i) (hU false i π h z x₀ mark₀).2)
      (fun z i => by with_reducible exact charge (hcharge z i) (hU true i π h z x₀ mark₀).2)
    rw [one_mul] at h₁
    refine ⟨h₀.of_le (fun u p => ?_) ?_, h₁.of_le (fun u p => ?_) ?_⟩
    · rw [← hkeep₀]
      exact le_rfl
    · refine (mul_le_mul_right (Finset.prod_le_prod fun i _ => hV false i) C).trans_eq ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc]
    · rw [← hkeep₁]
      exact le_rfl
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hprod :
          (∏ i, ∑' z, if i = k then V true i z else V false i z) ≤
            ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ * mass (i == k) i := by
        apply Finset.prod_le_prod
        intro i _
        by_cases hi : i = k
        · subst i
          simpa using hV true k
        · have he : (i == k) = false := beq_eq_false_iff_ne.mpr hi
          simpa only [hi, ite_false, he] using hV false i
      exact (mul_le_mul_right hprod C).trans_eq (by rw [Finset.prod_mul_distrib, ← mul_assoc])
  have hcoeff : (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family, C * N) ≤ coeff := by
    by_cases he : Nonempty (ChannelIx d.family)
    · obtain ⟨h⟩ := he
      have ht : t = s / 2 := infraredScale_succ D.shell j
      have hp : r + 1 ≤ d.pairs :=
        (renormalizedVertexBBF_residual_degree h.1.property h.2.val).2.1
      rw [show coeff = _ from ite_eq_left hp]
      simpa only [C, ht] using covarianceColumnCoefficient_sum_le d h word hw owner ζ
        hb hs hc₁ hcΓ hL (zero_le_one.trans hUratio) hLζ hact₀
    · let emptyChannel : IsEmpty (ChannelIx d.family) := not_nonempty_iff.mp he
      simp
  exact ⟨covarianceEnv_sigma₂ (row false) (C * N) (P (fun _ => false)) coeff
      (fun π h => (hrows π h).1) hcoeff,
    covarianceEnv_sigma₂ (row true) (C * N) (∑ k, P (fun i => i == k)) coeff
      (fun π h => (hrows π h).2) hcoeff⟩

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
