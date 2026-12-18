-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialBranchSpatial
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceColorFactor

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceColorMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceColor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChildSlices
import Mathlib.Tactic

/-! # Canonical color count for the ordinary initial covariance birth -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The initial endpoint's weighted incoming label slices at a common cutoff. -/
@[expose] noncomputable def initialBirthChildSlice {D : KernelChart}
    (Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (κ τ b : ℝ)
    (keep : List (Option ℕ) → Prop) (n : ℕ) (l : Fin (n + 2) → JetLeg) : ENNReal :=
  let s := infraredScale D.shell 0
  ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2)) *
    Item5OrdinaryRow.slice (fun u => (Y.addressRemainder 0 u.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)) κ s l

private theorem initialBirthChildSlice_sum {D : KernelChart}
    (Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (κ τ b : ℝ)
    (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell 0
    (∑' n, ∑ l, initialBirthChildSlice Y F κ τ b keep n l) =
      Item5OrdinaryRow.mass (fun u => (Y.addressRemainder 0 u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s := by
  intro s
  rw [Item5OrdinaryRow.mass_eq_tsum_slices]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [ite_true, zero_add, Nat.succ_ne_zero, ite_false]
  apply tsum_congr
  intro n
  let W := ENNReal.ofReal (b ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
    ((n + 2).factorial : ENNReal)⁻¹
  have hweight : ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2)) = W := by
    unfold sineBranchDegreeWeight W
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv]
  simp only [initialBirthChildSlice, hweight, s, tsum_fintype, Finset.mul_sum]
  rfl

private theorem initialCovariance_pinnedInput_sum {D : KernelChart}
    (Y : Item5PrimitivePrefix D) (hz : (Y.history 0).2 = 0)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i k : Fin (r + 1)) (hik : i ≠ k) {degree : ℕ} (hd : (a.words i).length = degree + 1)
    (pivot : Fin (a.words i).length) (α : Fin (q + q + n) → JetLeg)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell 0
    let l := α ∘ (a.words i).get
    let l' := l ∘ Fin.cast hd.symm
    (∑' p : {p : Fin (a.words i).length → Pt // p pivot = 0},
      Y.ordinaryPinnedBranchInput Y 0 F κ τ keep a mask (fun _ => .regular) k i α
        (fun v => (l v, p.val v))) =
      if mask i l then Item5OrdinaryRow.slice (fun u =>
        (Y.addressRemainder 0 u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ s l' else 0 := by
  intro s l l'
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let B (δ : ℕ) (leg : Fin δ → JetLeg) (x : Fin δ → Pt) :=
    (Y.addressRemainder 0 ⟨[], δ, leg, x⟩).cutoffMass F w
  let pivot' := Fin.cast hd pivot
  let e : {p : Fin (a.words i).length → Pt // p pivot = 0} ≃
      {p : Fin (degree + 1) → Pt // p pivot' = 0} :=
    { toFun := fun p => ⟨p.val ∘ Fin.cast hd.symm, by simpa [pivot'] using p.property⟩
      invFun := fun p => ⟨p.val ∘ Fin.cast hd, p.property⟩
      left_inv := fun p => Subtype.ext (by funext v; simp)
      right_inv := fun p => Subtype.ext (by funext v; simp) }
  let f (p : {p : Fin (degree + 1) → Pt // p pivot' = 0}) :=
    ENNReal.ofReal (s ^ jetWordOrder l' *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s p.val))) * B (degree + 1) l' p.val
  have hpoint (p : {p : Fin (a.words i).length → Pt // p pivot = 0}) :
      Y.ordinaryPinnedBranchInput Y 0 F κ τ keep a mask (fun _ => .regular) k i α
        (fun v => (l v, p.val v)) = if mask i l then f (e p) else 0 := by
    unfold Item5PrimitivePrefix.ordinaryPinnedBranchInput
    rw [Y.ordinaryInheritedChildMass_initial_diagonal_eq hz a mask k i hik]
    have hp (v) := item5CentresForChild_word a i α (fun v => (l v, p.val v)) v
    have hl : (fun v => (item5CentresForChild a i α
        (fun v => (l v, p.val v)) ((a.words i).get v)).1) = l := rfl
    simp only [hp, hl]
    by_cases hm : mask i l
    · simp only [hm, ite_true]
      have hcast (d d' : ℕ) (h : d = d') (leg : Fin d → JetLeg) (x : Fin d → Pt) :
          ENNReal.ofReal (s ^ jetWordOrder leg * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
            B d leg x =
          ENNReal.ofReal (s ^ jetWordOrder (leg ∘ Fin.cast h.symm) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (x ∘ Fin.cast h.symm)))) *
            B d' (leg ∘ Fin.cast h.symm) (x ∘ Fin.cast h.symm) := by
        subst d'
        rfl
      exact hcast _ _ hd l p.val
    · simp [hm]
  simp_rw [hpoint]
  by_cases hm : mask i l
  · simp only [hm, ite_true]
    rw [e.tsum_eq]
    let A (u : Item5OrdinaryRow) := (Y.addressRemainder 0 u.slot).cutoffMass F w
    have h := Y.addressRemainder_ordinary_pinned_slice 0 F τ keep κ s pivot' l' (fun _ => True)
    dsimp only at h
    simp only [and_true, ite_true] at h
    let π : {p : Fin (degree + 1) → Pt // p pivot' = 0} ↪
        {p : Fin (degree + 1) → JetLeg × Pt // (p pivot').2 = 0} :=
      ⟨fun p => ⟨fun v => (l' v, p.val v), p.property⟩,
        fun p q h => Subtype.ext (funext fun i => congrArg (fun z => (z.val i).2) h)⟩
    let R (y : {p : Fin (degree + 1) → JetLeg × Pt // (p pivot').2 = 0}) :=
      if (fun k => (y.val k).1) = l' then
        ENNReal.ofReal (s ^ jetWordOrder l' *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2)))) *
          B (degree + 1) l' (fun k => (y.val k).2) else 0
    have hπ (p) : R (π p) = f p := ite_eq_left rfl
    have hsupport : Function.support R ⊆ Set.range π := by
      intro y hy
      have he : (fun k => (y.val k).1) = l' := by
        by_contra he
        exact hy (ite_eq_right he)
      refine ⟨⟨fun i => (y.val i).2, y.property⟩, Subtype.ext (funext fun i => ?_)⟩
      exact Prod.ext (congrFun he i).symm rfl
    have hsum := π.injective.tsum_eq hsupport
    rw [← h]
    change (∑' p, f p) = ∑' y, R y
    simpa only [Function.comp_apply, hπ] using hsum
  · simp [hm]

private theorem initialCovariance_channelWeight_le
    {r : ℕ} (W : JetKernelOneStepColorDatum (r + 2)) (h₀ : ChannelIx W.family)
    {b s c₁ cΓ d : ℝ} (hb : 0 < b) (hs : 0 < s) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hd : 0 ≤ d) :
    let L : ℝ := 95 / 96
    let U : ℝ := 97 / 96
    let g i := sineBranchDegreeWeight b s (W.family.words i).length
    let weight := b ^ W.external / W.external.factorial * (s / 2) ^ ((W.external : ℝ) / 2 - 2)
    let N := ((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization W.family
    let price := d * (((r + 1 : ℕ) : ℝ) + (W.pairs - (r + 1) : ℕ) ^ 2)
    let G := (U * (c₁ / s)) ^ (r + 1) * (U * (cΓ * s)) ^ (W.pairs - (r + 1))
    let C := ‖N‖ * (price * G) * ∏ i, (g i)⁻¹
    let cap := sineBranchWeight W (1 / Real.sqrt (2 * L))
      (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)
    (∑ _ : ChannelIx W.family, ENNReal.ofReal weight * ENNReal.ofReal C) ≤
      ENNReal.ofReal (price * cap) := by
  intro L U g weight N price G C cap
  let I := ChannelIx W.family
  let f (i : Fin (r + 2)) := (W.family.words i).length
  let g' (i : Fin (r + 2)) := b ^ f i / ((f i).factorial : ℝ) *
    s ^ ((f i : ℝ) / 2 - 2)
  have hg (i : Fin (r + 2)) : g' i = g i := by unfold g' g f sineBranchDegreeWeight; ring
  have hprod : (∏ i, (g' i)⁻¹) = ∏ i, (g i)⁻¹ :=
    Finset.prod_congr rfl (fun i _ => congrArg Inv.inv (hg i))
  have hraw := item5_ordinaryCovariance_colorFactor_le W h₀ (L := L) (U := U) (activity := d)
    (1 : ℂ) hb hs h₁ hΓ (by norm_num [L]) (by norm_num [U]) (by norm_num [L]) hd
  have hreal : (∑ _ : I, weight * ‖N‖ * (price * G) * (∏ i, (g' i)⁻¹) *
      ∏ i : Fin (r + 2), ‖(1 : ℂ)⁻¹ ^ (f i / 2)‖) ≤ price * cap := by
    with_reducible exact hraw
  rw [hprod] at hreal
  simp only [inv_one, one_pow, norm_one, Finset.prod_const_one, mul_one, mul_assoc] at hreal
  exact sum_const_ofReal_mul_le (by unfold weight; positivity)
    (by unfold C g G U price sineBranchDegreeWeight; positivity)
    (by simpa only [C, mul_assoc] using hreal)

/-- The original initial covariance placements at a fixed color satisfy
the weighted branching count with the tag retained on a new-side child. -/
theorem ordinaryInitialBirthCovariance_color_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D)
    (hzP : (P.history 0).2 = 0) (hzQ : (Q.history 0).2 = 0)
    {κ τ b c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hP : D.item5ShellControl 0 (P.oldPair 0)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl 0 (Q.oldPair 0)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    {r : ℕ} (W : JetKernelOneStepColorDatum (r + 2))
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive 0
    let new := P.toPrimitive.replaceBefore Q.toPrimitive 1
    let H : Hist 0 := fun i => old.history i.val
    let K : Hist 0 := fun i => new.history i.val
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let n := W.external
    let q := W.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) W.nonconstant⟩
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → select ts
    (∑ h : ChannelIx W.family,
      ∑ mark : Fin h.1.val.toList.length ⊕
          (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)),
        ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
          let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
          let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
          let addr : Item5CenteredAddress W.family [] :=
            ⟨fun i => i.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, .inr mark⟩
          ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
            ENNReal.ofReal (t ^ jetWordOrder l *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
            (addr.addressChildren (D := D) H K (old.source 0) (new.source 0) W.mask
              (old.paired 0).value (new.paired 0).value l x (old.addressRemainder 0)
              (new.addressRemainder 0) (old.addressRemainderChange new 0)).cutoffMass F
                (Item5AddressFamily.allSegmentsWeight D τ select)) ≤
      if r + 1 ≤ q then ENNReal.ofReal
        (d * ((r + 1 + (q - (r + 1)) ^ 2 : ℕ) : ℝ) *
          sineBranchWeight W (1 / Real.sqrt (2 * (95 / 96 : ℝ)))
            (Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) *
          ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
            initialBirthChildSlice new F κ τ b (keep p i) (W.degree i) l else 0
      else 0 := by
  intro old new H K s t n q pin select keep
  let I := ChannelIx W.family
  by_cases hI : Nonempty I
  swap
  · let empty : IsEmpty I := not_nonempty_iff.mp hI
    exact le_trans (by change (∑ h : I, _) ≤ 0; simp) bot_le
  obtain ⟨h₀⟩ := hI
  have hq : r + 1 ≤ q := (renormalizedVertexBBF_residual_degree h₀.1.property h₀.2.val).2.1
  rw [ite_eq_left hq]
  let a := W.family
  let L : ℝ := 95 / 96
  let U : ℝ := 97 / 96
  let G := (U * (c₁ / s)) ^ (r + 1) * (U * (cΓ * s)) ^ (q - (r + 1))
  let G₀ := (c₁ / s) ^ (r + 1) * (cΓ * s) ^ (q - (r + 1))
  let price := d * (((r + 1 : ℕ) : ℝ) + (q - (r + 1) : ℕ) ^ 2)
  let N := ((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a
  let g i := sineBranchDegreeWeight b s (a.words i).length
  let C := ‖N‖ * (price * G) * ∏ i, (g i)⁻¹
  let E i := Equiv.arrowCongr (finCongr (W.length i)) (Equiv.refl JetLeg)
  let B (p i : Fin (r + 2)) (l : Fin (a.words i).length → JetLeg) :=
    if jetKernelOneStepWordColorMask (W.color i) (E i l) then
      initialBirthChildSlice new F κ τ b (keep p i) (W.degree i) (E i l) else 0
  let D₀ := ∑ p, ∏ i, ∑ l, B p i l
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let row (h : I) (mark : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))) (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let addr : Item5CenteredAddress a [] :=
      ⟨fun i => i.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, .inr mark⟩
    ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (addr.addressChildren (D := D) H K (old.source 0) (new.source 0) W.mask
        (old.paired 0).value (new.paired 0).value l x (old.addressRemainder 0)
        (new.addressRemainder 0) (old.addressRemainderChange new 0)).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ select)
  let R (h : I) (z : Z) := ∑ mark, row h mark z
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell 0
  have hg i : 0 < g i := by unfold g sineBranchDegreeWeight; positivity
  have hprice : 0 ≤ price := by unfold price; positivity
  have hG : 0 ≤ G := by unfold G U; positivity
  have hG₀ : G₀ ≤ G := by
    unfold G₀ G
    have hU : 1 ≤ U := by norm_num [U]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hU) _)
      (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hU) _)
      (by positivity) (by unfold U; positivity)
  have hnew : (new.history 0).2 = 0 := hzQ
  obtain ⟨root, pivot, hp⟩ := W.retained_pivot_exists pin
  have hsib (i : Fin (r + 2)) : i ≠ i + 1 := by
    intro he
    have hn : (1 : Fin (r + 2)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
      omega
    exact hn (add_left_cancel ((add_zero i).trans he)).symm
  have hlabels (h : I) : (∑' z : Z, R h z) ≤ ENNReal.ofReal C * D₀ := by
    let Label := Fin (q + q + n) → JetLeg
    let pos (α : Label) := {z : Z // Prod.fst ∘ z.val = α}
    rw [← ENNReal.tsum_fiberwise (R h) (fun z => Prod.fst ∘ z.val), tsum_fintype]
    have hα (α : Label) :
        (∑' z : pos α, R h z.val) ≤ ENNReal.ofReal C *
          ∑ p, ∏ i, B p i (α ∘ (a.words i).get) := by
      let Zα := {z : Fin (q + q + n) → JetLeg × Pt //
        (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
      let e : pos α ≃ Zα :=
        { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
          invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let input p i := ∑' x : {x : Fin (a.words i).length → Pt // x (pivot i) = 0},
        new.ordinaryPinnedBranchInput new 0 F κ τ (keep p i) a W.mask
          (fun _ => .regular) (i + 1) i α (fun v => (α ((a.words i).get v), x.val v))
      have hplacements := P.ordinaryInitialBirthCovariance_label_tsum_le_of_shell Q hzP hzQ (add_nonneg hκ hτ)
        hP hQ hPQ hd h₁ hΓ.le hM a W.mask h root pivot pin hp α (Nat.succ_pos r) F hκ tags tag
      rw [← e.symm.tsum_eq (fun z => R h z.val)]
      have hplaced : (∑' z : Zα, R h (e.symm z).val) ≤
          (‖N‖ₑ * ENNReal.ofReal (price * G₀)) * ∑ p, ∏ i, input p i := by
        change (∑' z : Zα, R h (e.symm z).val) ≤ _ at hplacements
        refine hplacements.trans_eq ?_
        dsimp only
        rfl
      have hFactor : (‖N‖ₑ * ENNReal.ofReal (price * G₀)) * (∑ p, ∏ i, input p i) ≤
          (‖N‖ₑ * ENNReal.ofReal (price * G)) * ∑ p, ∏ i, input p i :=
        mul_le_mul' (mul_le_mul' le_rfl
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG₀ hprice))) le_rfl
      refine hplaced.trans (hFactor.trans ?_)
      have hchild p i :
          ENNReal.ofReal (g i) * (ENNReal.ofReal 1 * input p i) ≤
            ENNReal.ofReal 1 * B p i (α ∘ (a.words i).get) := by
        let l := α ∘ (a.words i).get
        let l' := E i l
        let A (u : Item5OrdinaryRow) := (new.addressRemainder 0 u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep p i))
        have he : input p i = if W.mask i l then Item5OrdinaryRow.slice A κ s l' else 0 :=
          initialCovariance_pinnedInput_sum new hnew a W.mask i (i + 1) (hsib i)
            (W.length i) (pivot i) α F κ τ (keep p i)
        have hm : W.mask i l ↔ jetKernelOneStepWordColorMask (W.color i) l' := by
          unfold JetKernelOneStepColorDatum.mask jetKernelOneStepWordColorMask
          constructor
          · intro h u
            simpa [l', E] using h (Fin.cast (W.length i).symm u)
          · intro h u
            simpa [l', E] using h (Fin.cast (W.length i) u)
        have hg' : g i = sineBranchDegreeWeight b s (W.degree i + 2) :=
          congrArg (sineBranchDegreeWeight b s) (W.length i)
        rw [he, hg', ENNReal.ofReal_one, one_mul, one_mul]
        change _ ≤ if jetKernelOneStepWordColorMask (W.color i) l' then
          initialBirthChildSlice new F κ τ b (keep p i) (W.degree i) l' else 0
        by_cases hmask : W.mask i l
        · rw [ite_eq_left hmask, ite_eq_left (hm.mp hmask)]
          exact le_rfl
        · rw [ite_eq_right hmask, ite_eq_right (mt hm.mpr hmask), mul_zero]
      simpa only [one_mul, mul_one, Finset.prod_const_one] using
        (weighted_label_product_le N (price * G) g (fun _ => 1) (fun _ => 1) input
          (fun p i => B p i (α ∘ (a.words i).get)) (mul_nonneg hprice hG) hg
          (fun _ => zero_le_one) (fun _ => zero_le_one) hchild)
    refine (Finset.sum_le_sum fun α _ => hα α).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    exact wickCompleteLabels_sum_product a (B p)
  let weight := b ^ n / n.factorial * (s / 2) ^ ((n : ℝ) / 2 - 2)
  have hweight : ENNReal.ofReal weight =
      ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ := by
    unfold weight
    rw [show b ^ n / (n.factorial : ℝ) * (s / 2) ^ ((n : ℝ) / 2 - 2) =
        (b ^ n * t ^ ((n : ℝ) / 2 - 2)) / n.factorial by rw [ht]; ring,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv]
  let cap := sineBranchWeight W (1 / Real.sqrt (2 * L))
    (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)
  have hsum : (∑ _ : I, ENNReal.ofReal weight * ENNReal.ofReal C) ≤ ENNReal.ofReal (price * cap) :=
    initialCovariance_channelWeight_le W h₀ hb hs h₁ hΓ hd
  have hout := weighted_color_sum_le_of_channelBounds R hlabels hsum
  have hrow : (∑ h : I, ∑ mark, ∑' z : Z, ENNReal.ofReal weight * row h mark z) =
      ∑ h : I, ∑' z : Z, ENNReal.ofReal weight * R h z := by
    apply Finset.sum_congr rfl
    intro h _
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    simp only [R, Finset.mul_sum]
  have hD : D₀ = ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
      initialBirthChildSlice new F κ τ b (keep p i) (W.degree i) l else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.prod_congr rfl
    intro i _
    exact (E i).sum_comp (fun l =>
      if jetKernelOneStepWordColorMask (W.color i) l then
        initialBirthChildSlice new F κ τ b (keep p i) (W.degree i) l else 0)
  have hprice' : price = d * ((r + 1 + (q - (r + 1)) ^ 2 : ℕ) : ℝ) := by
    unfold price
    push_cast
    rfl
  rw [← hrow, hD, hprice', hweight] at hout
  simpa only [row, mul_assoc] using hout

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
