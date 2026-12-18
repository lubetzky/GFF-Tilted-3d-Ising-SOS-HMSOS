-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceCutoff

import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # Ordinary covariance births at a complete ordered jet label -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private noncomputable def fixedLabelPlacementEquiv
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (pin : Fin n) (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (α : Fin (q + q + n) → JetLeg) :
    ((∀ i, {p : Fin (a.words i).length → Pt // p (pivot i) = 0}) ×
        {x : Fin (r + 1) → Pt // x root = 0}) ≃
      {z : Fin (q + q + n) → JetLeg × Pt //
        (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α} := by
  let A i := {p : Fin (a.words i).length → Pt // p (pivot i) = 0}
  let Y := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z ((a.words root).get (pivot root))).2 = 0}
  let E : Y × X ≃ Z := (jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm
  let forward (p : ∀ i, A i) : Y :=
    fun i => ⟨fun k => (α ((a.words i).get k), (p i).val k), (p i).property⟩
  let back (y : Y) (i : Fin (r + 1)) : A i :=
    ⟨Prod.snd ∘ (y i).val, (y i).property⟩
  have hlabel (p : ∀ i, A i) (x : X) : Prod.fst ∘ (E (forward p, x)).val = α := by
    funext u
    have hu := jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot (forward p) x u
    have hf := congrArg (fun v : JetLeg × Pt => v.1) hu
    change ((E (forward p, x)).val u).1 = _ at hf
    exact hf.trans (congrArg α (a.get_wordSlot u))
  refine
    { toFun := fun px => ⟨(E (forward px.1, px.2)).val,
        hp ▸ (E (forward px.1, px.2)).property, hlabel px.1 px.2⟩
      invFun := fun z => let u := E.symm ⟨z.val, hp.symm ▸ z.property.1⟩
        (back u.1, u.2)
      left_inv := ?_
      right_inv := ?_ }
  · intro px
    change (back (E.symm (E (forward px.1, px.2))).1,
      (E.symm (E (forward px.1, px.2))).2) = px
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (funext fun i => Subtype.ext rfl) rfl
  · intro z
    let z₀ : Z := ⟨z.val, hp.symm ▸ z.property.1⟩
    let u := E.symm z₀
    have he : E u = z₀ := E.apply_symm_apply z₀
    have hy : forward (back u.1) = u.1 := by
      funext i
      apply Subtype.ext
      funext k
      apply Prod.ext
      · have hs := jetKernelOneStepSpatialEquiv_symm_word a root pivot u.1 u.2 i k
        have hf := congrArg (fun v : JetLeg × Pt => v.1) hs
        change ((E u).val ((a.words i).get k)).1 = ((u.1 i).val k).1 at hf
        rw [he] at hf
        exact (congrFun z.property.2 ((a.words i).get k)).symm.trans hf
      · rfl
    apply Subtype.ext
    change (E (forward (back u.1), u.2)).val = z.val
    rw [hy]
    exact congrArg Subtype.val he

/-- Sum the actual covariance birth at one complete field label over
all pinned positions. The primitive factors are common to the label
and the independent position sums therefore factor into the actual
child slices. -/
theorem ordinaryBirthCovariance_label_tsum_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    {κ τ c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ + τ)
    (hP : D.item5ShellControl j (P.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUP : ‖1 + (P.history j).2‖ ≤ U) (hUQ : ‖1 + (Q.history j).2‖ ≤ U)
    (hact : ‖1 + (Q.history j).2‖ * d + ‖(Q.history j).2 - (P.history j).2‖ ≤ activity)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : ChannelIx a) (root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (pin : Fin n) (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (α : Fin (q + q + n) → JetLeg)
    (c : Fin (r + 1) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j [])
    (hj : j ≠ 0) (hr : 0 < r) (F : Item5Cutoff) (hκ₀ : 0 ≤ κ)
    (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive j
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let H : Hist j := fun i => old.history i.val
    let K : Hist j := fun i => new.history i.val
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let k := h.1.val.toList.length
    let I := Fin k ⊕ (Fin (q - k) × Fin (q - k))
    let Z := {z : Fin (q + q + n) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
    let Pinned i := {p : Fin (a.words i).length → Pt // p (pivot i) = 0}
    let L i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
      (old.source j) [] (c i)) i (fun i => (α i, 0))).1
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → select ts
    let w := Item5AddressFamily.allSegmentsWeight D τ
    (∑' z : Z, ∑ mark : I,
      let addr : Item5CenteredAddress a [] :=
        ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, fun i _ => c i, .inr mark⟩
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
      let p := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
      ENNReal.ofReal (t ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s p))) *
      (addr.addressChildren (D := D) H K (old.source j) (new.source j) mask
        (old.paired j).value (new.paired j).value l p
        (old.addressRemainder j) (new.addressRemainder j) (old.addressRemainderChange new j)
        ).cutoffMass F (w select)) ≤
      (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal (activity * ((r : ℝ) + (q - r : ℕ) ^ 2) *
          ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (q - r)) *
          (∏ i, (L i).elim 1 (fun _ => M * s)))) *
      ∑ k, ∏ i, ∑' p : Pinned i, new.ordinaryPinnedBranchInput new j F κ τ (keep k i)
        a mask c (i + 1) i α (fun v => (α ((a.words i).get v), p.val v)) := by
  intro old new H K s t k I Z Pinned L select keep w
  let X := {x : Fin (r + 1) → Pt // x root = 0}
  let y (p : ∀ i, Pinned i) : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot :=
    fun i => ⟨fun k => (α ((a.words i).get k), (p i).val k), (p i).property⟩
  let E := fixedLabelPlacementEquiv a root pivot pin hp α
  rw [← E.tsum_eq, ENNReal.tsum_prod']
  have hE (p : ∀ i, Pinned i) (x : X) :
      (E (p, x)).val =
        ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y p, x)).val := rfl
  dsimp only
  simp_rw [hE]
  let N := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
    ENNReal.ofReal (activity * ((r : ℝ) + ((q - r : ℕ) : ℝ) ^ 2) *
      ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (q - r)) *
      (∏ i, (L i).elim 1 (fun _ => M * s)))
  let B (v i : Fin (r + 1)) (p : Pinned i) :=
    new.ordinaryPinnedBranchInput new j F κ τ (keep v i) a mask c (i + 1) i α
      (fun u => (α ((a.words i).get u), p.val u))
  have hlabels (p : ∀ i, Pinned i) :
      (fun u => (jetKernelOneStepRelativeOccurrence a pivot (y p) u).1) = α := by
    funext u
    change α ((a.words (a.owner u)).get (a.wordSlot u)) = α u
    exact congrArg α (a.get_wordSlot u)
  have hrows := ENNReal.tsum_le_tsum (fun p : ∀ i, Pinned i => by
    have h := P.ordinaryBirthCovariance_cutoff_tsum_le_of_shell Q j hκ hP hQ hPQ hζP hζQ
      hd h₁ hΓ hM hU hUP hUQ hact a mask h root pivot (y p) c hc hj hr F hκ₀ tags tag
    dsimp only at h
    have he (u : Fin (q + q + n)) := congrFun (hlabels p) u
    simp only [he] at h
    exact h)
  refine hrows.trans_eq ?_
  change (∑' p : (∀ i, Pinned i), N * ∑ v, ∏ i, B v i (p i)) =
    N * ∑ v, ∏ i, ∑' p, B v i p
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact Finset.sum_congr rfl (fun v _ =>
    TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod (r + 1) Pinned (B v))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
