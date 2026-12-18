-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointWickProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedCenters

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceLabels
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import TiltedIsing.Impl.Tetris.CompatibleFamily
import Mathlib.Tactic

/-! # The pinned complete-label sum of an ordinary endpoint switch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The unrestricted product is used once. In the tagged product the
tag location ranges over the siblings of the changed endpoint. -/
@[expose] def ordinaryEndpointTagChoices {r : ℕ} (k : Fin r) (tag : Bool) : Finset (Fin r) :=
  if tag then Finset.univ.erase k else {k}

/-- The weighted mass of one original child, pinned at its own Wick pivot. -/
@[expose] noncomputable def ordinaryEndpointPinnedInput {D : KernelChart} {r n : ℕ}
    (X Y : Item5PrimitivePrefix D) (k i : Fin r) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop) (mask : (Fin n → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) : ENNReal :=
  if mask l then ENNReal.ofReal ((infraredScale D.shell 0) ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites (infraredScale D.shell 0) x))) *
      ordinaryEndpointChildMass X Y k i F τ keep l x else 0

/-- At a fixed complete label the original marked row is bounded by
the product of the independently pinned endpoint masses, with a single
integration of the complete signed Wick factor. -/
theorem ordinaryEndpoint_label_tsum_le_of_shell
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n : ℕ}
    (hh : X.history 0 = Y.history 0) (hzero : (X.history 0).2 = 0)
    (hpair : X.paired 0 = Y.paired 0)
    {κ τ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (h₁ : 0 ≤ c₁)
    (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (pin : Fin n) (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (α : Fin (q + q + n) → JetLeg)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) :
    let H : Hist 0 := fun i => X.history i.val
    let K : Hist 0 := fun i => Y.history i.val
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let c := fun _ : Fin (r + 1) => Item5InputComponent.regular
    let Z := {z : Fin (q + q + n) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
    let Pinned i := {p : Fin (a.words i).length → Pt // p (pivot i) = 0}
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → select ts
    let choices := ordinaryEndpointTagChoices k tag
    let B (p i : Fin (r + 1)) (x : Pinned i) :=
      ordinaryEndpointPinnedInput X Y k i F κ τ (keep p i) (mask i)
        (α ∘ (a.words i).get) x.val
    (∑' z : Z,
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z.val
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
      let v := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
        (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) mask
          (X.paired 0).value (X.paired 0).value l v (X.addressRemainder 0)
          (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ select)) ≤
      (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r)) *
        ∑ p ∈ choices, ∏ i, ∑' x : Pinned i, B p i x := by
  intro H K s t c Z Pinned select keep choices B
  let e := jetWordOrder (α ∘ Fin.natAdd (q + q))
  let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
    jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  let J := t ^ e / s ^ (f + e)
  let G := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
  let N := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ
  let R := {x : Fin (r + 1) → Pt // x root = 0}
  let y (p : ∀ i, Pinned i) : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot :=
    fun i => ⟨fun u => (α ((a.words i).get u), (p i).val u), (p i).property⟩
  let E := Item5PrescribedExpansion.fixedLabelPlacementEquiv a root pivot pin hp α
  let z (p : ∀ i, Pinned i) (x : R) := (E (p, x)).val
  let A (z : Fin (q + q + n) → JetLeg × Pt) :=
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) mask
      (X.paired 0).value (X.paired 0).value l v (X.addressRemainder 0)
      (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ select)
  let W (z : Fin (q + q + n) → JetLeg × Pt) :=
    ENNReal.ofReal (t ^ jetWordOrder (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z ∘ Fin.natAdd (q + q)))))
  let C (z : Fin (q + q + n) → JetLeg × Pt) :=
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    ‖addr.wickFactor (D := D) H K (X.source 0) (Y.source 0) mask
      (X.paired 0).value (X.paired 0).value l v‖ₑ *
      ∏ i, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) i).1 (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
  have hz (p : ∀ i, Pinned i) (x : R) :
      z p x = ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y p, x)).val :=
    rfl
  have hlabels (p : ∀ i, Pinned i) (u : Fin (q + q + n)) :
      (jetKernelOneStepRelativeOccurrence a pivot (y p) u).1 = α u := by
    change α ((a.words (a.owner u)).get (a.wordSlot u)) = α u
    exact congrArg α (a.get_wordSlot u)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell 0
  have ht₀ : 0 ≤ t := by rw [ht]; positivity
  have ht₁ : t ≤ s := by rw [ht]; linarith
  have hJ : 0 ≤ J := by unfold J; positivity
  have hG : 0 ≤ G := by
    unfold G
    positivity
  have hsum (p : ∀ i, Pinned i) :
      (∑' x : R, W (z p x) * A (z p x)) ≤
        (N * ENNReal.ofReal G) * ∑ v ∈ choices, ∏ i, B v i (p i) := by
    let V := ∑ v ∈ choices, ∏ i, B v i (p i)
    have hpnt (x : R) : W (z p x) * A (z p x) ≤ ENNReal.ofReal J * (C (z p x) * V) := by
      let Z₀ := z p x
      let l := Prod.fst ∘ Z₀ ∘ Fin.natAdd (q + q)
      let v := Prod.snd ∘ Z₀ ∘ Fin.natAdd (q + q)
      let w := Item5AddressFamily.allSegmentsWeight D τ
      let ell := w (fun _ => True) [] (item5WickLinks 0 h.2.val (Prod.snd ∘ Z₀)) []
      let child (i : Fin (r + 1)) := ENNReal.ofReal
        (s ^ jetWordOrder (α ∘ (a.words i).get) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ Z₀ ∘ (a.words i).get))))
      let line i := ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ Z₀) i).1
        (wickLineSites h.2.val (Prod.snd ∘ Z₀) i).2))
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c k Z₀
      let wick := ‖addr.wickFactor (D := D) H K (X.source 0) (Y.source 0) mask
        (X.paired 0).value (X.paired 0).value l v‖ₑ
      let input (u i : Fin (r + 1)) :=
        if mask i (Prod.fst ∘ Z₀ ∘ (a.words i).get) then
          ordinaryEndpointChildMass X Y k i F τ (keep u i)
            (Prod.fst ∘ Z₀ ∘ (a.words i).get) (Prod.snd ∘ Z₀ ∘ (a.words i).get)
        else 0
      have hsplit : A Z₀ ≤ ell * wick * ∑ u ∈ choices, ∏ i, input u i := by
        have hprod := ordinaryEndpoint_wick_cutoff_le_product X Y hh hzero a h mask k Z₀ F τ tags tag
        cases tag
        · simpa only [A, ell, wick, input, addr, H, K, c, l, v, w, choices, ordinaryEndpointTagChoices,
            Finset.sum_singleton, select, keep, Bool.false_eq_true, false_implies, implies_true,
            ite_false] using hprod
        · simpa only [A, ell, wick, input, addr, H, K, c, l, v, w, choices, ordinaryEndpointTagChoices,
            select, keep, true_implies, ite_true] using hprod
      have hinput (u i : Fin (r + 1)) : child i * input u i = B u i (p i) := by
        have ho : Prod.fst ∘ Z₀ = α := (E (p, x)).property.2
        have hl : Prod.fst ∘ Z₀ ∘ (a.words i).get = α ∘ (a.words i).get :=
          congrArg (· ∘ (a.words i).get) ho
        have hp' : Prod.snd ∘ Z₀ ∘ (a.words i).get = fun j => (p i).val j + x.val i :=
          funext fun j => congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word
            a root pivot (y p) x i j)
        unfold child input B ordinaryEndpointPinnedInput
        rw [hl, hp', wickSpatialLength_sites_translate, ordinaryEndpointChildMass_translate]
        by_cases hm : mask i (α ∘ (a.words i).get) <;>
          simp only [hm, ite_true, ite_false, mul_zero, s]
      have hjoin :
          ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) * ell ≤
            (∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
              (wickSpatialSites s (Prod.snd ∘ Z₀ ∘ (a.words i).get))))) * ∏ i, line i :=
        item5_ordinaryBranch_exp_mul_links_le D 0 a h (Prod.snd ∘ Z₀) hκ τ
      have hjets : ENNReal.ofReal (s ^ (f + e)) *
          (∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Prod.snd ∘ Z₀ ∘ (a.words i).get))))) = ∏ i, child i := by
        unfold child
        simp_rw [ENNReal.ofReal_mul (pow_nonneg hs.le _)]
        rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hs.le _),
          Finset.prod_pow_eq_pow_sum, item5_ordinaryBranch_jetOrder a α]
      have hweight : W Z₀ =
          ENNReal.ofReal J * (ENNReal.ofReal (s ^ (f + e)) *
            ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v)))) := by
        have ho : Prod.fst ∘ Z₀ = α := (E (p, x)).property.2
        have hl : l = α ∘ Fin.natAdd (q + q) := congrArg
          (· ∘ (Fin.natAdd (q + q) : Fin n → Fin (q + q + n))) ho
        change ENNReal.ofReal (t ^ jetWordOrder l * _) = _
        rw [hl, ← ENNReal.ofReal_mul (pow_nonneg hs.le _), ← ENNReal.ofReal_mul hJ, ← mul_assoc J,
          show J * s ^ (f + e) = t ^ e from div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      rw [hweight, mul_assoc]
      apply mul_le_mul_right
      calc
        _ ≤ ENNReal.ofReal (s ^ (f + e)) *
             (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) * ell) *
             (wick * ∑ u ∈ choices, ∏ i, input u i) := by
          exact (mul_le_mul_right hsplit _).trans_eq (by ac_rfl)
        _ ≤ _ := by
          let childExp (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Prod.snd ∘ Z₀ ∘ (a.words i).get))))
          let L := ∏ i, line i
          let P := ∑ u ∈ choices, ∏ i, input u i
          let J₀ := ENNReal.ofReal (s ^ (f + e))
          have hrow : J₀ * (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
              ell) * (wick * P) ≤ J₀ * ((∏ i, childExp i) * L) * (wick * P) :=
            mul_le_mul_left (mul_le_mul_right hjoin J₀) (wick * P)
          refine hrow.trans_eq ?_
          have hsplitProd : (∏ i, child i) * P = V := by
            unfold P V
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ => hinput u i
          calc
            _ = (wick * L) * ((J₀ * ∏ i, childExp i) * P) := by ac_rfl
            _ = (wick * L) * V := by rw [show J₀ * (∏ i, childExp i) = ∏ i, child i from hjets,
              hsplitProd]
    have hc (i : Fin (r + 1)) : c i ∈ Item5CenteredState.selection D 0 [] := by
      simp [c, Item5CenteredState.selection]
    have hg' : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := hg
    have hw := item5_ordinaryBirthSelected_factor_tsum_le_of_shell X Y (add_nonneg hκ hτ)
      hΓ hM hg' a h mask c hc k root pivot (y p)
    dsimp only at hw
    simp only [hlabels p, ← hz p] at hw
    have hL (i : Fin (r + 1)) :
        (item5CenteredChild a mask ((Item5CenteredState.localState D).component
          (fun j : Fin (0 + 1) => X.history j.val) (X.source 0) [] (c i)) i (fun u => (α u, 0))).1 = none := rfl
    have hC : (∑' x : R, C (z p x)) ≤ N * ENNReal.ofReal (G * s ^ f) := by
      simpa only [← hpair, hL, Option.elim_none, Finset.prod_const_one, one_mul, C, H, K, N, G, s, f] using hw
    calc
      _ ≤ ∑' x : R, ENNReal.ofReal J * (C (z p x) * V) := ENNReal.tsum_le_tsum hpnt
      _ = ENNReal.ofReal J * ((∑' x : R, C (z p x)) * V) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal J * ((N * ENNReal.ofReal (G * s ^ f)) * V) :=
        mul_le_mul_right (mul_le_mul_left hC V) _
      _ ≤ (N * ENNReal.ofReal G) * V := by
        have he : ENNReal.ofReal J * ENNReal.ofReal (G * s ^ f) ≤ ENNReal.ofReal G := by
          rw [← ENNReal.ofReal_mul hJ]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = (J * s ^ f) * G := by ac_rfl
            _ ≤ _ := (mul_le_mul_of_nonneg_right
              (item5_ordinaryBranch_jetRatio_le hs ht₀ ht₁ e f) hG).trans_eq
              (one_mul _)
        rw [show ENNReal.ofReal J * ((N * ENNReal.ofReal (G * s ^ f)) * V) =
          (N * (ENNReal.ofReal J * ENNReal.ofReal (G * s ^ f))) * V by ac_rfl]
        exact mul_le_mul_left (mul_le_mul_right he N) V
  change (∑' z : Z, W z.val * A z.val) ≤ _
  rw [← E.tsum_eq, ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum hsum).trans_eq ?_
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1
  exact Finset.sum_congr rfl (fun v _ =>
    TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod (r + 1) Pinned (B v))

end TiltedIsing.Impl.RG.Packet3
