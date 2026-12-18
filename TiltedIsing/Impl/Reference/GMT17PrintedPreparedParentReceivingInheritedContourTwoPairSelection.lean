-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairPhysical
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAnchors
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourWeightedSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrbit
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import Mathlib.Tactic

/-! # The two signed complements of the mixed contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann

private theorem mixedContour_onePair_selection (L : Position → Position → ℂ)
    (hskew : ∀ x y, L x y = -L y x)
    (hsame : ∀ x y, chartSiteParity x = chartSiteParity y → L x y = 0)
    (m d : ℕ) (hm : d + 1 = m) (x : Fin (2 * (m + 1)) → Position)
    (G : (Fin (2 * (d + 1)) → Position) → ℂ) :
    let N := 2 * (d + 1)
    let n := 2 * (m + 1)
    let hn : 2 + N = n := by dsimp [N, n]; omega
    let degree : Fin 1 → ℕ := fun _ => m
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
      (printedPreparedDirectedPhysicalPair L (fun i => x (σ (Fin.cast hn (Fin.castAdd N i)))) *
        G (fun i => x (σ (Fin.cast hn (Fin.natAdd 2 i)))))) =
      ∑ R : Fin N ↪ PlaneSlot degree,
        let A : PlaneWickDatum 1 d := ⟨degree, R, fun _ => (0, 0)⟩
        let fast := planeInternalSlots A
        ((if fast.isEmpty then 0 else planeExternalSign A *
          planePfaffian (fun i j => L (x i.2) (x j.2)) fast.length fast) * G (fun i => x (R i).2)) := by
  classical
  intro N n hn degree
  have h0 := oneContourIndex_slots m
  change (planeSlots degree).map (oneContourIndex m) = List.finRange n at h0
  have hl : (planeSlots degree).length = 2 + N := by
    have he := congrArg List.length h0
    rwa [List.length_map, List.length_finRange, ← hn] at he
  let Y (i : Fin (2 + N)) := (planeSlots degree).get (Fin.cast hl.symm i)
  have hY (i : Fin (2 + N)) : (Y i).2 = Fin.cast hn i := by
    have hi : i.val < (List.finRange n).length := by rw [List.length_finRange, ← hn]; exact i.isLt
    have hl' : i.val < ((planeSlots degree).map (oneContourIndex m)).length := by rwa [h0]
    have he := congrArg (fun l : List (Fin n) => l[i.val]?) h0
    rw [List.getElem?_eq_getElem hl', List.getElem?_eq_getElem hi] at he
    apply Fin.ext
    simpa only [Y, oneContourIndex, List.getElem_map, List.getElem_finRange,
      List.get_eq_getElem, Fin.val_cast, Equiv.coe_fn_mk] using congrArg Fin.val (Option.some.inj he)
  let E := (finCongr hn).permCongr
  let W (σ : Equiv.Perm (Fin n)) :=
    printedPreparedDirectedPhysicalPair L (fun i => x (σ (Fin.cast hn (Fin.castAdd N i)))) *
      G (fun i => x (σ (Fin.cast hn (Fin.natAdd 2 i))))
  let W' (σ : Equiv.Perm (Fin (2 + N))) :=
    printedPreparedDirectedPhysicalPair L (fun i => x (Y (σ (Fin.castAdd N i))).2) *
      G (fun i => x (Y (σ (Fin.natAdd 2 i))).2)
  have hPerm (σ : Equiv.Perm (Fin (2 + N))) : W' σ = W (E σ) := by
    have hE (i : Fin (2 + N)) : E σ (Fin.cast hn i) = Fin.cast hn (σ i) := by
      simp only [E, Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_refl]
      rfl
    simp only [W, W', hY, hE]
  have hsum : (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * W σ) =
      ∑ σ : Equiv.Perm (Fin (2 + N)), (Equiv.Perm.sign σ : ℂ) * W' σ := by
    symm
    apply Fintype.sum_equiv E
    intro σ
    rw [hPerm]
    change _ * _ = (Equiv.Perm.sign ((finCongr hn).permCongr σ) : ℂ) * _
    rw [Equiv.Perm.sign_permCongr]
  change (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * W σ) = _
  rw [hsum]
  have H := printedPreparedContour_physicalDet_weighted_eq_orderedSelection (m := 1)
    L hskew hsame degree hl (fun i => x i.2) (fun R => G (fun i => x (R i).2))
  dsimp only at H
  simp only [Matrix.det_fin_one, Matrix.of_apply] at H
  have hcoef : pairNormalization 1 / ((1 : ℕ).factorial : ℂ)^2 = 1 := by norm_num [pairNormalization]
  rw [hcoef, one_mul] at H
  refine H.trans ?_
  apply Finset.sum_congr rfl
  intro R _
  let A : PlaneWickDatum 1 d := ⟨degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots A
  have hLen := barePrinted_slotLength A
  change (planeSlots degree).length = fast.length + N at hLen
  have hlen : fast.length = 2 := by omega
  have hne : fast.isEmpty = false := by
    cases h : fast with
    | nil => simp only [h, List.length_nil] at hlen; omega
    | cons i l => rfl
  change _ = (if fast.isEmpty then 0 else planeExternalSign A * _) * _
  rw [hne]
  rfl

/-- On the common physical anchor, the first fast complement restores
the top Pfaffian and the second restores the dressed inner Pfaffian.
The final ordered packet still sees the surviving original sites. -/
theorem printedPreparedMixedContour_twoPair_sum_selection
    (D : InfraredShellData) (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) (d : ℕ)
    (hd : d + 2 = e.degree) (q : Probe 2 (2 * (d + 1))) (t : Position) :
    let N := 2 * (d + 1)
    let M := 2 + (2 + N)
    let hn : M = 2 * (e.degree + 1) := by dsimp [M, N]; omega
    let I := Fin (2 * (d + 2)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
    let J := Fin N ↪ PlaneSlot (fun _ : Fin 1 => d + 1)
    let X (R : I) (i : Fin (2 * (d + 2))) := e.sites (R i).2
    let G (R : I) (S : J) := printedPreparedMixedPacket q (fun i => X R (S i).2 + t)
    (∑ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), (Equiv.Perm.sign σ : ℂ) *
      (let x (i : Fin M) := t + e.sites (σ (Fin.cast hn i))
       printedPreparedDirectedPhysicalPair (fun x y => planeTopPhysicalLine (x - y))
          (fun i => x (Fin.castAdd (2 + N) i)) *
        printedPreparedDirectedPhysicalPair (printedPreparedContourLine 1 z)
          (fun i => x (Fin.natAdd 2 (Fin.castAdd N i))) *
        printedPreparedMixedPacket q (fun i => x (Fin.natAdd 2 (Fin.natAdd 2 i))))) =
      printedPreparedFibreFactor (2 * (d + 2)) *
        ∑ R : I, ∑ S : J, (printedPreparedBareUnaryFastWeight e (d + 1) R *
          printedPreparedContourMixedInnerWeight z (X R) S) * G R S := by
  classical
  intro N M hn I J X G
  let L₀ (x y : Position) := planeTopPhysicalLine (x - y)
  let L₁ := printedPreparedContourLine 1 z
  have hskew₀ (x y : Position) : L₀ x y = -L₀ y x := by
    unfold L₀
    rw [← neg_sub, planeTopPhysicalLine_neg]
  have hsame₀ (x y : Position) (h : chartSiteParity x = chartSiteParity y) : L₀ x y = 0 :=
    topLine_zero_of_equal_parity x y h
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let h := preparedParentCellFiniteHistory s
  have hskew₁ (x y : Position) : L₁ x y = -L₁ y x := contourLine_skew 1 z hz x y
  have hsame₁ (x y : Position) (he : chartSiteParity x = chartSiteParity y) : L₁ x y = 0 :=
    contourLine_sameParity D h z rfl hz x y he
  have hmid : 2 + N = 2 * (d + 2) := by dsimp [N]; omega
  have ht : 2 + 2 * (d + 2) = 2 * (e.degree + 1) := by omega
  let W (x : Fin (2 * (d + 2)) → Position) :=
    printedPreparedDirectedPhysicalPair L₁ (fun i => x (Fin.cast hmid (Fin.castAdd N i))) *
      printedPreparedMixedPacket q (fun i => x (Fin.cast hmid (Fin.natAdd 2 i)))
  let W₀ (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) :=
    printedPreparedDirectedPhysicalPair L₀
      (fun i => t + e.sites (σ (Fin.cast ht (Fin.castAdd (2 * (d + 2)) i))))
  let W₁ (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) :=
    W (fun i => t + e.sites (σ (Fin.cast ht (Fin.natAdd 2 i))))
  have hTop (i : Fin 2) :
      Fin.cast hn (Fin.castAdd (2 + N) i) = Fin.cast ht (Fin.castAdd (2 * (d + 2)) i) := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_castAdd]
  have hRest (i : Fin (2 + N)) :
      Fin.cast hn (Fin.natAdd 2 i) = Fin.cast ht (Fin.natAdd 2 (Fin.cast hmid i)) := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_natAdd]
  calc
    _ = ∑ σ, (Equiv.Perm.sign σ : ℂ) * (W₀ σ * W₁ σ) := by
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [W₀, W₁, W, hTop, hRest, mul_assoc, L₀, L₁]
    _ = ∑ R : I, printedPreparedBareUnaryFastWeight e (d + 1) R *
        W (fun i => X R i + t) := by
      have H := mixedContour_onePair_selection L₀ hskew₀ hsame₀ e.degree (d + 1) (by omega)
        (fun i => t + e.sites i) W
      refine H.trans ?_
      refine Finset.sum_congr rfl fun R _ => ?_
      let A : PlaneWickDatum 1 (d + 1) := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
      let fast := planeInternalSlots A
      have hL (i j : PlaneSlot (fun _ : Fin 1 => e.degree)) :
          L₀ (t + e.sites i.2) (t + e.sites j.2) = L₀ (e.sites i.2) (e.sites j.2) := by
        simp only [L₀, add_sub_add_left_eq_sub]
      change ((if fast.isEmpty then 0 else planeExternalSign A *
        planePfaffian (fun i j => L₀ (t + e.sites i.2) (t + e.sites j.2)) fast.length fast) *
        W (fun i => t + X R i)) = _
      rw [show (fun i j : PlaneSlot (fun _ : Fin 1 => e.degree) =>
          L₀ (t + e.sites i.2) (t + e.sites j.2)) =
        (fun i j => L₀ (e.sites i.2) (e.sites j.2)) from funext (fun i => funext (hL i))]
      simp only [printedPreparedBareUnaryFastWeight, add_comm t]
      rfl
    _ = printedPreparedFibreFactor (2 * (d + 2)) *
        ∑ R : I, printedPreparedBareUnaryFastWeight e (d + 1) R *
          ∑ σ : Equiv.Perm (Fin (2 * (d + 2))), (Equiv.Perm.sign σ : ℂ) *
            W (fun i => X R (σ i) + t) := by
      let A (R : I) := printedPreparedBareUnaryFastWeight e (d + 1) R
      let J (σ : Equiv.Perm (Fin (2 * (d + 2)))) :=
        ∑ R : I, A R * ((Equiv.Perm.sign σ : ℂ) * W (fun i => X R (σ i) + t))
      have hJ (σ) : J σ = ∑ R : I, A R * W (fun i => X R i + t) := by
        let E : I ≃ I := σ.symm.embeddingCongr (Equiv.refl _)
        apply Fintype.sum_equiv E
        intro R
        have he : E R = σ.toEmbedding.trans R := rfl
        rw [he]
        change A R * ((Equiv.Perm.sign σ : ℂ) * W (fun i => X R (σ i) + t)) =
          A (σ.toEmbedding.trans R) * W (fun i => X R (σ i) + t)
        rw [show A (σ.toEmbedding.trans R) = (Equiv.Perm.sign σ : ℂ) * A R from
          bareUnaryFastWeight_permute e (d + 1) R σ]
        ring
      have hSum :
          (∑ R : I, A R * ∑ σ : Equiv.Perm (Fin (2 * (d + 2))),
            (Equiv.Perm.sign σ : ℂ) * W (fun i => X R (σ i) + t)) =
          ((2 * (d + 2)).factorial : ℂ) * ∑ R : I, A R * W (fun i => X R i + t) := by
        calc
          _ = ∑ R : I, ∑ σ : Equiv.Perm (Fin (2 * (d + 2))),
              A R * ((Equiv.Perm.sign σ : ℂ) * W (fun i => X R (σ i) + t)) :=
            Finset.sum_congr rfl (fun R _ => Finset.mul_sum _ _ _)
          _ = ∑ σ, J σ := Finset.sum_comm
          _ = _ := by
            simp only [hJ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      change _ = printedPreparedFibreFactor (2 * (d + 2)) *
        (∑ R : I, A R * ∑ σ : Equiv.Perm (Fin (2 * (d + 2))),
          (Equiv.Perm.sign σ : ℂ) * W (fun i => X R (σ i) + t))
      rw [hSum, printedPreparedFibreFactor]
      have hf : ((2 * (d + 2)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
      rfl
    _ = _ := by
      apply congrArg (printedPreparedFibreFactor (2 * (d + 2)) * ·)
      refine Finset.sum_congr rfl fun R _ => ?_
      let y (i : Fin (2 * (d + 2))) := X R i + t
      have h := mixedContour_onePair_selection L₁ hskew₁ hsame₁ (d + 1) d rfl y
        (printedPreparedMixedPacket q)
      change _ * (∑ σ : Equiv.Perm (Fin (2 * (d + 2))), (Equiv.Perm.sign σ : ℂ) *
          (printedPreparedDirectedPhysicalPair L₁
            (fun i => y (σ (Fin.cast hmid (Fin.castAdd N i)))) *
            printedPreparedMixedPacket q (fun i => y (σ (Fin.cast hmid (Fin.natAdd 2 i)))))) = _
      change (∑ σ : Equiv.Perm (Fin (2 * (d + 2))), (Equiv.Perm.sign σ : ℂ) *
          (printedPreparedDirectedPhysicalPair L₁
            (fun i => y (σ (Fin.cast hmid (Fin.castAdd N i)))) *
            printedPreparedMixedPacket q (fun i => y (σ (Fin.cast hmid (Fin.natAdd 2 i)))))) = _ at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      let A : PlaneWickDatum 1 d := ⟨fun _ => d + 1, S, fun _ => (0, 0)⟩
      let fast := planeInternalSlots A
      have hL (i j : PlaneSlot (fun _ : Fin 1 => d + 1)) :
          L₁ (y i.2) (y j.2) = L₁ (X R i.2) (X R j.2) :=
        contourLine_translate 1 z t _ _
      change _ * ((if fast.isEmpty then 0 else planeExternalSign A *
        planePfaffian (fun i j => L₁ (y i.2) (y j.2)) fast.length fast) * G R S) = _
      rw [show (fun i j : PlaneSlot (fun _ : Fin 1 => d + 1) => L₁ (y i.2) (y j.2)) =
        (fun i j => L₁ (X R i.2) (X R j.2)) from funext (fun i => funext (hL i))]
      simp only [printedPreparedContourMixedInnerWeight, A, fast, L₁, mul_assoc]

end TiltedIsing.Impl.Reference.GMT17Printed
