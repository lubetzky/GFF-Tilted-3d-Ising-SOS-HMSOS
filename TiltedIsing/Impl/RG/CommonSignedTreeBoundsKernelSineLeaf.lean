-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Exact coefficients of the prescribed sine leaf -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private def sineLeafStep (a : Fin 2) : Pt := if a = 0 then (1, 0) else (0, 1)

private theorem sineLeafStep_ne_neg (a : Fin 2) : sineLeafStep a ≠ -sineLeafStep a := by
  fin_cases a
  · intro h
    have h₁ := congrArg Prod.fst h
    norm_num [sineLeafStep] at h₁
  · intro h
    have h₂ := congrArg Prod.snd h
    norm_num [sineLeafStep] at h₂

private theorem sineSlope_value_ordered (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (hl : ∀ π : Equiv.Perm (Fin 2), l ∘ π = jetQuadraticWord w JetMultiIndex.zero → π = 1) :
    (sineSlope p w a).value 2 l x =
      if l = jetQuadraticWord w JetMultiIndex.zero then
        (2 : ℂ)⁻¹ * (if x 1 - x 0 = sineLeafStep a then Complex.I
          else if x 1 - x 0 = -sineLeafStep a then -Complex.I else 0)
      else 0 := by
  classical
  change jetAntisymmetrize _ 2 l x = _
  unfold jetAntisymmetrize
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 2))]
  · by_cases he : l = jetQuadraticWord w JetMultiIndex.zero
    · subst l
      simp [jetRestoreRelative, jetQuadraticWord_balanced, jetQuadraticWord_momentum,
        renormalizedLatticeCharacter, sourceMomentumDot, sineLeafStep]
      split_ifs <;> simp
    · simp [jetRestoreRelative, he]
  · intro π _ hπ
    have hne := fun h => hπ (hl π h)
    simp only [jetRestoreRelative]
    split_ifs <;> simp_all
  · simp

private theorem sineSlope_ordered_quadratic (p : Fin 2 → ℝ × ℝ) (w w' a : Fin 2)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
    (sineSlope p w a).value 2 (fun i => (jetQuadraticLabels w' i, m i)) x =
      if w = w' ∧ m = fun _ => JetMultiIndex.zero then
        (2 : ℂ)⁻¹ * (if x 1 - x 0 = sineLeafStep a then Complex.I
          else if x 1 - x 0 = -sineLeafStep a then -Complex.I else 0)
      else 0 := by
  classical
  have hlabel (π : Equiv.Perm (Fin 2))
      (h : (fun i => (jetQuadraticLabels w' i, m i)) ∘ π =
        jetQuadraticWord w JetMultiIndex.zero) :
      w = w' ∧ π = 1 := by
    have hb := congrArg Prod.fst (congrFun h 0)
    have hπ : π 0 = 0 := by
      have he : π 0 = 0 ∨ π 0 = 1 := by
        have hh := Fin.is_lt (π 0)
        rcases (show (π 0).val = 0 ∨ (π 0).val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases he with h | h
      · exact h
      · change jetQuadraticLabels w' (π 0) = (jetQuadraticWord w JetMultiIndex.zero 0).1 at hb
        rw [h] at hb
        fin_cases w <;> fin_cases w' <;> norm_num [jetQuadraticWord, jetQuadraticLabels,
          jetWhiteLabel, jetBlackLabel] at hb
    have hw : w = w' := by
      change jetQuadraticLabels w' (π 0) = (jetQuadraticWord w JetMultiIndex.zero 0).1 at hb
      rw [hπ] at hb
      fin_cases w <;> fin_cases w' <;>
        (first | rfl | norm_num [jetQuadraticWord, jetQuadraticLabels, jetWhiteLabel,
          jetBlackLabel] at hb)
    refine ⟨hw, ?_⟩
    apply Equiv.ext
    intro i
    change π i = i
    fin_cases i
    · exact hπ
    · apply Fin.ext
      have hn : π 1 ≠ 0 := fun he => (by decide : (1 : Fin 2) ≠ 0)
        (π.injective (he.trans hπ.symm))
      have hv : (π 1).val ≠ 0 := fun hv => hn (Fin.ext hv)
      have hb := Fin.is_lt (π 1)
      change (π 1).val = 1
      omega
  rw [sineSlope_value_ordered p w a _ x (fun π h => (hlabel π h).2)]
  have he : (fun i => (jetQuadraticLabels w' i, m i)) =
      jetQuadraticWord w JetMultiIndex.zero ↔ w = w' ∧ m = fun _ => JetMultiIndex.zero := by
    constructor
    · intro h
      refine ⟨(hlabel 1 (by simpa using h)).1, ?_⟩
      funext i
      fin_cases i <;> exact congrArg Prod.snd (congrFun h _)
    · rintro ⟨rfl, rfl⟩
      funext i
      fin_cases i <;> rfl
  simp only [he]

private theorem anchoredPair_eq_of_second {x y : RGAnchoredPositionTuple 1}
    (h : x.val 1 = y.val 1) : x = y := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact x.property.trans y.property.symm
  · exact h

private def anchoredPair (v : Pt) : RGAnchoredPositionTuple 1 := ⟨![0, v], rfl⟩

private theorem sineLeaf_pairing (a : Fin 2) (q : ℝ × ℝ) :
    momentumPairing q (rgIntegerDisplacement (sineLeafStep a)) = jetMomentumCoordinate q a ∧
    momentumPairing q (rgIntegerDisplacement (-sineLeafStep a)) = -jetMomentumCoordinate q a := by
  fin_cases a <;> simp [sineLeafStep, momentumPairing, rgIntegerDisplacement, jetMomentumCoordinate]

private theorem sineLeaf_tsum {X : Type*} [DecidableEq X]
    (xp xm : X) (hne : xp ≠ xm) (F : X → ℂ) :
    (∑' x, ((2 : ℂ)⁻¹ *
      (if x = xp then Complex.I else if x = xm then -Complex.I else 0)) * F x) =
      ((2 : ℂ)⁻¹ * Complex.I) * (F xp - F xm) := by
  rw [tsum_eq_sum (s := {xp, xm})]
  · rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    simp [hne.symm]
    ring
  · intro x hx
    have hp : x ≠ xp := fun he => hx (by simp [he])
    have hm : x ≠ xm := fun he => hx (by simp [he])
    simp [hp, hm]

/-- With the black site fixed, the two white sites of one prescribed
sine slope give a single signed central difference against the rest of
the Wick summand. This is an identity before any absolute estimate. -/
theorem sineSlope_tsum_white (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (y : Pt) (F : Pt → ℂ) :
    (∑' x : Pt, (sineSlope p w a).value 2 (jetQuadraticWord w JetMultiIndex.zero)
      ![y, x] * F x) = ((2 : ℂ)⁻¹ * Complex.I) *
        (F (y + (if a = 0 then (1, 0) else (0, 1))) -
          F (y - (if a = 0 then (1, 0) else (0, 1)))) := by
  let v := sineLeafStep a
  change _ = ((2 : ℂ)⁻¹ * Complex.I) * (F (y + v) - F (y - v))
  have hne : y + v ≠ y - v := by
    rw [sub_eq_add_neg]
    exact fun h => sineLeafStep_ne_neg a (add_left_cancel h)
  refine (tsum_congr (fun x => ?_)).trans (sineLeaf_tsum _ _ hne F)
  have hw : jetQuadraticWord w JetMultiIndex.zero =
      fun i => (jetQuadraticLabels w i, JetMultiIndex.zero) := by
    funext i
    fin_cases i <;> rfl
  rw [hw, sineSlope_ordered_quadratic p w w a (fun _ => JetMultiIndex.zero)]
  have hplus : x - y = v ↔ x = y + v := by rw [sub_eq_iff_eq_add, add_comm v y]
  have hminus : x - y = -v ↔ x = y - v := by rw [sub_eq_iff_eq_add, sub_eq_add_neg, add_comm (-v) y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_eq_left, true_and]
  change (2 : ℂ)⁻¹ * (if x - y = v then _ else if x - y = -v then _ else 0) * F x = _
  simp only [hplus, hminus]

/-- With the white site fixed, the same ordered coefficient gives a
central difference in the black site with the reversed orientation. -/
theorem sineSlope_tsum_black (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (y : Pt) (F : Pt → ℂ) :
    (∑' x : Pt, (sineSlope p w a).value 2 (jetQuadraticWord w JetMultiIndex.zero)
      ![x, y] * F x) = ((2 : ℂ)⁻¹ * Complex.I) *
        (F (y - (if a = 0 then (1, 0) else (0, 1))) -
          F (y + (if a = 0 then (1, 0) else (0, 1)))) := by
  let v := sineLeafStep a
  change _ = ((2 : ℂ)⁻¹ * Complex.I) * (F (y - v) - F (y + v))
  have hne : y - v ≠ y + v := by
    rw [sub_eq_add_neg]
    exact fun h => sineLeafStep_ne_neg a (add_left_cancel h.symm)
  refine (tsum_congr (fun x => ?_)).trans (sineLeaf_tsum _ _ hne F)
  have hw : jetQuadraticWord w JetMultiIndex.zero =
      fun i => (jetQuadraticLabels w i, JetMultiIndex.zero) := by
    funext i
    fin_cases i <;> rfl
  rw [hw, sineSlope_ordered_quadratic p w w a (fun _ => JetMultiIndex.zero)]
  have hplus : y - x = v ↔ x = y - v := by
    rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm]
    exact eq_comm
  have hminus : y - x = -v ↔ x = y + v := by
    rw [← sub_neg_eq_add, sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm]
    exact eq_comm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_eq_left, true_and]
  change (2 : ℂ)⁻¹ * (if y - x = v then _ else if y - x = -v then _ else 0) * F x = _
  simp only [hplus, hminus]

/-- The ordered symbol of the actual prescribed sine leaf. The
white-leg phase yields the positive sine for either flavor or axis. -/
theorem sineSlope_quadratic_symbol (p : Fin 2 → ℝ × ℝ) (w w' a : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    (sineSlope p w a).symbol 1 (jetQuadraticLabels w') q =
      if w = w' then Complex.sin (jetMomentumCoordinate (q 1) a : ℂ) else 0 := by
  classical
  unfold JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · let F (x : RGAnchoredPositionTuple 1) :=
      Complex.exp (Complex.I * ((∑ i, jetLabelSign (jetQuadraticLabels w' i) *
        momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))
    have hm : jetWordMultiplier (jetQuadraticLabels w') (fun _ => JetMultiIndex.zero) q = 1 := by
      simp [jetWordMultiplier]
    rw [hm, mul_one]
    change (∑' x : RGAnchoredPositionTuple 1,
      (sineSlope p w a).value 2 (fun i => (jetQuadraticLabels w' i, JetMultiIndex.zero)) x.val *
        F x) = _
    by_cases hw : w = w'
    · rw [ite_eq_left hw]
      let v := sineLeafStep a
      let xp := anchoredPair v
      let xm := anchoredPair (-v)
      have hne : xp ≠ xm := by
        intro h
        apply sineLeafStep_ne_neg a
        simpa [xp, xm, anchoredPair] using congrArg (fun x : RGAnchoredPositionTuple 1 => x.val 1) h
      calc
        _ = ∑' x, (2 : ℂ)⁻¹ * (if x = xp then Complex.I else if x = xm then -Complex.I else 0) * F x := by
          apply tsum_congr
          intro x
          have hx : x.val 1 - x.val 0 = x.val 1 := by
            have hx₀ : x.val 0 = (0 : Pt) := x.property
            rw [hx₀, sub_zero]
          have hpos : x.val 1 = v ↔ x = xp := ⟨fun h => anchoredPair_eq_of_second (y := xp)
            (h.trans (by simp [xp, anchoredPair])), fun h => by simp [h, xp, anchoredPair]⟩
          have hneg : x.val 1 = -v ↔ x = xm := ⟨fun h => anchoredPair_eq_of_second (y := xm)
            (h.trans (by simp [xm, anchoredPair])), fun h => by simp [h, xm, anchoredPair]⟩
          rw [sineSlope_ordered_quadratic p w w' a (fun _ => JetMultiIndex.zero)]
          simp only [hw, true_and, hx]
          change (2 : ℂ)⁻¹ * (if x.val 1 = v then _ else if x.val 1 = -v then _ else 0) * F x = _
          simp only [hpos, hneg]
        _ = ((2 : ℂ)⁻¹ * Complex.I) * (F xp - F xm) := sineLeaf_tsum xp xm hne F
        _ = _ := by
          have hf (z : Pt) :
              F (anchoredPair z) = Complex.exp (Complex.I * (-(momentumPairing (q 1)
                (rgIntegerDisplacement z)) : ℝ)) := by
            dsimp only [F]
            rw [Fin.sum_univ_two]
            fin_cases w' <;>
              simp [anchoredPair, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, jetLabelSign,
                rgIntegerDisplacement, momentumPairing]
          change ((2 : ℂ)⁻¹ * Complex.I) * (F (anchoredPair (sineLeafStep a)) -
            F (anchoredPair (-sineLeafStep a))) = _
          rw [hf, hf, (sineLeaf_pairing a (q 1)).1, (sineLeaf_pairing a (q 1)).2]
          simp only [neg_neg, Complex.ofReal_neg]
          unfold Complex.sin
          simp only [mul_comm Complex.I (_ : ℂ), neg_mul, div_eq_mul_inv]
          ring
    · rw [ite_eq_right hw]
      refine (tsum_congr (fun x => ?_)).trans tsum_zero
      rw [sineSlope_ordered_quadratic p w w' a (fun _ => JetMultiIndex.zero)]
      simp [hw]
  · intro m _ hm
    simp only [sineSlope_ordered_quadratic p w w' a m, hm, and_false, ite_false, zero_mul, tsum_zero]
  · simp

/-- A single prescribed sine leaf contributes exactly its own local
slope coordinate and has zero constant and quartic readouts. -/
theorem sineSlope_localReadout (p : Fin 2 → ℝ × ℝ) (w a : Fin 2) (s : ℝ) :
    (sineSlope p w a).localReadout s =
      ⟨0, fun w' a' => if w = w' ∧ a = a' then 1 else 0, 0⟩ := by
  unfold JetKernel.localReadout
  congr 1
  · funext w'
    rw [sineSlope_quadratic_symbol]
    simp [jetMomentumCoordinate]
  · funext w' a'
    have hf : (fun t : ℝ => (sineSlope p w a).symbol 1 (jetQuadraticLabels w')
        (fun _ => t • jetMomentumBasis a')) =
        fun t : ℝ => if w = w' ∧ a = a' then Complex.sin (t : ℂ) else 0 := by
      funext t
      rw [sineSlope_quadratic_symbol, jetMomentumCoordinate_basis]
      by_cases hw : w = w' <;> by_cases ha : a = a' <;> simp [hw, ha]
    rw [hf]
    split_ifs
    · have hd := (Complex.hasDerivAt_sin 0).comp_ofReal
      simpa using hd.deriv
    · simp
  · unfold JetKernel.symbol
    have hz (a' : Fin 4 → JetLeg) (x : Fin 4 → Pt) : (sineSlope p w a).value 4 a' x = 0 := by
      change jetAntisymmetrize _ 4 a' x = _
      simp [jetAntisymmetrize, jetRestoreRelative]
    simp [hz]

end TiltedIsing.Impl.RG.Packet3
