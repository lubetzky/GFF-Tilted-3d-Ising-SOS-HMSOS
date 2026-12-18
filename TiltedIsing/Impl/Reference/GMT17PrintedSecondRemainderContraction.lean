-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondLocalTadpole
import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
public import TiltedIsing.Impl.Reference.GMT17PrintedJets
import all TiltedIsing.Impl.Reference.GMT17NativePlaneConservingReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import Mathlib.Tactic

/-! # The exact quartic remainder through the unary second contraction -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem quarticTelescope_of_slotDifference (L : (Fin 4 → PlaneField) → ℂ)
    (hdiff : ∀ (i : Fin 4) (F G H : Fin 4 → PlaneField),
      F i = G i - H i → (∀ k, k ≠ i → F k = G k ∧ F k = H k) → L F = L G - L H)
    (a b c d B C₀ D : PlaneField) :
    L ![a, b, c, d - D] + L ![a, b, c - C₀, D] + L ![a, b - B, C₀, D] =
      L ![a, b, c, d] - L ![a, B, C₀, D] := by
  have hd : L ![a, b, c, d - D] = L ![a, b, c, d] - L ![a, b, c, D] := by
    refine hdiff 3 ![a, b, c, d - D] ![a, b, c, d] ![a, b, c, D] rfl ?_
    intro i hi
    fin_cases i <;> first | exact ⟨rfl, rfl⟩ | exact (hi rfl).elim
  have hc : L ![a, b, c - C₀, D] = L ![a, b, c, D] - L ![a, b, C₀, D] := by
    refine hdiff 2 ![a, b, c - C₀, D] ![a, b, c, D] ![a, b, C₀, D] rfl ?_
    intro i hi
    fin_cases i <;> first | exact ⟨rfl, rfl⟩ | exact (hi rfl).elim
  have hb : L ![a, b - B, C₀, D] = L ![a, b, C₀, D] - L ![a, B, C₀, D] := by
    refine hdiff 1 ![a, b - B, C₀, D] ![a, b, C₀, D] ![a, B, C₀, D] rfl ?_
    intro i hi
    fin_cases i <;> first | exact ⟨rfl, rfl⟩ | exact (hi rfl).elim
  rw [hd, hc, hb]
  abel

private theorem quarticRemainder_telescope_of_slotDifference (L : (Fin 4 → PlaneField) → ℂ)
    (hdiff : ∀ (i : Fin 4) (F G H : Fin 4 → PlaneField),
      F i = G i - H i → (∀ k, k ≠ i → F k = G k ∧ F k = H k) → L F = L G - L H)
    (w : Fin 4 → Leg) :
    (∑ i, L (quarticRemainderWords w i)) =
      L (fun i => planeFieldAt (w i)) - L (fun i => planeFieldAt ((w 0).1, (w i).2)) := by
  have hpoints : (fun i : Fin 4 => planeFieldAt (w i)) =
      ![planeFieldAt (w 0), planeFieldAt (w 1), planeFieldAt (w 2), planeFieldAt (w 3)] := by
    funext i
    fin_cases i <;> rfl
  have hcollapse : (fun i : Fin 4 => planeFieldAt ((w 0).1, (w i).2)) =
      ![planeFieldAt (w 0), planeFieldAt ((w 0).1, (w 1).2),
        planeFieldAt ((w 0).1, (w 2).2), planeFieldAt ((w 0).1, (w 3).2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hpoints, hcollapse, Fin.sum_univ_three]
  exact quarticTelescope_of_slotDifference L hdiff _ _ _ _ _ _ _

private theorem quarticRemainder_unarySelectedCoefficient_eq_original_of_collapsed_zero
    (C : Leg → Leg → ℂ) (w : Fin 4 → Leg) (v : Fin 2 → Leg)
    (fast : List (Fin 4)) (external : Fin 2 ↪ Fin 4)
    (hn : fast.Nodup) (hdis : ∀ i, external i ∉ fast)
    (hused : ∀ i, i ∈ fast ∨ i ∈ Set.range external)
    (hpf : planeGroupedConnectedPfaffian C (fun _ => (0 : Fin 1)) fast
      (fun i => planeFieldAt ((w 0).1, (w i).2)) = 0) :
    (∑ i, planeGroupedSelectedCoefficient (m := 0) C
      (fun _ => (0 : Fin 1)) fast external (quarticRemainderWords w i) v) =
      planeGroupedSelectedCoefficient (m := 0) C
        (fun _ => (0 : Fin 1)) fast external (fun i => planeFieldAt (w i)) v := by
  let owner : Fin 4 → Fin 1 := fun _ => 0
  let L (F : Fin 4 → PlaneField) := planeGroupedSelectedCoefficient (m := 0)
    C owner fast external F v
  have hdiff (i : Fin 4) (F G H : Fin 4 → PlaneField)
      (hx : F i = G i - H i) (hs : ∀ k, k ≠ i → F k = G k ∧ F k = H k) :
      L F = L G - L H :=
    planeGroupedSelectedCoefficient_difference (s := 1) (m := 0) (α := Fin 4)
      C owner fast external v hn hdis (x := i) (hused i) (F := F) (G := G) (H := H) hx hs
  have hzero : L (fun i => planeFieldAt ((w 0).1, (w i).2)) = 0 := by
    unfold L planeGroupedSelectedCoefficient
    rw [show planeGroupedConnectedPfaffian C owner fast
      (fun i => planeFieldAt ((w 0).1, (w i).2)) = 0 from hpf, zero_mul]
  have hmain := quarticRemainder_telescope_of_slotDifference L hdiff w
  have hz₀ := congrArg (fun b : ℂ => L (fun i => planeFieldAt (w i)) - b) hzero
  exact hmain.trans (hz₀.trans (sub_zero _))

/-- The three differences of (6.55), p. 56, sum to the uncollapsed
one-vertex fast coefficient of (6.58), p. 58. The fourth term in
the telescope is the collapsed word. Its nonempty fast complement
has zero same-site covariance. The selected-slot order and the
relative signs are the same on both sides. -/
theorem quarticRemainder_unarySelectedCoefficient_eq_original (j : ℕ) {z : ℝ}
    (hz : ‖(z : ℂ)‖ < 1) (w : Fin 4 → Leg) (v : Fin 2 → Leg)
    (fast : List (Fin 4)) (external : Fin 2 ↪ Fin 4)
    (hn : fast.Nodup) (hf : fast ≠ []) (hdis : ∀ i, external i ∉ fast)
    (hused : ∀ i, i ∈ fast ∨ i ∈ Set.range external) :
    (∑ i, planeGroupedSelectedCoefficient (m := 0) (dressedLine j z)
      (fun _ => (0 : Fin 1)) fast external (quarticRemainderWords w i) v) =
      planeGroupedSelectedCoefficient (m := 0) (dressedLine j z)
        (fun _ => (0 : Fin 1)) fast external (fun i => planeFieldAt (w i)) v :=
  quarticRemainder_unarySelectedCoefficient_eq_original_of_collapsed_zero
    (dressedLine j z) w v fast external hn hdis hused
    (sameSite_connectedPfaffian_eq_zero j hz (fun _ => 0) fast hf (w 0).1 fun i => (w i).2)

private theorem horizontalFieldSymbol_hasDerivAt (u : ℝ) (c : Fin 4) (x : Position)
    (γ : Fin 4) :
    HasDerivAt (fun t : ℝ => fieldSymbol c (u * t, 0) (planeFieldAt (x, γ)))
      (if γ = c then (-u : ℝ) * Complex.I * (x.1 : ℂ) else 0) 0 := by
  by_cases he : γ = c
  · have hchar : HasDerivAt (fun t : ℝ => positionCharacter (t, 0) x)
        (Complex.I * (x.1 : ℂ)) 0 := by
      simpa [positionCharacter] using horizontalCharacter_hasDerivAt x 0
    have hlin : HasDerivAt (fun t : ℝ => -u * t) (-u) 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-u)
    have hchar' : HasDerivAt (fun t : ℝ => positionCharacter (t, 0) x)
        (Complex.I * (x.1 : ℂ)) (-u * 0) := by simpa only [mul_zero] using hchar
    have h := hchar'.scomp 0 hlin
    rw [ite_eq_left he]
    convert h using 1
    · funext t
      simp [fieldSymbol_at, he, positionCharacter, neg_mul]
    · rw [Complex.real_smul]
      push_cast
      ring
  · simpa only [fieldSymbol_at, ite_eq_right he] using
      (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℂ)))

private theorem horizontalFieldRemainder_hasDerivAt (u : ℝ) (c : Fin 4) (x y : Position)
    (γ : Fin 4) :
    HasDerivAt (fun t : ℝ => fieldSymbol c (u * t, 0)
      (planeFieldQuadraticRemainder x y γ)) 0 0 := by
  have HD (x : Position) := horizontalFieldSymbol_hasDerivAt u c x γ
  have h := (HD y).sub (((HD x).add
    (((HD (x + e₁)).sub (HD (x - e₁))).const_mul
      (((y - x).1 : ℂ) * (1 / 2 : ℂ)))).add
    (((HD (x + e₂)).sub (HD (x - e₂))).const_mul
      (((y - x).2 : ℂ) * (1 / 2 : ℂ))))
  convert h using 1
  · funext t
    simp only [planeFieldQuadraticRemainder, planeFieldJet, planeFieldGradient,
      planeFieldDifference, map_add, map_sub, map_smul, smul_eq_mul,
      Pi.add_apply, Pi.sub_apply]
    ring
  · by_cases he : γ = c <;> simp only [he, ite_true, ite_false]
    · simp only [e₁, e₂, Prod.fst_add, Prod.fst_sub, Int.cast_add, Int.cast_sub,
        Int.cast_one, Int.cast_zero]
      ring
    · ring

private theorem horizontalFieldRemainder_zero (c : Fin 4) (x y : Position) (γ : Fin 4) :
    fieldSymbol c 0 (planeFieldQuadraticRemainder x y γ) = 0 := by
  simp only [planeFieldQuadraticRemainder, planeFieldJet, planeFieldGradient,
    planeFieldDifference, map_add, map_sub, map_smul, fieldSymbol_at]
  simp [positionCharacter, eq_comm]

/-- The carried quadratic remainder has zero horizontal slope, in
the conserving diagonal convention of (6.17), p. 49. A unary node
cannot contract a two-leg input into a positive degree with fewer legs. -/
theorem quadraticRemainderWord_horizontal_hasDerivAt (w : Fin 2 → Leg) :
    HasDerivAt (fun t : ℝ => wordSymbol (quadraticRemainderWord w) (fun _ => 0)
      (conservingMomenta (horizontal t))) 0 0 := by
  let x := (w 0).1
  let y := (w 1).1
  let γ := (w 1).2
  have hp (u : ℝ) := horizontalFieldSymbol_hasDerivAt u 0 x (w 0).2
  have hr (u : ℝ) := horizontalFieldRemainder_hasDerivAt u 0 x y γ
  have h := ((hp (-1)).mul (hr 1)).sub ((hp 1).mul (hr (-1)))
  convert h using 1
  · funext t
    simp [wordSymbol, Matrix.det_fin_two, quadraticRemainderWord, conservingMomenta,
      horizontal, x, y, γ]
  · have hzero : fieldSymbol 0 (0, 0) (planeFieldQuadraticRemainder x y γ) = 0 :=
      horizontalFieldRemainder_zero 0 x y γ
    simp only [mul_zero, hzero, add_zero, sub_self]

end TiltedIsing.Impl.Reference.GMT17Printed
