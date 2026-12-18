-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryJets
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
public import TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondRemainderContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import all TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # The full unary all-slow quartic remainder

At conserving quartic momenta the onsite expression has the same symbol at
every momentum. Thus the all-slow preparation subtracts its value at zero
inside each inherited placement. This identity permits the absolute top
placement bound to control both parts with the same majorant.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The ordered external symbol, multilinear and alternating in the field slots. -/
noncomputable def wordSymbolMap {n : ℕ} (c : Fin n → Fin 4) (k : Fin n → Momentum) :
    PlaneField [⋀^Fin n]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => fieldSymbol (c i) (k i))

private theorem wordSymbolMap_apply {n : ℕ} (c : Fin n → Fin 4) (k : Fin n → Momentum)
    (F : Fin n → PlaneField) : wordSymbolMap c k F = wordSymbol F c k := rfl

private theorem wordSymbol_quartic_remainder (w : Fin 4 → Leg) (k : Fin 4 → Momentum) :
    (∑ j, wordSymbol (quarticRemainderWords w j) id k) =
      wordSymbol (fun i => planeFieldAt (w i)) id k -
        wordSymbol (fun i => planeFieldAt ((w 0).1, (w i).2)) id k := by
  simp only [← wordSymbolMap_apply]
  apply quarticRemainder_telescope_of_slotDifference (wordSymbolMap id k)
  intro i F G H hi hRest
  have hF : Function.update F i (G i - H i) = F := by rw [← hi, Function.update_eq_self]
  have hG : Function.update F i (G i) = G := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [Function.update_of_ne hj, (hRest j hj).1]
  have hH : Function.update F i (H i) = H := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [Function.update_of_ne hj, (hRest j hj).2]
  have he := (wordSymbolMap id k).toMultilinearMap.map_update_sub F i (G i) (H i)
  rw [hF, hG, hH] at he
  exact he

private theorem wordSymbol_quartic_onsite_torus (x : Position) (c : Fin 4 → Fin 4)
    (p : FreeMomenta 3) :
    wordSymbol (fun i => planeFieldAt (x, c i)) id (torusConservingMomenta id p) =
      wordSymbol (fun i => planeFieldAt (x, c i)) id 0 := by
  classical
  let k := torusConservingMomenta (id : Fin 4 → Fin 4) p
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if c i = j then 1 else 0
  have h (l : Fin 4 → Momentum) :
      wordSymbol (fun i => planeFieldAt (x, c i)) id l =
        (∏ j, positionCharacter (-l j) x) * M.det := by
    unfold wordSymbol
    rw [← Matrix.det_mul_row]
    congr 1
    ext i j
    simp only [Matrix.of_apply, fieldSymbol_at, id_eq, M]
    split_ifs <;> simp
  rw [h, h]
  have hz : positionCharacter (0 : Momentum) x = 1 := by simp [positionCharacter]
  simp only [Pi.zero_apply, neg_zero, hz, Finset.prod_const_one, one_mul]
  have hp := torusConserving_translationFactor (id : Fin 4 → Fin 4) p x
  rw [Finset.prod_mul_distrib, show (∏ i, fermiPhase ((id : Fin 4 → Fin 4) i) x) = 1 from
    fermiPhase_product x, one_mul] at hp
  rw [hp, one_mul]

private theorem prepareQuartic_point_symbol (b : ℂ) (w : Fin 4 → Leg)
    (p : FreeMomenta 3) :
    (remainderAt 1 b w).symbol 1 id (torusConservingMomenta id p) =
      b * (wordSymbol (fun i => planeFieldAt (w i)) id (torusConservingMomenta id p) -
        wordSymbol (fun i => planeFieldAt (w i)) id 0) := by
  rw [TreeWords.symbol, remainderAt, List.map_ofFn, List.sum_ofFn]
  change (∑ i : Fin 3, b * wordSymbol (quarticRemainderWords w i) id
    (torusConservingMomenta id p)) = _
  rw [← Finset.mul_sum]
  rw [wordSymbol_quartic_remainder, wordSymbol_quartic_onsite_torus]
  rw [show wordSymbol (fun i => planeFieldAt ((w 0).1, (w i).2)) id 0 =
    wordSymbol (fun i => planeFieldAt (w i)) id 0 from by
      unfold wordSymbol
      congr 1
      ext i j
      change fieldSymbol j 0 (planeFieldAt ((w 0).1, (w i).2)) =
        fieldSymbol j 0 (planeFieldAt ((w i).1, (w i).2))
      calc
        _ = if (w i).2 = j then (1 : ℂ) else 0 := by
          rw [fieldSymbol_at]
          simp [positionCharacter]
        _ = _ := by
          simpa only [neg_zero, show positionCharacter (0 : Momentum) (w i).1 = 1 by
            simp [positionCharacter]] using (fieldSymbol_at j 0 (w i).1 (w i).2).symm]

private theorem prepareWord_quartic_symbol_torus (z : ℝ) (M : WeightedWord) (p : FreeMomenta 3) :
    (prepareWord z M).symbol 1 id (torusConservingMomenta id p) =
      rescaleEven z 1 * (TreeWords.symbol [M] 1 id (torusConservingMomenta id p) -
        TreeWords.symbol [M] 1 id 0) := by
  classical
  obtain ⟨d, M⟩ := M
  by_cases hd : d = 1
  · subst d
    let k := torusConservingMomenta (id : Fin 4 → Fin 4) p
    let S := Fintype.piFinset fun i => (M.field i).support
    have hSum (l : Fin 4 → Momentum) :
        (∑ w ∈ S, (∏ i, M.field i (w i)) *
          wordSymbol (fun i => planeFieldAt (w i)) id l) =
          wordSymbol M.field id l := by
      have hu (i) : M.field i = ∑ a ∈ (M.field i).support, M.field i a • planeFieldAt a := by
        have h := (Finsupp.sum_single (M.field i)).symm
        unfold Finsupp.sum at h
        simpa only [planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using h
      let L := (wordSymbolMap id l).toMultilinearMap
      have hL : L M.field = ∑ w ∈ S, L (fun i => M.field i (w i) • planeFieldAt (w i)) := by
        have h := L.map_sum_finset (fun i a => M.field i a • planeFieldAt a)
          (fun i => (M.field i).support)
        calc
          _ = L (fun i => ∑ a ∈ (M.field i).support, M.field i a • planeFieldAt a) :=
            congrArg L (funext hu)
          _ = _ := h
      change _ = L M.field
      rw [hL]
      exact Finset.sum_congr rfl fun w _ => (L.map_smul_univ _ _).symm
    have hh :
        (prepareWord z ⟨1, M⟩).symbol 1 id k =
          ∑ w ∈ S, (remainderAt 1 (rescaleEven z 1 * M.weight * ∏ i, M.field i (w i)) w).symbol
            1 id k := by
      rw [prepareWord, TreeWords.symbol, list_sum_map_flatMap, Finset.sum_map_toList]
      rfl
    have hsingle (l : Fin 4 → Momentum) :
        TreeWords.symbol [⟨1, M⟩] 1 id l = M.weight * wordSymbol M.field id l := by
      simp [TreeWords.symbol]
    rw [hh, hsingle, hsingle]
    change (∑ w ∈ S, (remainderAt 1 (rescaleEven z 1 * M.weight * ∏ i, M.field i (w i)) w).symbol
      1 id (torusConservingMomenta id p)) = rescaleEven z 1 *
        (M.weight * wordSymbol M.field id k - M.weight * wordSymbol M.field id 0)
    simp_rw [prepareQuartic_point_symbol]
    change (∑ w ∈ S, (rescaleEven z 1 * M.weight * ∏ i, M.field i (w i)) *
      (wordSymbol (fun i => planeFieldAt (w i)) id k -
        wordSymbol (fun i => planeFieldAt (w i)) id 0)) = _
    simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hSum]
  · have hz (k : Fin 4 → Momentum) : TreeWords.symbol [⟨d, M⟩] 1 id k = 0 := by
      simp [TreeWords.symbol, hd]
    rw [hz, hz, sub_self, mul_zero, TreeWords.symbol]
    refine List.sum_eq_zero ?_
    intro u hu
    obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
    exact dite_eq_right (fun h => hd ((prepareWord_mem_degree hN).symm.trans h))

/-- At each inherited placement, the all-slow quartic prepares the original
conserving symbol by subtracting its constant value and applying the field
rescaling. This identity applies after all the signed top choices. -/
theorem secondUnarySlowWords_quartic_symbol_torus (a : ℝ) (s : ShellHistory 1)
    (τ : ShellTree 0) (x : Position) (p : τ.Positions 0) (k : FreeMomenta 3) :
    let P := τ.words a 0 (s ∘ Fin.castSucc) x p
    (secondUnarySlowWords a s τ x p).symbol 1 id (torusConservingMomenta id k) =
      rescaleEven (s (Fin.last 1)).2 1 *
        (P.symbol 1 id (torusConservingMomenta id k) - P.symbol 1 id 0) := by
  intro P
  let z := (s (Fin.last 1)).2
  change TreeWords.symbol (P.flatMap (prepareWord z)) 1 id (torusConservingMomenta id k) = _
  induction P with
  | nil => simp [TreeWords.symbol]
  | cons M P ih =>
    rw [List.flatMap_cons, TreeWords.symbol_append_eq, prepareWord_quartic_symbol_torus z M k, ih]
    rw [show (M :: P) = [M] ++ P from rfl, TreeWords.symbol_append_eq, TreeWords.symbol_append_eq]
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
