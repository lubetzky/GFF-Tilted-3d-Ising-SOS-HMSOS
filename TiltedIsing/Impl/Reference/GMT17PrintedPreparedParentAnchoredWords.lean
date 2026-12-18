-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryQuarticSeries
import TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability
import Mathlib.Tactic

/-! # Signed anchor sums of the actual printed external fields -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem torusPairing_finset_sum {I : Type*} {j n : ℕ}
    (q : Probe j (n + 1)) (S : Finset I) (F : I → (Fin (n + 1) → Momentum) → ℂ)
    (hF : ∀ i ∈ S, Continuous (F i)) :
    torusPairing q (fun k => ∑ i ∈ S, F i k) = ∑ i ∈ S, torusPairing q (F i) := by
  let w (p : FreeMomenta n) :=
    ∏ i, (q.packet i).density (torusConservingMomenta q.color p i)
  let f (i : I) (p : FreeMomenta n) := F i (torusConservingMomenta q.color p) * w p
  have hf (i) (hi : i ∈ S) : Integrable (f i) := integrable_torusTest_of_continuous q (hF i hi)
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹
  change c * (∫ p : FreeMomenta n, _) = ∑ i ∈ S, c * ∫ p, f i p
  rw [← Finset.mul_sum, ← integral_finsetSum _ hf]
  apply congrArg (c * ·)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => Finset.sum_mul _ _ _

private theorem torusPairing_const_mul {j n : ℕ} (q : Probe j (n + 1))
    (a : ℂ) (F : (Fin (n + 1) → Momentum) → ℂ) :
    torusPairing q (fun k => a * F k) = a * torusPairing q F := by
  unfold torusPairing
  simp only [mul_assoc, integral_const_mul]
  ring

private theorem fermiPhase_prod {n : ℕ} (c : Fin n → Fin 4) (t : Position) :
    (∏ i, fermiPhase (c i) t) = positionCharacter (∑ i, fermiPoint (c i)) t := by
  classical
  have h (S : Finset (Fin n)) :
      (∏ i ∈ S, fermiPhase (c i) t) = positionCharacter (∑ i ∈ S, fermiPoint (c i)) t := by
    induction S using Finset.induction_on with
    | empty => simp [positionCharacter]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, preparedParent_positionCharacter_add_momentum]
      rfl
  exact h Finset.univ

private theorem preparedParent_pointWord_hasSum_anchors {j n : ℕ}
    (q : Probe j (n + 1)) (v : Fin (n + 1) → Leg) :
    HasSum (fun t : Position => wordTest q (fun i => printedFieldTranslate t (planeFieldAt (v i))))
      (torusPairing q (wordSymbol (fun i => planeFieldAt (v i)) q.color)) := by
  classical
  let x (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) := (v (σ i)).1
  let F (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1) → Momentum) :=
    if ∀ i, (v (σ i)).2 = q.color i then
      (Equiv.Perm.sign σ : ℂ) * ∏ i, positionCharacter (-k i) (x σ i)
    else 0
  have hF (σ) : Continuous (F σ) := by
    unfold F
    split_ifs
    · apply Continuous.const_mul
      exact continuous_finset_prod _ fun i _ => by
        have h := continuous_fieldSymbol (v (σ i)).2 (planeFieldAt (v (σ i)))
        simpa [fieldSymbol, planeFieldAt, x, Function.comp_def] using h.comp (continuous_apply i)
    · exact continuous_const
  have hsymbol (k) : wordSymbol (fun i => planeFieldAt (v i)) q.color k = ∑ σ, F σ k := by
    simp only [wordSymbol, Matrix.det_apply', Matrix.of_apply, fieldSymbol,
      planeFieldAt, Finsupp.linearCombination_single, one_smul]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : ∀ i, (v (σ i)).2 = q.color i
    · simp [F, x, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
      simp [F, h]
  have hat (i : Fin (n + 1)) (u : Leg) (t : Position) :
      fieldTest q i (printedFieldTranslate t (planeFieldAt u)) =
        fermiPhase u.2 t * (if u.2 = q.color i then packetAt (q.packet i) (u.1 + t) else 0) := by
    rw [printedFieldTranslate_at, map_smul, smul_eq_mul]
    simp only [fieldTest, planeFieldAt, Finsupp.linearCombination_single, one_smul]
  have hterm (σ : Equiv.Perm (Fin (n + 1))) :
      HasSum (fun t : Position =>
        (Equiv.Perm.sign σ : ℂ) *
          ∏ i, fieldTest q i (printedFieldTranslate t (planeFieldAt (v (σ i)))))
        (torusPairing q (F σ)) := by
    by_cases h : ∀ i, (v (σ i)).2 = q.color i
    · simp only [F, ite_eq_left h, torusPairing_const_mul]
      refine ((preparedParent_torusPairing_hasSum_anchors q (x σ)).mul_left
        (Equiv.Perm.sign σ : ℂ)).congr_fun fun t => ?_
      simp only [hat, h, ite_true, Finset.prod_mul_distrib, fermiPhase_prod, x]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hz (t : Position) :
          fieldTest q i (printedFieldTranslate t (planeFieldAt (v (σ i)))) = 0 := by
        simp only [hat, ite_eq_right hi, mul_zero]
      simp only [F, ite_eq_right h, torusPairing, zero_mul, integral_zero, mul_zero]
      exact (show HasSum (fun _ : Position => (0 : ℂ)) 0 from hasSum_zero).congr_fun fun t => by
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz t), mul_zero]
  rw [show wordSymbol (fun i => planeFieldAt (v i)) q.color = fun k => ∑ σ, F σ k from funext hsymbol,
    torusPairing_finset_sum q Finset.univ F (fun σ _ => hF σ)]
  exact (hasSum_sum (s := Finset.univ) fun σ _ => hterm σ).congr_fun fun t => by
    simp only [wordTest, Matrix.det_apply', Matrix.of_apply]

private theorem word_eq_sum_points {n : ℕ}
    (L : MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ) (F : Fin n → PlaneField) :
    L F = ∑ v ∈ Fintype.piFinset (fun i => (F i).support),
      (∏ i, F i (v i)) * L (fun i => planeFieldAt (v i)) := by
  classical
  have hf (i) : F i = ∑ u ∈ (F i).support, F i u • planeFieldAt u := by
    have h := (Finsupp.sum_single (F i)).symm
    unfold Finsupp.sum at h
    simpa only [planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using h
  calc
    _ = L (fun i => ∑ u ∈ (F i).support, F i u • planeFieldAt u) := congrArg L (funext hf)
    _ = _ := by rw [L.map_sum_finset]; simp only [L.map_smul_univ, smul_eq_mul]

/-- Restore the anchor of any finite printed word. The determinant keeps
the original retained order, including the signed stencils on its fields. -/
theorem preparedParent_wordTest_hasSum_anchors {j n : ℕ}
    (q : Probe j (n + 1)) (F : Fin (n + 1) → PlaneField) :
    HasSum (fun t : Position => wordTest q (fun i => printedFieldTranslate t (F i)))
      (torusPairing q (wordSymbol F q.color)) := by
  classical
  let S := Fintype.piFinset (fun i => (F i).support)
  let a (v : Fin (n + 1) → Leg) := ∏ i, F i (v i)
  let B (v : Fin (n + 1) → Leg) := wordSymbol (fun i => planeFieldAt (v i)) q.color
  let L (t : Position) : MultilinearMap ℂ (fun _ : Fin (n + 1) => PlaneField) ℂ :=
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => (fieldTest q i).comp
      (printedFieldTranslate t))).toMultilinearMap
  have hB (k) : wordSymbol F q.color k = ∑ v ∈ S, a v * B v k :=
    word_eq_sum_points (wordSymbolMap q.color k).toMultilinearMap F
  rw [show wordSymbol F q.color = fun k => ∑ v ∈ S, a v * B v k from funext hB,
    torusPairing_finset_sum q S _ (fun v _ => (continuous_wordSymbol _ _).const_mul _)]
  simp_rw [torusPairing_const_mul]
  refine (hasSum_sum (s := S) fun v _ =>
    (preparedParent_pointWord_hasSum_anchors q v).mul_left (a v)).congr_fun fun t => ?_
  exact word_eq_sum_points (L t) F

/-- Test the degree of a finite printed polynomial after restoring a
physical translation of all its retained fields. -/
@[expose] noncomputable def TreeWords.anchorTest (P : TreeWords) {j d : ℕ}
    (q : Probe j (2 * (d + 1))) (t : Position) : ℂ :=
  P.read fun u => if h : u.1 = d then
    wordTest q (fun i => printedFieldTranslate t ((h ▸ u.2) i)) else 0

/-- Fourier pairing with the periodic conserving condition equals the
signed anchor sum of the finite polynomial at its original relative placement. -/
theorem TreeWords.hasSum_anchorTest (P : TreeWords) {j d : ℕ}
    (q : Probe j (2 * (d + 1))) :
    HasSum (P.anchorTest q) (torusPairing q (P.symbol d q.color)) := by
  classical
  let f (M : WeightedWord) (k : Fin (2 * (d + 1)) → Momentum) :=
    if h : M.1 = d then M.2.weight * wordSymbol (h ▸ M.2.field) q.color k else 0
  have hf (M : WeightedWord) : Continuous (f M) := by
    unfold f
    split
    · exact (continuous_wordSymbol _ _).const_mul _
    · exact continuous_const
  have he (k) : P.symbol d q.color k = ∑ i : Fin P.length, f (P.get i) k :=
    P.sumWords_eq_sum_get (fun M => f M k)
  have ht : @torusPairing j (2 * d + 1) q (P.symbol d q.color) =
      ∑ i : Fin P.length, @torusPairing j (2 * d + 1) q (f (P.get i)) := calc
    _ = @torusPairing j (2 * d + 1) q (fun k => ∑ i : Fin P.length, f (P.get i) k) :=
      congrArg (@torusPairing j (2 * d + 1) q) (funext he)
    _ = _ := torusPairing_finset_sum (n := 2 * d + 1) q Finset.univ
      (fun i : Fin P.length => f (P.get i)) (fun i _ => hf (P.get i))
  change HasSum _ (@torusPairing j (2 * d + 1) q (P.symbol d q.color))
  rw [ht]
  have hterm (M : WeightedWord) : HasSum
      (fun t : Position => M.2.weight * (if h : M.1 = d then
        wordTest q (fun i => printedFieldTranslate t ((h ▸ M.2.field) i)) else 0))
      (@torusPairing j (2 * d + 1) q (f M)) := by
    obtain ⟨k, M⟩ := M
    by_cases h : k = d
    · subst k
      simp only [f, Sigma.fst, Sigma.snd, dite_true]
      have hh := torusPairing_const_mul (n := 2 * d + 1) q M.weight (wordSymbol M.field q.color)
      exact hh.symm ▸ (preparedParent_wordTest_hasSum_anchors (n := 2 * d + 1) q
        M.field).mul_left M.weight
    · simp only [f, Sigma.fst, h, dite_false, torusPairing, zero_mul, integral_zero, mul_zero]
      exact hasSum_zero
  exact (hasSum_sum (s := Finset.univ) fun i _ => hterm (P.get i)).congr_fun fun t =>
    P.read_eq_sum_get _

end TiltedIsing.Impl.Reference.GMT17Printed
