-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchOrderedIntegral
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPreparedFourierTest
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import Mathlib.Tactic

/-! # Restore the multilinear child response from the point pairings -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem hasSum_fieldMultilinear_of_pointTests {X : Type*} {n : ℕ}
    (F : X → MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ)
    (G : MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ)
    (h : ∀ u : Fin n → Leg, HasSum (fun x => F x (planeFieldAt ∘ u)) (G (planeFieldAt ∘ u)))
    (V : Fin n → PlaneField) : HasSum (fun x => F x V) (G V) := by
  rw [fieldMultilinear_eq_sum_at G V]
  refine (hasSum_sum (s := Fintype.piFinset fun i => (V i).support)
    (fun u _ => (h u).mul_left (∏ i, V i (u i)))).congr_fun fun x => ?_
  exact fieldMultilinear_eq_sum_at (F x) V

/-- At a fixed outgoing momentum and retained embedding, the complete
receiving translation defines a sum of the routed Fourier multilinear
maps. The sum over incoming colours restores an arbitrary incoming
field, and the map changes slot coordinates back to the original word. -/
theorem printedBranchOrderedResponse_hasSum_fourierMaps {s d J : ℕ} (hJ : 1 ≤ J)
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (D : PlaneWickDatum (s + 2) d)
    (r : Fin (s + 2)) (v : {b : PlaneSlot D.degree // b.1 ≠ r} → Leg)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (J + 1)) :
    let n := 2 * D.degree r + 1
    let U := {b : PlaneSlot D.degree // b.1 = r}
    let I := Fin (pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D)).length
    let T (u : Fin (n + 1) → Leg) :=
      parentOrderedSymbol (dressedLine J z)
        (fun b => planeFieldAt (secondParentInsertPointChild r
          (fun b => if h : b.1 ≠ r then v ⟨b, h⟩ else 0) u b)) D.external γ k
    ∃ (E : Fin (n + 1) ≃ U)
      (e : (U → Fin 4) → I → (Fin (n + 1) ≃ U))
      (m : (U → Fin 4) → I → ℕ)
      (K : ∀ c i, FreeMomenta (m c i) → FreeMomenta n)
      (g : ∀ c i, FreeMomenta (m c i) → ℂ)
      (hK : ∀ c i, Measurable (K c i))
      (hg : ∀ c i, Integrable (g c i)),
      (∀ c i p, g c i p ≠ 0 →
        ∀ b, torusConservingMomenta (c ∘ e c i) (K c i p) b ∈ allowedModes J) ∧
      let R (c : U → Fin 4) (i : I) :=
        let a := c ∘ e c i
        let P := torusConservingMomenta a ∘ K c i
        (printedBranchFourierResponse volume a P ((printedBranchConservingTuple_measurable a).comp (hK c i))
          (g c i) (hg c i)).domDomCongr ((e c i).trans E.symm)
      ∀ V, HasSum (fun x : Position => secondChildTranslationMultilinear (D.degree r) T x V)
        (planeExternalSign D * ∑ c : U → Fin 4, ∑ i : I, R c i V) := by
  classical
  intro n U I T
  let E : Fin (n + 1) ≃ U :=
    { toFun := fun i => ⟨⟨r, i⟩, rfl⟩
      invFun := fun i => (show Fin (2 * (D.degree r + 1)) from i.property ▸ i.val.2)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i, j⟩, h⟩
        change i = r at h
        subst i
        rfl }
  choose e m K g hK hg hs hTest using
    fun c : U → Fin 4 => printedBranchOrderedPoint_hasSum_fourierIntegrals hJ z hz D r v c γ k hk
  refine ⟨E, e, m, K, g, hK, hg, hs, ?_⟩
  intro R V
  have hR (c : U → Fin 4) (i : I) (u : Fin (n + 1) → Leg) :
      R c i (planeFieldAt ∘ u) =
        ∫ p, (∏ b, if (u (E.symm (e c i b))).2 = c (e c i b) then
          positionCharacter (-(torusConservingMomenta (c ∘ e c i) (K c i p) b))
            (u (E.symm (e c i b))).1 else 0) * g c i p := by
    simp only [R, MultilinearMap.domDomCongr_apply, printedBranchFourierResponse_apply,
      Function.comp_apply, Equiv.trans_apply, fieldSymbol_point]
    apply integral_congr_ae
    refine ae_of_all _ fun p => congrArg (· * g c i p) ?_
    apply Finset.prod_congr rfl
    intro b _
    by_cases h : (u (E.symm (e c i b))).2 = c (e c i b) <;> simp [h]
  let F (x : Position) := secondChildTranslationMultilinear (D.degree r) T x
  let L := (planeExternalSign D) • ∑ c : U → Fin 4, ∑ i : I, R c i
  have hL : L V = planeExternalSign D * ∑ c : U → Fin 4, ∑ i : I, R c i V := by
    simp only [L, smul_apply, smul_eq_mul, sum_apply]
  change HasSum (fun x => F x V) (planeExternalSign D * ∑ c : U → Fin 4, ∑ i : I, R c i V)
  rw [← hL]
  apply hasSum_fieldMultilinear_of_pointTests F L
  intro u
  let c (b : U) := (u (E.symm b)).2
  let y (b : U) := (u (E.symm b)).1
  have ht (a : U → Fin 4) (i : I) (hne : a ≠ c) : R a i (planeFieldAt ∘ u) = 0 := by
    classical
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    let l := (e a i).symm b
    have hl : (e a i) l = b := (e a i).apply_symm_apply b
    rw [hR]
    have hzero (p : FreeMomenta (m a i)) :
        (∏ b, if (u (E.symm (e a i b))).2 = a (e a i b) then
          positionCharacter (-(torusConservingMomenta (a ∘ e a i) (K a i p) b))
            (u (E.symm (e a i b))).1 else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      rw [hl, ite_eq_right (Ne.symm hb)]
    simp only [hzero, zero_mul, integral_zero]
  have hValue : L (planeFieldAt ∘ u) =
      planeExternalSign D * ∑ i : I,
        ∫ p, (∏ b, positionCharacter (-(torusConservingMomenta (c ∘ e c i) (K c i p) b))
          (y (e c i b))) * g c i p := by
    simp only [L, smul_apply, smul_eq_mul, sum_apply]
    rw [Finset.sum_eq_single c (fun a _ ha => Finset.sum_eq_zero fun i _ => ht a i ha)
      (fun h => False.elim (h (Finset.mem_univ c)))]
    simp only [hR, c, y, eq_self, ite_true]
  rw [hValue]
  refine (hTest c y).congr_fun fun x => ?_
  change secondChildTranslationMultilinear (D.degree r) T x (fun i => planeFieldAt (u i)) = _
  rw [secondChildTranslationMultilinear_at (D.degree r) T u x]
  let B := printedBranchInsertLegs r v c y
  have hphase : (∏ i, fermiPhase (u i).2 x) = ∏ b : U, fermiPhase (c b) x :=
    Fintype.prod_equiv E _ _ fun i => by simp [c]
  have hleg (b : PlaneSlot D.degree) :
      secondParentInsertPointChild r (fun b => if h : b.1 ≠ r then v ⟨b, h⟩ else 0)
        (translateResolvedWord u x) b = secondParentTranslateChild B r x b := by
    obtain ⟨i, j⟩ := b
    by_cases h : i = r
    · subst i
      simp [B, c, y, E, printedBranchInsertLegs, secondParentInsertPointChild,
        secondParentTranslateChild, translateResolvedWord]
    · simp [B, printedBranchInsertLegs, secondParentInsertPointChild, secondParentTranslateChild, h]
  unfold translatedChildTerm
  rw [hphase]
  simp only [T, hleg, B]
  congr 1

end TiltedIsing.Impl.Reference.GMT17Printed
