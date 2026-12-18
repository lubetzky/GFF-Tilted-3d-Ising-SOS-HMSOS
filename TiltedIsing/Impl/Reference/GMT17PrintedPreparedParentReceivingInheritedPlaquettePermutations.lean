-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquettePrinted
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticTable
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquettePrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePrintedTwoLeg
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePacketSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRetainedOrder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBlockSwap
import TiltedIsing.Impl.Reference.GMT17PrintedSecondKineticCoefficient
import Mathlib.Tactic

/-! # Matching the two orders of a single fast pair to its printed complement -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem plaquetteFastFirst (e : Fin 2 ↪ Fin 4) :
    let E := oneContourIndex 1
    let A : PlaneWickDatum 1 0 := ⟨fun _ => 1, e.trans E.symm.toEmbedding, fun _ => (0, 0)⟩
    ∃ σ : Equiv.Perm (Fin 4), (∀ i : Fin 2, σ (Fin.natAdd 2 i) = e i) ∧
      (∀ i : Fin 2, σ (Fin.castAdd 2 i) =
        E ((planeInternalSlots A).get (Fin.cast (printedPlaquette_fast_length A.external).symm i))) ∧
      (Equiv.Perm.sign σ : ℂ) = planeExternalSign A := by
  intro E A
  obtain ⟨σ, hR, hF, hS⟩ := printedPreparedBare_fastFirstShuffle A
  have hl : (planeInternalSlots A).length = 2 := printedPlaquette_fast_length A.external
  let h : (planeInternalSlots A).length + 2 = 4 := congrArg (· + 2) hl
  let ρ := (finCongr h).permCongr σ
  have hGet (i : Fin 4) :
      E ((planeSlots A.degree).get (Fin.cast ((barePrinted_slotLength A).trans h).symm i)) = i := by
    fin_cases i <;> rfl
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro i
    have hh := congrArg E (hR i)
    have hc : Fin.cast h.symm (Fin.natAdd 2 i) = Fin.natAdd (planeInternalSlots A).length i := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, hl]
    change ρ (Fin.natAdd 2 i) = _
    rw [← hGet (ρ (Fin.natAdd 2 i))]
    simpa only [ρ, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
      Fin.cast_cast, hc, A, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply] using hh
  · intro i
    have hc : Fin.cast h.symm (Fin.castAdd 2 i) =
        Fin.castAdd 2 (Fin.cast hl.symm i) := rfl
    have hh := congrArg E (hF (Fin.cast hl.symm i))
    rw [← hGet (ρ (Fin.castAdd 2 i))]
    simpa only [ρ, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
      Fin.cast_cast, hc] using hh
  · change (Equiv.Perm.sign ((finCongr h).permCongr σ) : ℂ) = _
    rw [Equiv.Perm.sign_permCongr]
    exact hS

/-- Regroup the full fast-first permutation by its ordered retained
embedding. Exchanging the two fast slots reverses the permutation sign
and the skew covariance, giving precisely two copies of the printed pair. -/
theorem printedPlaquette_skewPair_eq_retained (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (G : Fin 2 → Fin 4 → ℂ) :
    (1 / 2 : ℂ) * (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (planeSecondPhysicalLine z (plaquetteOffset (σ 0) - plaquetteOffset (σ 1)) *
        (G 0 (σ 2) * G 1 (σ 3)))) =
      ∑ e : PrintedPlaquetteRetained, printedPlaquetteFastPairWeight z e *
        ∏ i, G i (e i).2 := by
  classical
  let E := oneContourIndex 1
  let B : (Fin 2 ↪ Fin 4) ≃ PrintedPlaquetteRetained :=
    Equiv.embeddingCongr (Equiv.refl (Fin 2)) E.symm
  let P (u v : Fin 4) := planeSecondPhysicalLine z (plaquetteOffset u - plaquetteOffset v)
  let F (σ : Equiv.Perm (Fin 4)) := P (σ 0) (σ 1) * (G 0 (σ 2) * G 1 (σ 3))
  choose L hR hFast hSign using plaquetteFastFirst
  change (1 / 2 : ℂ) * (∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ) = _
  rw [printedPreparedBare_sum_by_retainedEmbedding_of_lift (f := 2) (n := 2) L hR F, Finset.mul_sum]
  apply Fintype.sum_equiv B
  intro e
  let A : PlaneWickDatum 1 0 := ⟨fun _ => 1, B e, fun _ => (0, 0)⟩
  have hBe (i : Fin 2) : (B e i).2 = e i := rfl
  have hσ0 (u : Equiv.Perm (Fin 2)) : (L e * extendBareFastOrder (n := 2) u) 0 = L e (Fin.castAdd 2 (u 0)) :=
    congrArg (L e) (extendBareFastOrder_fast (n := 2) u 0)
  have hσ1 (u : Equiv.Perm (Fin 2)) : (L e * extendBareFastOrder (n := 2) u) 1 = L e (Fin.castAdd 2 (u 1)) :=
    congrArg (L e) (extendBareFastOrder_fast (n := 2) u 1)
  have hσ2 (u : Equiv.Perm (Fin 2)) : (L e * extendBareFastOrder (n := 2) u) 2 = e 0 :=
    (congrArg (L e) (extendBareFastOrder_external (n := 2) u 0)).trans (hR e 0)
  have hσ3 (u : Equiv.Perm (Fin 2)) : (L e * extendBareFastOrder (n := 2) u) 3 = e 1 :=
    (congrArg (L e) (extendBareFastOrder_external (n := 2) u 1)).trans (hR e 1)
  have hskew (u v) : P v u = -P u v := by
    change planeSecondPhysicalLine z (plaquetteOffset v - plaquetteOffset u) = _
    rw [← neg_sub, planeSecondPhysicalLine_neg hz]
  simp only [F, hσ0, hσ1, hσ2, hσ3]
  rw [sum_perm_two, Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
  rw [hskew (L e (Fin.castAdd 2 (0 : Fin 2))) (L e (Fin.castAdd 2 (1 : Fin 2)))]
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp (printedPlaquette_fast_length (B e))
  have hx : L e (Fin.castAdd 2 (0 : Fin 2)) = x.2 := by
    have h := hFast e 0
    change L e (Fin.castAdd 2 (0 : Fin 2)) = E ((planeInternalSlots A).get _) at h
    have hh := congrArg (fun l : List (PlaneSlot A.degree) => l[0]?) hxy
    rw [List.getElem?_eq_getElem (by simp [hxy])] at hh
    exact h.trans (congrArg E (Option.some.inj hh))
  have hy : L e (Fin.castAdd 2 (1 : Fin 2)) = y.2 := by
    have h := hFast e 1
    change L e (Fin.castAdd 2 (1 : Fin 2)) = E ((planeInternalSlots A).get _) at h
    have hh := congrArg (fun l : List (PlaneSlot A.degree) => l[1]?) hxy
    rw [List.getElem?_eq_getElem (by simp [hxy])] at hh
    exact h.trans (congrArg E (Option.some.inj hh))
  change _ = (planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 1 z) Sigma.fst
    (planeInternalSlots A) (fun u => bareFieldAt (plaquetteOffset u.2))) * ∏ i, G i (B e i).2
  rw [show planeInternalSlots A = [x, y] from hxy, groupedPfaffian_one_pair]
  change _ = _ * planeFieldCovariance (planeCovariance 1 z)
    (bareFieldAt (plaquetteOffset x.2)) (bareFieldAt (plaquetteOffset y.2)) * _
  have hsg : (Equiv.Perm.sign (L e) : ℂ) = planeExternalSign A := hSign e
  rw [secondCovariance_bareFieldAt, hx, hy, hsg]
  simp only [Fin.prod_univ_two, hBe]
  dsimp only [P]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
