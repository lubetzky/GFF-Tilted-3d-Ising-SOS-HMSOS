-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourPositions
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourSummability
import Mathlib.Tactic

/-! # Canonical relative-coordinate sums at the bare shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- After imposing the output root and the fixed contour placements, the
canonical sum has a finite outer sum over the retained slots and colors. -/
theorem planeTopContour_tsum_eq_relative {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hw : ∀ w, (w 0).1 ≠ 0 → weight w = 0)
    (hs : Summable (fun q : PlaneTopContourDatum degree m =>
      planeTopContourTerm C offset weight (fun _ => 1) q)) :
    (∑' q : PlaneTopContourDatum degree m, planeTopContourTerm C offset weight (fun _ => 1) q) =
      ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot degree, ∑' t : Fin s → Position,
        ∑ c : PlaneSlot degree → Fin 4,
          planeTopContourTerm C offset weight (fun _ => 1)
            (⟨fun b => (planeTopRelativePositions offset (e 0) t b, c b), e⟩ :
              PlaneTopContourDatum degree m) := by
  classical
  let F := planeTopContourTerm C offset weight (fun _ => 1)
  let S : Set (PlaneTopContourDatum degree m) := {q |
    (planeTopContourOutput q 0).1 = 0 ∧
      ∃ a : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = a b.1 + offset b}
  let E := planeTopRelativeContourEquiv (m := m) offset
  have hS : ∀ q ∉ S, F q = 0 := planeTopContourTerm_zero_off_rooted C offset weight hw
  have hF : (∑' q, F q) = ∑' q : S, F q.val := by
    rw [tsum_subtype]
    exact tsum_congr fun q => by
      by_cases hq : q ∈ S
      · rw [Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq, hS q hq]
  let G (u : (Fin (2 * (m + 1)) ↪ PlaneSlot degree) ×
      ((Fin s → Position) × (PlaneSlot degree → Fin 4))) := F (E (u.1, u.2.2, u.2.1)).val
  let I := (Equiv.refl (Fin (2 * (m + 1)) ↪ PlaneSlot degree)).prodCongr
    (Equiv.prodComm (Fin s → Position) (PlaneSlot degree → Fin 4))
  have hG : Summable G :=
    (I.trans E).summable_iff.mpr (hs.subtype S)
  rw [hF]
  have hE : (∑' u, G u) = ∑' q : S, F q.val :=
    (I.trans E).tsum_eq (fun q => F q.val)
  rw [← hE]
  rw [hG.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro e _
  have hg : Summable (fun u => G (e, u)) := hG.prod_factor e
  rw [hg.tsum_prod]
  exact tsum_congr fun t => tsum_fintype _

/-- Independent fast colors on a four-slot complement restore a product
of two original-field covariances. -/
theorem planeTopDoublePair_fullColorSum {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (slots : Fin n ⊕ Fin 4 ≃ α) (pos : α → Position) (weight : (Fin n → Fin 4) → ℂ) :
    let a := slots (Sum.inr 0)
    let b := slots (Sum.inr 1)
    let c := slots (Sum.inr 2)
    let d := slots (Sum.inr 3)
    (∑ color : α → Fin 4,
      weight (fun i => color (slots (Sum.inl i))) *
        (∏ j, constantSiteVector (pos j) (color j)) *
        (planeCovariance 0 0 (pos a, color a) (pos b, color b) *
          planeCovariance 0 0 (pos c, color c) (pos d, color d))) =
    (∑ color : Fin n → Fin 4, weight color *
      ∏ i, constantSiteVector (pos (slots (Sum.inl i))) (color i)) *
      (planeTopPhysicalLine (pos a - pos b) * planeTopPhysicalLine (pos c - pos d)) := by
  classical
  intro a b c d
  let E₄ : (Fin 4 → Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun f => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  let E := ((Equiv.arrowCongr slots.symm (Equiv.refl (Fin 4))).trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin 4) (Fin 4))).trans
    ((Equiv.refl (Fin n → Fin 4)).prodCongr E₄)
  let F (color : Fin n → Fin 4) := weight color *
    ∏ i, constantSiteVector (pos (slots (Sum.inl i))) (color i)
  let H (i j k l : Fin 4) :=
    (constantSiteVector (pos a) i * constantSiteVector (pos b) j *
      planeCovariance 0 0 (pos a, i) (pos b, j)) *
    (constantSiteVector (pos c) k * constantSiteVector (pos d) l *
      planeCovariance 0 0 (pos c, k) (pos d, l))
  calc
    _ = ∑ p : (Fin n → Fin 4) × (Fin 4 × Fin 4 × Fin 4 × Fin 4),
        F p.1 * H p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
      apply Fintype.sum_equiv E
      intro color
      have hprod := Fintype.prod_equiv slots
        (fun a => constantSiteVector (pos (slots a)) (color (slots a)))
        (fun a => constantSiteVector (pos a) (color a)) (fun _ => rfl)
      rw [Fintype.prod_sum_type, Fin.prod_univ_four] at hprod
      rw [← hprod]
      change _ = F (fun i => color (slots (Sum.inl i))) *
        H (color a) (color b) (color c) (color d)
      dsimp only [F, H, a, b, c, d]
      ring
    _ = (∑ c, F c) * (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, H i j k l) := by
      simp only [Fintype.sum_prod_type]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by rw [show (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, H i j k l) =
      planeTopPhysicalLine (pos a - pos b) * planeTopPhysicalLine (pos c - pos d) from
        planeTopFastDoublePairColorSum (pos a) (pos b) (pos c) (pos d)]

end TiltedIsing.Impl.Reference.GMT17Native
