-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowMask
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity
import Mathlib.Tactic

/-! # The actual clipped coefficient on ordered contour words -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster GMT20Parameters
open scoped ENNReal

/-- The regulated bare plaquettes and higher contours before extracting
the individual Majorana and charged coefficients. -/
abbrev TopFiniteContour (n : ℕ) :=
  Site n ⊕ (Bool × Site n × Fin (side n + 1))

def topFiniteContourDegree {n : ℕ} : TopFiniteContour n → ℕ
  | .inl _ => 4
  | .inr (_, _, k) => 2 * k.val

def topFiniteContourSite {n : ℕ} (t : TopFiniteContour n) :
    Fin (topFiniteContourDegree t) → Position :=
  match t with
  | .inl x => fun b => liftSite x + plaquetteOffset b
  | .inr (dir, x, k) => fun b => liftSite x + contourOffset dir k.val b

noncomputable def topFiniteContourActivity {n : ℕ} (v : ℝ) : TopFiniteContour n → ℂ
  | .inl _ => 2 * plaquetteActivity v
  | .inr (dir, x, k) =>
    if 3 ≤ k.val ∧ countContour dir k.val x then
      (-1 : ℂ) ^ k.val * contourActivity n k.val (plaquetteActivity v) * bondPrefactor dir ^ k.val
    else 0

noncomputable def topFiniteContourWord {n : ℕ} (v : ℝ) (t : TopFiniteContour n) :
    Algebra (2 * pairCount n) :=
  topFiniteContourActivity v t • ExteriorAlgebra.ιMulti ℂ (topFiniteContourDegree t)
    (fun i => chargedBareLeg n (topFiniteContourSite t i))

noncomputable def topFiniteContourSupport {n : ℕ} (t : TopFiniteContour n) :
    Finset (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)) :=
  Finset.univ.image fun i => taylorTorusPoint (side n : ℝ) (realPosition (topFiniteContourSite t i))

private theorem topFiniteContour_repr_support {n : ℕ} (v : ℝ) (t : TopFiniteContour n)
    (T : Finset (Fin (2 * (2 * pairCount n))))
    (hT : (monomialBasis (2 * pairCount n)).repr (topFiniteContourWord v t) T ≠ 0) :
    T.image (nativeGeneratorPosition n) = topFiniteContourSupport t := by
  rw [topFiniteContourWord, map_smul, Finsupp.smul_apply, smul_eq_mul,
    ← Module.Basis.coord_apply] at hT
  exact chargedBareWord_positionSupport_eq n _ T (right_ne_zero_of_mul hT)

private theorem topFiniteContour_large_sum (n : ℕ) (v : ℝ) (b : Bool) (x : Site n) :
    (∑ k : Fin (side n + 1), topFiniteContourWord v (.inr (b, x, k))) =
      ∑ k ∈ Finset.Icc 3 (side n),
        nativeChargedInput n (if countContour b k x then contourVertex n v b k (liftSite x) else 0) := by
  classical
  let F (k : ℕ) := if 3 ≤ k then
    nativeChargedInput n (if countContour b k x then contourVertex n v b k (liftSite x) else 0)
    else 0
  calc
    _ = ∑ k : Fin (side n + 1), F k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [F, topFiniteContourWord, topFiniteContourActivity, topFiniteContourDegree,
        topFiniteContourSite]
      by_cases h₃ : 3 ≤ k.val
      · by_cases hb : countContour b k.val x
        · simp only [h₃, hb, and_self, ite_true, contourVertex, map_smul, nativeChargedInput_map_word]
          rfl
        · simp [h₃, hb]
      · simp [h₃]
    _ = ∑ k ∈ Finset.range (side n + 1), F k := Fin.sum_univ_eq_sum_range _ _
    _ = _ := by
      symm
      calc
        _ = ∑ k ∈ Finset.Icc 3 (side n), F k :=
          Finset.sum_congr rfl fun k hk => by simp [F, (Finset.mem_Icc.mp hk).1]
        _ = _ := Finset.sum_subset
          (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
          (fun k hk h3 => by
            have hlt := Finset.mem_range.mp hk
            have hl : ¬ 3 ≤ k := fun h => h3 (Finset.mem_Icc.mpr ⟨h, Nat.le_of_lt_succ hlt⟩)
            simp [F, hl])

/-- In the finite-period bare potential the decomposition into these
charged words is exact, including the full-cycle coefficient. -/
theorem nativeChargedInput_bare_eq_topFiniteContour_sum (n : ℕ) (v : ℝ) :
    nativeChargedInput n (barePotential n v) = ∑ t : TopFiniteContour n, topFiniteContourWord v t := by
  classical
  rw [Fintype.sum_sum_type, barePotential, bareHigher]
  simp only [map_add, map_smul, map_sum, Finset.smul_sum]
  have hleft : (∑ x : Site n, topFiniteContourWord v (.inl x)) =
      ∑ x : Site n, (2 * plaquetteActivity v) • nativeChargedInput n (plaquetteVertex n (liftSite x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [topFiniteContourWord, topFiniteContourActivity, topFiniteContourDegree,
      topFiniteContourSite, plaquetteVertex, nativeChargedInput_map_word]
    rfl
  rw [hleft]
  congr 1
  calc
    _ = ∑ b : Bool, ∑ x : Site n, ∑ k : Fin (side n + 1), topFiniteContourWord v (.inr (b, x, k)) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
        (topFiniteContour_large_sum n v b x).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (Fintype.sum_prod_type (f := fun p : Site n × Fin (side n + 1) =>
        topFiniteContourWord v (.inr (b, p)))).symm

/-- The mask of the actual clipped logarithm uses the full contour
site union, with the charged cumulants in their original signs. -/
theorem topClippedLogCoefficient_eq_contour_sum (n : ℕ) (v : ℝ) (s : ℕ) (d : ℝ) :
    topClippedLogCoefficient n v s d =
      ∑ σ : Fin (s + 1) → TopFiniteContour n,
        if ENNReal.ofReal (1 + Metric.diam (↑(Finset.univ.biUnion
          (fun i => topFiniteContourSupport (σ i))) :
            Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))) < ENNReal.ofReal (1 + d)
        then siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
          (fun i => topFiniteContourWord v (σ i)) else 0 :=
  topClippedLogCoefficient_eq_maskedInputLog_of_support n v s d
    (topFiniteContourWord v) topFiniteContourSupport
    (nativeChargedInput_bare_eq_topFiniteContour_sum n v) (topFiniteContour_repr_support v)

end TiltedIsing.Impl.Reference.GMT17Native
