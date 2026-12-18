-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UnrestrictedTorusMarkedActivity
public import TiltedIsing.Impl.RG.MarkedCollectionBudget
public import TiltedIsing.Impl.RG.PropFermionInput

/-! # Unrestricted marked overlap budget

Definition 4.4 [`def:rg-witness`]; Lemma 4.12 [`lem:marked-union-envelopes`]. The inner collections are summed over the
whole RGTorusPattern carrier. No reference tiling occurs in their carrier
or in the rooted activity premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

local instance rgMarkedOverlapUnrestrictedEq (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _

/-- Bound the inner disjoint-overlap sum by a damped activity estimate at
every vertex of the outer witness. Its pattern universe is all quotient
partial matchings. -/
theorem rgMarkedOverlapInner_le_of_unrestrictedRootActivity
    {T : RGTorusShape} (q g : RGTorusPattern T → ℝ)
    (U : Finset (RGTorusEdgeOrbit T)) (W : RGTorusPattern T)
    (ζ a : ℝ) (hζ : 0 ≤ ζ) (ha : 0 ≤ a)
    (hq : ∀ P, 0 ≤ q P) (hg : ∀ P, 0 ≤ g P)
    (hqg : ∀ P, q P ≤ g P)
    (hroot : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤ a)
    (hWU : W.1 ⊆ U) :
    (∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily W.1 U),
      ∏ P ∈ C, q P) ≤
      Real.exp ((ζ + 2 * a) * (U.card : ℝ)) := by
  classical
  let d : RGTorusPattern T → ℝ := fun P => q P *
    Real.exp (-ζ * (rgTorusPatternSize P : ℝ))
  let S : Finset (RGTorusPattern T) :=
    (Finset.univ : Finset (RGTorusPattern T)).filter fun P =>
      P.1 ⊆ U ∧ ¬ Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport W)
  have hd (P : RGTorusPattern T) : 0 ≤ d P :=
    mul_nonneg (hq P) (Real.exp_nonneg _)
  have hrootSum : (∑ P ∈ S, d P) ≤
      (rgTorusPatternSupport W).card * a := by
    have hpoint (P : RGTorusPattern T) (hP : P ∈ S) :
        d P ≤ ∑ v ∈ (rgTorusPatternSupport W).filter
          (fun v => v ∈ rgTorusPatternSupport P), d P := by
      obtain ⟨v, hvP, hvW⟩ :=
        Finset.not_disjoint_iff.mp ((Finset.mem_filter.mp hP).2.2)
      exact Finset.single_le_sum (fun _ _ => hd P)
        (Finset.mem_filter.mpr ⟨hvW, hvP⟩)
    have hdouble :
        (∑ P ∈ S, ∑ v ∈ rgTorusPatternSupport W,
          (if v ∈ rgTorusPatternSupport P then d P else 0)) =
        ∑ v ∈ rgTorusPatternSupport W, ∑ P ∈ S,
          (if v ∈ rgTorusPatternSupport P then d P else 0) := by
      exact Finset.sum_comm
    have hpointwise : (∑ P ∈ S, d P) ≤
        ∑ P ∈ S, ∑ v ∈ rgTorusPatternSupport W,
          (if v ∈ rgTorusPatternSupport P then d P else 0) := by
      apply Finset.sum_le_sum
      intro P hP
      calc
        d P ≤ ∑ v ∈ (rgTorusPatternSupport W).filter
            (fun v => v ∈ rgTorusPatternSupport P), d P := hpoint P hP
        _ = ∑ v ∈ rgTorusPatternSupport W,
            (if v ∈ rgTorusPatternSupport P then d P else 0) := by
          rw [Finset.sum_filter]
    have hperRoot (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
        (∑ P ∈ S, (if v ∈ rgTorusPatternSupport P then d P else 0)) ≤ a := by
      have hsubset : S.filter (fun P => v ∈ rgTorusPatternSupport P) ⊆
          (Finset.univ : Finset (RGTorusPattern T)).filter
            (fun P => v ∈ rgTorusPatternSupport P) := by
        intro P hP
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hP).2⟩
      have hsubsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun P _ _ => hd P)
      have hsubsum' :
          (∑ P ∈ S, (if v ∈ rgTorusPatternSupport P then d P else 0)) ≤
            ∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)),
              (if v ∈ rgTorusPatternSupport P then d P else 0) := by
        simpa only [Finset.sum_filter] using hsubsum
      have hbound :
          (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)),
            (if v ∈ rgTorusPatternSupport P then d P else 0)) ≤ a := by
        calc
          _ ≤ ∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)),
              (if v ∈ rgTorusPatternSupport P then
                g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) else 0) := by
            apply Finset.sum_le_sum
            intro P _
            by_cases hp : v ∈ rgTorusPatternSupport P
            · simp only [hp, if_pos]
              dsimp [d]
              exact mul_le_mul_of_nonneg_right (hqg P) (Real.exp_nonneg _)
            · simp [hp]
          _ ≤ a := by simpa only [Finset.sum_filter] using hroot v
      exact le_trans hsubsum' hbound
    calc
      (∑ P ∈ S, d P) ≤ _ := hpointwise
      _ = ∑ v ∈ rgTorusPatternSupport W,
          ∑ P ∈ S, (if v ∈ rgTorusPatternSupport P then d P else 0) := hdouble
      _ ≤ ∑ v ∈ rgTorusPatternSupport W, a :=
        Finset.sum_le_sum (fun v _ => hperRoot v)
      _ = (rgTorusPatternSupport W).card * a := by simp
  have hsize (C : Finset (RGTorusPattern T))
      (hC : C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U)) :
      (∑ P ∈ C, (rgTorusPatternSize P : ℝ)) ≤ (U.card : ℝ) := by
    have hC' := (Finset.mem_filter.mp hC).2
    have hsubset : C.biUnion (fun P => P.1) ⊆ U := by
      intro e he
      obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp he
      exact hC'.1 P hP heP
    have hedgeDisj : (C : Set (RGTorusPattern T)).PairwiseDisjoint
        (fun P => P.1) := by
      intro P hP Q hQ hne
      apply Finset.disjoint_left.mpr
      intro e heP heQ
      have hvP : e.1.1 ∈ rgTorusPatternSupport P := by
        apply Finset.mem_biUnion.mpr
        exact ⟨e, heP, by simp [rgTorusEdgeOrbitSupport]⟩
      have hvQ : e.1.1 ∈ rgTorusPatternSupport Q := by
        apply Finset.mem_biUnion.mpr
        exact ⟨e, heQ, by simp [rgTorusEdgeOrbitSupport]⟩
      exact (Finset.disjoint_left.mp (hC'.2.1 P hP Q hQ hne)) hvP hvQ
    have hsumCard : (∑ P ∈ C, P.1.card) =
        (C.biUnion (fun P => P.1)).card := by
      symm
      exact Finset.card_biUnion hedgeDisj
    have hcardNat : (∑ P ∈ C, P.1.card) ≤ U.card := by
      rw [hsumCard]
      exact Finset.card_le_card hsubset
    have hcast : (∑ P ∈ C, (P.1.card : ℝ)) ≤ (U.card : ℝ) := by
      exact_mod_cast hcardNat
    simpa [rgTorusPatternSize] using hcast
  have hfact (C : Finset (RGTorusPattern T)) :
      (∏ P ∈ C, q P) =
        Real.exp (ζ * ∑ P ∈ C, (rgTorusPatternSize P : ℝ)) *
          ∏ P ∈ C, d P := by
    calc
      (∏ P ∈ C, q P) =
          ∏ P ∈ C, (Real.exp (ζ * (rgTorusPatternSize P : ℝ)) * d P) := by
        apply Finset.prod_congr rfl
        intro P hP
        dsimp [d]
        have hcancel : Real.exp (ζ * (rgTorusPatternSize P : ℝ)) *
            Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) = 1 := by
          rw [← Real.exp_add]
          simp
        calc
          q P = q P * (Real.exp (ζ * (rgTorusPatternSize P : ℝ)) *
              Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) := by rw [hcancel]; ring
          _ = Real.exp (ζ * (rgTorusPatternSize P : ℝ)) *
              (q P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) := by ring
      _ = (∏ P ∈ C, Real.exp (ζ * (rgTorusPatternSize P : ℝ))) *
          ∏ P ∈ C, d P := Finset.prod_mul_distrib
      _ = _ := by rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
  have hcomp (C : Finset (RGTorusPattern T)) (hC :
      C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U)) :
      (∏ P ∈ C, q P) ≤
        Real.exp (ζ * (U.card : ℝ)) * ∏ P ∈ C, d P := by
    rw [hfact C]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun P _ => hd P)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left (hsize C hC) hζ
  have hcollection :
      (∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, d P) ≤
      ∏ P ∈ S, (1 + d P) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (s := (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U))
      (t := S.powerset)
    · intro C hC
      apply Finset.mem_powerset.mpr
      intro P hP
      have hC' := (Finset.mem_filter.mp hC).2
      have hPU := hC'.1 P hP
      have htouch := hC'.2.2.1 P hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPU, htouch⟩
    · intro C _ _
      exact Finset.prod_nonneg fun P _ => hd P
  have hsupport : (rgTorusPatternSupport W).card =
      2 * rgTorusPatternSize W := rgTorusPatternSupport_card W
  calc
    (∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, q P) ≤
      ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U),
        Real.exp (ζ * (U.card : ℝ)) * ∏ P ∈ C, d P :=
      Finset.sum_le_sum (fun C hC => hcomp C hC)
    _ = Real.exp (ζ * (U.card : ℝ)) *
        ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
          (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, d P := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (ζ * (U.card : ℝ)) * ∏ P ∈ S, (1 + d P) :=
      mul_le_mul_of_nonneg_left hcollection (Real.exp_nonneg _)
    _ ≤ Real.exp (ζ * (U.card : ℝ)) * Real.exp (∑ P ∈ S, d P) :=
      mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum S (fun P => hd P))
        (Real.exp_nonneg _)
    _ ≤ Real.exp (ζ * (U.card : ℝ)) *
        Real.exp ((rgTorusPatternSupport W).card * a) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrootSum) (Real.exp_nonneg _)
    _ = Real.exp (ζ * (U.card : ℝ) + (rgTorusPatternSupport W).card * a) :=
      (Real.exp_add _ _).symm
    _ ≤ Real.exp ((ζ + 2 * a) * (U.card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [hsupport]
      have hWsize : (rgTorusPatternSize W : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hWU
      calc
        ζ * (U.card : ℝ) + ((2 * rgTorusPatternSize W : ℕ) : ℝ) * a =
            ζ * (U.card : ℝ) + (2 * (rgTorusPatternSize W : ℝ)) * a := by norm_num
        _ =
            ζ * (U.card : ℝ) + (2 * a) * (rgTorusPatternSize W : ℝ) := by ring
        _ ≤ ζ * (U.card : ℝ) + (2 * a) * (U.card : ℝ) := by
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hWsize (by positivity))
        _ = (ζ + 2 * a) * (U.card : ℝ) := by ring

/-- Sum the unrestricted inner bound over marked outer patterns using only
their full-carrier rooted count and minimum size. -/
theorem rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCount
    {T : RGTorusShape} (q g : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T))
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) (B E ζ a : ℝ)
    (hζ : 0 ≤ ζ) (ha : 0 ≤ a) (hE : 0 ≤ E)
    (hBexp : Real.exp 1 ≤ B) (hBU : B ≤ (U.card : ℝ))
    (hq : ∀ P, 0 ≤ q P) (hg : ∀ P, 0 ≤ g P)
    (hqg : ∀ P, q P ≤ g P)
    (hroot : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤ a)
    (hcount : ∀ m : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
          rgTorusPatternSize W = m)).card : ℝ) ≤ Real.exp (E * m)) :
    (∑ W ∈ marked.filter (fun W => root ∈ rgTorusPatternSupport W ∧
      s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U),
      ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, q P) ≤
      Real.exp ((ζ + 2 * a + E + 2 * (Real.log B / B)) *
        (U.card : ℝ)) := by
  classical
  let S := marked.filter (fun W => root ∈ rgTorusPatternSupport W ∧
    s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U)
  have hsizeUpper (W : RGTorusPattern T) (hW : W ∈ S) :
      rgTorusPatternSize W ≤ U.card := by
    have hmem := (Finset.mem_filter.mp hW).2.2.2
    exact Finset.card_le_card hmem
  have hmaps (W : RGTorusPattern T) (hW : W ∈ S) :
      rgTorusPatternSize W ∈ Finset.range (U.card + 1) := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsizeUpper W hW))
  have hgroup : (∑ W ∈ S, (1 : ℝ)) =
      ∑ m ∈ Finset.range (U.card + 1),
        ∑ W ∈ S with rgTorusPatternSize W = m, (1 : ℝ) := by
    exact (Finset.sum_fiberwise_of_maps_to (s := S)
      (t := Finset.range (U.card + 1)) hmaps (fun _ => (1 : ℝ))).symm
  have hfiber (m : ℕ) :
      ((S.filter (fun W => rgTorusPatternSize W = m)).card : ℝ) ≤
        Real.exp (E * (U.card : ℝ)) := by
    by_cases hne : (S.filter (fun W => rgTorusPatternSize W = m)).Nonempty
    · obtain ⟨W, hW⟩ := hne
      have hWS : W ∈ S := (Finset.mem_filter.mp hW).1
      have hWm : rgTorusPatternSize W = m := (Finset.mem_filter.mp hW).2
      have hWsize : (m : ℝ) ≤ (U.card : ℝ) := by
        rw [← hWm]
        exact_mod_cast hsizeUpper W hWS
      have hsubset : S.filter (fun W => rgTorusPatternSize W = m) ⊆
          (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
            root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
              rgTorusPatternSize W = m) := by
        intro P hP
        have hP' := (Finset.mem_filter.mp hP).1
        have hP'' := (Finset.mem_filter.mp hP').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hP''.1, (Finset.mem_filter.mp hP').1,
            (Finset.mem_filter.mp hP).2⟩⟩
      have hcard := Finset.card_le_card hsubset
      have hcountm := (Nat.cast_le (α := ℝ)).mpr hcard
      calc
        _ ≤ ((Finset.univ.filter (fun W : RGTorusPattern T =>
              root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
                rgTorusPatternSize W = m)).card : ℝ) := hcountm
        _ ≤ Real.exp (E * m) := hcount m
        _ ≤ Real.exp (E * (U.card : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hWsize hE)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne,
        Finset.card_empty, Nat.cast_zero]
      exact Real.exp_nonneg _
  have hScard : (S.card : ℝ) ≤
      (2 * (U.card : ℝ)) * Real.exp (E * (U.card : ℝ)) := by
    calc
      (S.card : ℝ) = ∑ W ∈ S, (1 : ℝ) := by simp
      _ = ∑ m ∈ Finset.range (U.card + 1),
          ∑ W ∈ S with rgTorusPatternSize W = m, (1 : ℝ) := hgroup
      _ ≤ ∑ m ∈ Finset.range (U.card + 1), Real.exp (E * (U.card : ℝ)) := by
        apply Finset.sum_le_sum
        intro m _
        simpa using hfiber m
      _ = ((U.card + 1 : ℕ) : ℝ) * Real.exp (E * (U.card : ℝ)) := by simp
      _ ≤ (2 * (U.card : ℝ)) * Real.exp (E * (U.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have hUone : 1 ≤ U.card := by
          have hBpos := (Real.exp_pos 1).trans_le hBexp
          exact_mod_cast hBpos.trans_le hBU
        have hnat : U.card + 1 ≤ 2 * U.card := by omega
        exact_mod_cast hnat
  have hBpos : 0 < B := (Real.exp_pos 1).trans_le hBexp
  have hpaidU : (U.card : ℝ) * Real.exp (E * (U.card : ℝ)) ≤
      Real.exp ((E + Real.log B / B) * (U.card : ℝ)) :=
    markedWitnessFactor_le B (U.card : ℝ) E hBexp hBU
  have hpaid2 : 2 ≤ Real.exp ((Real.log B / B) * (U.card : ℝ)) := by
    have hBone : 1 ≤ B := (Real.one_le_exp (by norm_num : 0 ≤ (1 : ℝ))).trans hBexp
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hBone
    have hfactor : 1 ≤ (U.card : ℝ) / B := by
      rw [le_div_iff₀ hBpos]
      nlinarith
    have hlog : Real.log B ≤ Real.log B / B * (U.card : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hfactor hlogB
      simpa only [one_mul, div_eq_mul_inv, mul_assoc, mul_left_comm,
        mul_comm] using hh
    calc
      (2 : ℝ) ≤ B := Real.exp_one_gt_two.le.trans hBexp
      _ = Real.exp (Real.log B) := (Real.exp_log hBpos).symm
      _ ≤ Real.exp ((Real.log B / B) * (U.card : ℝ)) := Real.exp_le_exp.mpr hlog
  have hpaid : 2 * (U.card : ℝ) * Real.exp (E * (U.card : ℝ)) ≤
      Real.exp ((E + 2 * (Real.log B / B)) * (U.card : ℝ)) := by
    calc
      2 * (U.card : ℝ) * Real.exp (E * (U.card : ℝ)) =
          2 * ((U.card : ℝ) * Real.exp (E * (U.card : ℝ))) := by ring
      _ ≤ Real.exp ((Real.log B / B) * (U.card : ℝ)) *
          ((U.card : ℝ) * Real.exp (E * (U.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hpaid2 (by positivity)
      _ ≤ Real.exp ((Real.log B / B) * (U.card : ℝ)) *
          Real.exp ((E + Real.log B / B) * (U.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hpaidU (Real.exp_nonneg _)
      _ = Real.exp ((E + 2 * (Real.log B / B)) * (U.card : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hinner (W : RGTorusPattern T) (hW : W ∈ S) :
      (∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, q P) ≤
        Real.exp ((ζ + 2 * a) * (U.card : ℝ)) := by
    exact rgMarkedOverlapInner_le_of_unrestrictedRootActivity q g U W ζ a
      hζ ha hq hg hqg hroot ((Finset.mem_filter.mp hW).2.2.2)
  calc
    (∑ W ∈ S,
      ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, q P) ≤
      (S.card : ℝ) * Real.exp ((ζ + 2 * a) * (U.card : ℝ)) := by
        calc
          _ ≤ ∑ W ∈ S, Real.exp ((ζ + 2 * a) * (U.card : ℝ)) :=
            Finset.sum_le_sum (fun W hW => hinner W hW)
          _ = _ := by simp
    _ ≤ ((2 * (U.card : ℝ)) * Real.exp (E * (U.card : ℝ))) *
        Real.exp ((ζ + 2 * a) * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hScard (Real.exp_nonneg _)
    _ ≤ Real.exp ((E + 2 * (Real.log B / B)) * (U.card : ℝ)) *
        Real.exp ((ζ + 2 * a) * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hpaid (Real.exp_nonneg _)
    _ = Real.exp ((ζ + 2 * a + E + 2 * (Real.log B / B)) *
        (U.card : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring

end
end TiltedIsing.Impl.RG
end
