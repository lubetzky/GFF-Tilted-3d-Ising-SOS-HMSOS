-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.SosConditionalPatternCount

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Connecting-union budget on honeycomb quotients

This proves the finite-quotient clause of Lemma 6.11 [`lem:connecting-union-budget`] with the same absolute
constants as the planar theorem (Lemma 6.11 [`lem:connecting-union-budget`]). The pattern count is for
connected triangle sets on quotientHoneycomb L, including sets that wind around the quotient.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface.QuotientBudget

open MeasureTheory Lozenge

variable {L : AddSubgroup HexCoord}

abbrev QSite (L : AddSubgroup HexCoord) := QuotientHexVertex L

private instance quotientHexVertexCountable (L : AddSubgroup HexCoord) :
    Countable (QuotientHexVertex L) := by
  have hsurj : Function.Surjective (QuotientAddGroup.mk : HexCoord → HexCoord ⧸ L) :=
    QuotientAddGroup.mk_surjective
  letI : Countable (HexCoord ⧸ L) := hsurj.countable
  infer_instance
abbrev QPattern (L : AddSubgroup HexCoord) := Finset (QSite L)
abbrev IsQPattern {L : AddSubgroup HexCoord} (U : QPattern L) :=
  QuotientIsConnectingPattern U
abbrev RootedQPattern (L : AddSubgroup HexCoord) (x : QSite L) (m : ℕ) :=
  QuotientRootedConnectingPattern L x m

/-- Diameter of a pattern in the (quotientHoneycomb L) graph metric on the diagonal plane. -/
noncomputable def qPatternDiameter (U : QPattern L) : ℕ :=
  U.attach.sup fun x => U.attach.sup fun y =>
    (quotientHoneycomb L).dist x.1 y.1

/-- A connected union of `m` unit triangles has graph diameter at most `m`.

This is the geometric diameter–size bound in the diagonal-plane (quotientHoneycomb L) metric, used in the proof of Lemma 6.11 [`lem:connecting-union-budget`].
-/
theorem qPatternDiameter_le_card (U : QPattern L)
    (hU : IsQPattern (L := L) U) : qPatternDiameter U ≤ U.card := by
  classical
  unfold qPatternDiameter
  apply Finset.sup_le
  intro x hx
  apply Finset.sup_le
  intro y hy
  obtain ⟨p, hp⟩ := hU.2.exists_walk_length_eq_dist x y
  have hpath : p.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist p hp
  have hlt : p.length < Fintype.card {v : QSite L // v ∈ U} := hpath.length_lt
  have hmap := SimpleGraph.Walk.length_map
    (SimpleGraph.Embedding.induce (U : Set (QSite L))).toHom p
  have hdist : (quotientHoneycomb L).dist x.1 y.1 ≤ p.length := by
    rw [← hmap]
    exact SimpleGraph.dist_le _
  exact Nat.le_of_lt (calc
    (quotientHoneycomb L).dist x.1 y.1 ≤ p.length := hdist
    _ < Fintype.card {v : QSite L // v ∈ U} := hlt
    _ = U.card := by simp)

private theorem singletonRootedQPattern L (x : QSite L) :
    Nonempty (RootedQPattern L x 1) := by
  classical
  let U : QPattern L := {x}
  have hconn : ((quotientHoneycomb L).induce (U : Set (QSite L))).Connected := by
    letI : Nonempty {v : QSite L // v ∈ (U : Set (QSite L))} :=
      ⟨⟨x, by simp [U]⟩⟩
    have hsub : Subsingleton {v : QSite L // v ∈ (U : Set (QSite L))} := by
      refine ⟨fun v w => ?_⟩
      apply Subtype.ext
      have hv : v.1 = x := by simpa [U] using v.2
      have hw : w.1 = x := by simpa [U] using w.2
      exact hv.trans hw.symm
    letI := hsub
    exact SimpleGraph.Connected.of_subsingleton
  have hU : IsQPattern (L := L) U := ⟨by simp [U], hconn⟩
  exact ⟨⟨U, by simp [U], hU, by simp [U]⟩⟩

/-- One copy of a two-copy collection is a finite family of connected patterns. -/
abbrev QCopy (L : AddSubgroup HexCoord) := Finset {U : QPattern L // IsQPattern (L := L) U}

/-- The source's two-copy collections of connected patterns. -/
abbrev QCollection (L : AddSubgroup HexCoord) := QCopy L × QCopy L

/-- The union of the triangles appearing in either copy of a collection.

This is the `union(ξ)` appearing in Lemma 6.11 [`lem:connecting-union-budget`].
-/
noncomputable def qCollectionUnion (ξ : QCollection L) : QPattern L := by
  classical
  exact (ξ.1.biUnion fun U => U.1) ∪ (ξ.2.biUnion fun U => U.1)

/-- The real-valued indicator of a reference event. -/
noncomputable def referenceIndicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

private theorem qCollection_tailBound
    (U : QPattern L) (a b δ : ℝ) (Q w : QCollection L → ℝ)
    (ha : 0 < a) (hw : ∀ ξ, 0 ≤ w ξ)
    (hbudget : (∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U},
        ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) ≤
      ENNReal.ofReal (Real.exp (b * (U.card : ℝ)))) :
    (∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U},
      if δ * (U.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0) ≤
        ENNReal.ofReal (Real.exp (-(a * δ - b) * (U.card : ℝ))) := by
  classical
  let F := {ξ : QCollection L // qCollectionUnion ξ = U}
  let k := a * δ * (U.card : ℝ)
  have hbudgetF :
      (∑' ξ : F, ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) ≤
        ENNReal.ofReal (Real.exp (b * (U.card : ℝ))) := by
    exact hbudget
  have hpoint : ∀ ξ : F,
      (if δ * (U.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0) ≤
        ENNReal.ofReal (Real.exp (-k)) *
          (ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) := by
    intro ξ
    by_cases hcut : δ * (U.card : ℝ) ≤ Q ξ.1
    · have hcoeff : 1 ≤ Real.exp (-k) * Real.exp (a * Q ξ.1) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        have hmul := mul_le_mul_of_nonneg_left hcut (le_of_lt ha)
        dsimp [k]
        nlinarith
      have hreal : w ξ.1 ≤ (Real.exp (-k) * Real.exp (a * Q ξ.1)) * w ξ.1 := by
        calc
          w ξ.1 = 1 * w ξ.1 := by ring
          _ ≤ (Real.exp (-k) * Real.exp (a * Q ξ.1)) * w ξ.1 :=
            by simpa [mul_assoc] using
              (mul_le_mul_of_nonneg_right hcoeff (hw ξ.1))
      have hcoe : ENNReal.ofReal (w ξ.1) ≤
          ENNReal.ofReal (Real.exp (-k)) *
            (ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        simpa [mul_assoc] using hreal
      simpa [hcut] using hcoe
    · simp [hcut]
  calc
    (∑' ξ : F, if δ * (U.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0) ≤
        ∑' ξ : F, ENNReal.ofReal (Real.exp (-k)) *
          (ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) :=
      ENNReal.tsum_le_tsum hpoint
    _ = ENNReal.ofReal (Real.exp (-k)) *
          ∑' ξ : F, ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1) :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (-k)) *
          ENNReal.ofReal (Real.exp (b * (U.card : ℝ))) :=
      by gcongr
    _ = ENNReal.ofReal (Real.exp (-(a * δ - b) * (U.card : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      rw [← Real.exp_add]
      congr 1
      dsimp [k]
      ring

private theorem rootedQPattern_tailBound
    (x : QSite L) (m r : ℕ) (a b δ C₀ : ℝ)
    (Q w : QCollection L → ℝ)
    [Fintype (RootedQPattern L x m)]
    (ha : 0 < a) (hC₀ : 1 ≤ C₀)
    (hcount : (Fintype.card (RootedQPattern L x m) : ℝ) ≤ C₀ ^ m)
    (hw : ∀ ξ, 0 ≤ w ξ)
    (hbudget : ∀ U : QPattern L, IsQPattern (L := L) U →
      (∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U},
        ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) ≤
          ENNReal.ofReal (Real.exp (b * (U.card : ℝ)))) :
    (∑' U : RootedQPattern L x m,
      if r ≤ qPatternDiameter U.1 then
        ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
          if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
      else 0) ≤
        if r ≤ m then ENNReal.ofReal
          (Real.exp (-(a * δ - b - Real.log C₀) * (m : ℝ))) else 0 := by
  classical
  let tail : ENNReal := ENNReal.ofReal (Real.exp (-(a * δ - b) * (m : ℝ)))
  have hEach : ∀ U : RootedQPattern L x m,
      (if r ≤ qPatternDiameter U.1 then
        ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
          if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
      else 0) ≤ if r ≤ m then tail else 0 := by
    intro U
    by_cases hrm : r ≤ m
    · simp only [if_pos hrm]
      by_cases hd : r ≤ qPatternDiameter U.1
      · have hU := qCollection_tailBound U.1 a b δ Q w ha hw (hbudget U.1 U.2.2.1)
        have hcard : (U.1.card : ℝ) = (m : ℝ) := by exact_mod_cast U.2.2.2
        simpa [tail, hd, hcard] using hU
      · simp [hd]
    · have hd : ¬ r ≤ qPatternDiameter U.1 := by
        intro hdiam
        have hsize := qPatternDiameter_le_card U.1 U.2.2.1
        have hcard : U.1.card = m := U.2.2.2
        omega
      simp [hd, hrm]
  have hsum :
      (∑' U : RootedQPattern L x m,
        if r ≤ qPatternDiameter U.1 then
          ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
            if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
        else 0) ≤
        if r ≤ m then ENNReal.ofReal ((Fintype.card (RootedQPattern L x m) : ℝ) *
          Real.exp (-(a * δ - b) * (m : ℝ))) else 0 := by
    by_cases hrm : r ≤ m
    · have hEachTrue : ∀ U : RootedQPattern L x m,
          (if r ≤ qPatternDiameter U.1 then
            ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
              if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
          else 0) ≤ tail := by
        intro U
        simpa [hrm] using hEach U
      simpa [hrm] using (calc
        (∑' U : RootedQPattern L x m,
          if r ≤ qPatternDiameter U.1 then
            ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
              if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
          else 0) ≤ ∑' U : RootedQPattern L x m, tail :=
            ENNReal.tsum_le_tsum hEachTrue
        _ = ENNReal.ofReal ((Fintype.card (RootedQPattern L x m) : ℝ) *
              Real.exp (-(a * δ - b) * (m : ℝ))) := by
            simp only [tail, tsum_fintype, Finset.sum_const, nsmul_eq_mul,
              Finset.card_univ]
            rw [← ENNReal.ofReal_natCast (Fintype.card (RootedQPattern L x m))]
            rw [← ENNReal.ofReal_mul (by positivity)])
    · have hz : ∀ U : RootedQPattern L x m,
          (if r ≤ qPatternDiameter U.1 then
            ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
              if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
          else 0) = 0 := by
        intro U
        have hdiam : ¬ r ≤ qPatternDiameter U.1 := by
          intro hlong
          have hsize := qPatternDiameter_le_card U.1 U.2.2.1
          have hcard : U.1.card = m := U.2.2.2
          omega
        simp [hdiam]
      simp [hrm, hz]
  have hscaled :
      ENNReal.ofReal ((Fintype.card (RootedQPattern L x m) : ℝ) *
        Real.exp (-(a * δ - b) * (m : ℝ))) ≤
        ENNReal.ofReal (C₀ ^ m * Real.exp (-(a * δ - b) * (m : ℝ))) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
  have hpow : C₀ ^ m = Real.exp (Real.log C₀ * (m : ℝ)) := by
    calc
      C₀ ^ m = (Real.exp (Real.log C₀)) ^ m := by rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hC₀)]
      _ = Real.exp ((m : ℝ) * Real.log C₀) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (Real.log C₀ * (m : ℝ)) := by congr 1; ring
  have hexp : C₀ ^ m * Real.exp (-(a * δ - b) * (m : ℝ)) =
      Real.exp (-(a * δ - b - Real.log C₀) * (m : ℝ)) := by
    rw [hpow, ← Real.exp_add]
    congr 1
    ring
  by_cases hrm : r ≤ m
  · have hsum' :
        (∑' U : RootedQPattern L x m,
          if r ≤ qPatternDiameter U.1 then
            ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
              if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
          else 0) ≤
          ENNReal.ofReal ((Fintype.card (RootedQPattern L x m) : ℝ) *
            Real.exp (-(a * δ - b) * (m : ℝ))) := by simpa [hrm] using hsum
    apply hsum'.trans
    have hfinal := hscaled.trans (by rw [hexp])
    simpa [hrm] using hfinal
  · simpa [hrm] using hsum

private theorem qExponentialSizeTail_bound (lambda : ℝ) (r : ℕ) (hlambda : 1 ≤ lambda) :
    (∑' m : ℕ, if r ≤ m then ENNReal.ofReal (Real.exp (-lambda * (m : ℝ))) else 0) ≤
      ENNReal.ofReal (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := by
  classical
  let q : ℝ := 1 / 2
  let qE : ENNReal := ENNReal.ofReal q
  let K : ENNReal := ENNReal.ofReal (Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))))
  have hExp : 2 ≤ Real.exp (3 / 4 : ℝ) := by
    have hsmall : 1 + (3 / 20 : ℝ) ≤ Real.exp (3 / 20 : ℝ) :=
      by simpa [add_comm] using Real.add_one_le_exp (3 / 20 : ℝ)
    have hpow : (1 + (3 / 20 : ℝ)) ^ 5 ≤ Real.exp (3 / 4 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (5 : ℕ) * (3 / 20 : ℝ) by norm_num,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) hsmall 5
    have hnum : 2 ≤ (1 + (3 / 20 : ℝ)) ^ 5 := by norm_num
    exact hnum.trans hpow
  have hq : Real.exp (-(3 / 4 : ℝ)) ≤ q := by
    rw [Real.exp_neg]
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hExp
    simpa [q, one_div] using hinv
  have hqpow (m : ℕ) : Real.exp (-((3 / 4 : ℝ) * (m : ℝ))) ≤ q ^ m := by
    have hexp : Real.exp (-((3 / 4 : ℝ) * (m : ℝ))) =
        Real.exp (-(3 / 4 : ℝ)) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    gcongr
  have hterm (m : ℕ) :
      (if r ≤ m then ENNReal.ofReal (Real.exp (-lambda * (m : ℝ))) else 0) ≤ K * qE ^ m := by
    by_cases hrm : r ≤ m
    · have hrmR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
      have hgap : 0 ≤ (lambda - 1) * (4 * (m : ℝ) - (r : ℝ)) +
          ((m : ℝ) - (r : ℝ)) := by
        apply add_nonneg
        · exact mul_nonneg (by linarith) (by nlinarith [hrmR])
        · exact sub_nonneg.mpr hrmR
      have harg : -lambda * (m : ℝ) ≤
          -((1 / 4 : ℝ) * lambda * (r : ℝ)) - (3 / 4 : ℝ) * (m : ℝ) := by
        nlinarith [hgap]
      have hreal : Real.exp (-lambda * (m : ℝ)) ≤
          Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))) * q ^ m := by
        calc
          Real.exp (-lambda * (m : ℝ)) ≤
              Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)) -
                (3 / 4 : ℝ) * (m : ℝ)) :=
            Real.exp_le_exp.mpr harg
          _ = Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))) *
                Real.exp (-((3 / 4 : ℝ) * (m : ℝ))) := by
            rw [sub_eq_add_neg, Real.exp_add]
          _ ≤ Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))) * q ^ m := by
            gcongr
            exact hqpow m
      have henne : ENNReal.ofReal (Real.exp (-lambda * (m : ℝ))) ≤ K * qE ^ m := by
        dsimp [K, qE, q]
        rw [← ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 2 : ℝ)),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hreal
      simpa [hrm] using henne
    · simp [hrm]
  have hqE : qE = (2 : ENNReal)⁻¹ := by
    dsimp [qE, q]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  calc
    (∑' m : ℕ, if r ≤ m then ENNReal.ofReal (Real.exp (-lambda * (m : ℝ))) else 0) ≤
        ∑' m : ℕ, K * qE ^ m := ENNReal.tsum_le_tsum hterm
    _ = K * ∑' m : ℕ, qE ^ m := ENNReal.tsum_mul_left
    _ = K * 2 := by rw [hqE, ENNReal.tsum_geometric_two]
    _ ≤ ENNReal.ofReal (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := by
      have hK : K * 2 ≤ K * 5 := by gcongr <;> norm_num
      calc
        K * 2 ≤ K * 5 := hK
        _ = ENNReal.ofReal (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := by
          have h5 : (5 : ENNReal) = ENNReal.ofReal (5 : ℝ) := by norm_num
          rw [h5]
          dsimp [K]
          calc
            ENNReal.ofReal (Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) *
                ENNReal.ofReal (5 : ℝ) =
              ENNReal.ofReal (5 : ℝ) *
                ENNReal.ofReal (Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := mul_comm _ _
            _ = ENNReal.ofReal (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := by
              rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]

/-- The absolute constants and union-bound estimate for a fixed reference tiling.

The family `B` represents the fixed reference events `B_x(cRr)` from
Lemma 6.11 [`lem:connecting-union-budget`]. The witness event is explicitly contained in the union
of occurrences of two-copy collections with connected union containing a root site and diameter at
least `r`. The geometric scale decay is proved using the ambient (quotientHoneycomb L) graph metric.
-/
theorem quotientConnectingUnionBudget :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {L : AddSubgroup HexCoord} [Finite (QSite L)]
        {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        (A : Finset (QSite L)) (r : ℕ) (B : QSite L → Prop)
        (exceptional : Set Ω)
        (occurs : QCollection L → Set Ω)
        (w : QCollection L → ℝ) (Q : QCollection L → ℝ)
        (a b δ C₀ : ℝ),
        0 < a → 0 ≤ b → 0 < δ → δ < 1 →
        (∀ ξ, 0 ≤ w ξ) →
        (∀ ξ, μ (occurs ξ) ≤ ENNReal.ofReal (w ξ)) →
        (∀ U : QPattern L, IsQPattern (L := L) U →
          (∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U},
            ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) ≤
              ENNReal.ofReal (Real.exp (b * (U.card : ℝ)))) →
        (∀ x ∈ (A : Set (QSite L)), ∀ U : QPattern L,
          x ∈ U → IsQPattern (L := L) U → ∀ ξ,
          qCollectionUnion ξ = U →
          Q ξ < δ * (U.card : ℝ) → B x) →
        [∀ (x : QSite L) (m : ℕ), Fintype (RootedQPattern L x m)] →
        (∀ x : QSite L, ∀ m : ℕ,
          (Fintype.card (RootedQPattern L x m) : ℝ) ≤ C₀ ^ m) →
        1 ≤ a * δ - b - Real.log C₀ →
        exceptional ⊆ {ω | ∃ x ∈ (A : Set (QSite L)), ∃ U : QPattern L,
          x ∈ U ∧ IsQPattern (L := L) U ∧ r ≤ qPatternDiameter U ∧
          ∃ ξ, qCollectionUnion ξ = U ∧ ω ∈ occurs ξ} →
      μ exceptional ≤ ENNReal.ofReal
          (C * (A.card : ℝ) * Real.exp (-c * (a * δ - b - Real.log C₀) * (r : ℝ)) +
            ∑ x ∈ A, referenceIndicator (B x)) := by
  classical
  refine ⟨5, (1 / 4 : ℝ), by norm_num, by norm_num, ?_⟩
  intro L _
  intro Ω _ μ _ A r B exceptional occurs w Q a b δ C₀ ha hb hδ hδone hw hocc
    hbudget hlow hfinite hcount hlambda hcontain
  let x₀ : QSite L := quotientHex L ((((0, 0) : HexCoord), false))
  have hrootNonempty : Nonempty (RootedQPattern L x₀ 1) := singletonRootedQPattern L x₀
  have hcardPos : 0 < Fintype.card (RootedQPattern L x₀ 1) :=
    Fintype.card_pos_iff.mpr hrootNonempty
  have hcardBound : (Fintype.card (RootedQPattern L x₀ 1) : ℝ) ≤ C₀ := by
    simpa using hcount x₀ 1
  have hC₀ : 1 ≤ C₀ := by
    have hcardOne : (1 : ℝ) ≤ (Fintype.card (RootedQPattern L x₀ 1) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hcardPos)
    linarith
  let lambda : ℝ := a * δ - b - Real.log C₀
  have hlambda' : 1 ≤ lambda := by simpa [lambda] using hlambda
  have hbase :
      μ exceptional ≤ ENNReal.ofReal
        (5 * (A.card : ℝ) * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))) +
          ∑ x ∈ A, referenceIndicator (B x)) := by
    by_cases hnoB : ∀ x ∈ A, ¬ B x
    · let W := Σ x : {x : QSite L // x ∈ (A : Set (QSite L))},
          Σ m : ℕ, Σ U : RootedQPattern L x.1 m,
            {ξ : QCollection L // qCollectionUnion ξ = U.1}
      let event : W → Set Ω := fun p =>
        if r ≤ qPatternDiameter p.2.2.1.1 ∧
            δ * (p.2.1 : ℝ) ≤ Q p.2.2.2.1 then occurs p.2.2.2.1 else ∅
      let weight : W → ENNReal := fun p =>
        if r ≤ qPatternDiameter p.2.2.1.1 ∧
            δ * (p.2.1 : ℝ) ≤ Q p.2.2.2.1 then
          ENNReal.ofReal (w p.2.2.2.1) else 0
      letI : Countable W := inferInstance
      have hsub : exceptional ⊆ ⋃ p : W, event p := by
        intro ω hω
        rcases hcontain hω with ⟨x, hxA, U, hxU, hU, hdiam, ξ, hunion, hωξ⟩
        have hnotlow : ¬ Q ξ < δ * (U.card : ℝ) := by
          intro hlowξ
          exact (hnoB x hxA) (hlow x hxA U hxU hU ξ hunion hlowξ)
        have hcost : δ * (U.card : ℝ) ≤ Q ξ := le_of_not_gt hnotlow
        let m : ℕ := U.card
        let V : RootedQPattern L x m := ⟨U, hxU, hU, rfl⟩
        let ζ : {ξ : QCollection L // qCollectionUnion ξ = V.1} :=
          ⟨ξ, hunion⟩
        let p : W := ⟨⟨x, hxA⟩, m, V, ζ⟩
        refine Set.mem_iUnion.2 ⟨p, ?_⟩
        simp [event, p, V, ζ, m, hdiam, hcost, hωξ]
      have hmeasure : μ exceptional ≤ ∑' p : W, weight p := by
        calc
          μ exceptional ≤ μ (⋃ p : W, event p) := MeasureTheory.measure_mono hsub
          _ ≤ ∑' p : W, μ (event p) := MeasureTheory.measure_iUnion_le _
          _ ≤ ∑' p : W, weight p := ENNReal.tsum_le_tsum fun p => by
            dsimp [event, weight]
            by_cases hp : r ≤ qPatternDiameter p.2.2.1.1 ∧
                δ * (p.2.1 : ℝ) ≤ Q p.2.2.2.1
            · simp [hp, hocc]
            · simp [hp]
      have hsumW :
          (∑' p : W, weight p) =
            ∑' x : {x : QSite L // x ∈ (A : Set (QSite L))},
              ∑' m : ℕ, ∑' U : RootedQPattern L x.1 m,
                ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
                  if r ≤ qPatternDiameter U.1 ∧
                      δ * (m : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0 := by
        simp [weight, W, ENNReal.tsum_sigma']
      have hroot (x : {x : QSite L // x ∈ (A : Set (QSite L))})
          (m : ℕ) :
          (∑' U : RootedQPattern L x.1 m,
            ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
              if r ≤ qPatternDiameter U.1 ∧
                  δ * (m : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0) ≤
            if r ≤ m then ENNReal.ofReal (Real.exp (-lambda * (m : ℝ))) else 0 := by
        have heq : ∀ U : RootedQPattern L x.1 m,
            (∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
              if r ≤ qPatternDiameter U.1 ∧
                  δ * (m : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0) =
            (if r ≤ qPatternDiameter U.1 then
              ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
                if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
             else 0) := by
          intro U
          by_cases hd : r ≤ qPatternDiameter U.1
          · simp [hd, U.2.2.2]
          · simp [hd]
        calc
          _ = ∑' U : RootedQPattern L x.1 m,
                (if r ≤ qPatternDiameter U.1 then
                  ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
                    if δ * (U.1.card : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0
                 else 0) := by
            apply tsum_congr
            exact heq
          _ ≤ if r ≤ m then ENNReal.ofReal (Real.exp (-lambda * (m : ℝ))) else 0 := by
            exact rootedQPattern_tailBound x.1 m r a b δ C₀ Q w ha hC₀
              (hcount x.1 m) hw hbudget
            
      have hsize (x : {x : QSite L // x ∈ (A : Set (QSite L))}) :
          (∑' m : ℕ,
            ∑' U : RootedQPattern L x.1 m,
              ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
                if r ≤ qPatternDiameter U.1 ∧
                    δ * (m : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0) ≤
            ENNReal.ofReal (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := by
        calc
          _ ≤ ∑' m : ℕ,
                if r ≤ m then ENNReal.ofReal (Real.exp (-lambda * (m : ℝ))) else 0 :=
            ENNReal.tsum_le_tsum fun m => hroot x m
          _ ≤ ENNReal.ofReal (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) :=
            qExponentialSizeTail_bound lambda r hlambda'
      have hsumX :
          (∑' x : {x : QSite L // x ∈ (A : Set (QSite L))},
            ∑' m : ℕ, ∑' U : RootedQPattern L x.1 m,
              ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
                if r ≤ qPatternDiameter U.1 ∧
                    δ * (m : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0) ≤
          ENNReal.ofReal
            ((A.card : ℝ) * (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))))) := by
        calc
          _ ≤ ∑' x : {x : QSite L // x ∈ (A : Set (QSite L))},
                ENNReal.ofReal (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) :=
            ENNReal.tsum_le_tsum fun x => hsize x
          _ = ENNReal.ofReal
                ((A.card : ℝ) * (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))))) := by
            simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            have hcardA :
                Fintype.card {x : QSite L // x ∈ (A : Set (QSite L))} = A.card := by
              simpa using (Fintype.card_coe A)
            rw [hcardA]
            rw [← ENNReal.ofReal_natCast A.card,
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ (A.card : ℝ))]
      have hbase0 : μ exceptional ≤ ENNReal.ofReal
          (5 * (A.card : ℝ) * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := by
        calc
          μ exceptional ≤ ∑' p : W, weight p := hmeasure
          _ = ∑' x : {x : QSite L // x ∈ (A : Set (QSite L))},
                ∑' m : ℕ, ∑' U : RootedQPattern L x.1 m,
                  ∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U.1},
                    if r ≤ qPatternDiameter U.1 ∧
                        δ * (m : ℝ) ≤ Q ξ.1 then ENNReal.ofReal (w ξ.1) else 0 := hsumW
          _ ≤ ENNReal.ofReal
                ((A.card : ℝ) * (5 * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))))) := hsumX
          _ = ENNReal.ofReal
                (5 * (A.card : ℝ) * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ)))) := by
            congr 1
            ring
      have hsumNoB : (∑ x ∈ A, referenceIndicator (B x)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp [referenceIndicator, (show ¬ B x from hnoB x hx)]
      simpa [hsumNoB] using hbase0
    · have hsome : ∃ x ∈ A, B x := by
        by_contra h
        push_neg at h
        exact hnoB h
      obtain ⟨x, hxA, hxB⟩ := hsome
      have hsumB : 1 ≤ ∑ x ∈ A, referenceIndicator (B x) := by
        have hxterm : 1 ≤ referenceIndicator (B x) := by simp [referenceIndicator, hxB]
        exact hxterm.trans (Finset.single_le_sum (s := A)
          (f := fun y => referenceIndicator (B y))
          (fun y hy => by unfold referenceIndicator; split_ifs <;> norm_num) hxA)
      have hreal :
          1 ≤ 5 * (A.card : ℝ) *
              Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))) +
            ∑ x ∈ A, referenceIndicator (B x) := by
        have hnonneg : 0 ≤ 5 * (A.card : ℝ) *
            Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))) := by positivity
        linarith
      have hprob : μ exceptional ≤ 1 := by
        calc
          μ exceptional ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
          _ = 1 := MeasureTheory.measure_univ
      have hR : 1 ≤ ENNReal.ofReal
          (5 * (A.card : ℝ) * Real.exp (-((1 / 4 : ℝ) * lambda * (r : ℝ))) +
            ∑ x ∈ A, referenceIndicator (B x)) := by
        simpa using ENNReal.ofReal_le_ofReal hreal
      exact hprob.trans hR
  have hexponent :
      -((1 / 4 : ℝ) * lambda * (r : ℝ)) =
        -(1 / 4 : ℝ) * (a * δ - b - Real.log C₀) * (r : ℝ) := by
    simp [lambda]
  simpa [lambda, hexponent] using hbase

/- Statement — `lem:connecting-union-budget` on a finite quotient

Lean statement verbatim:
```lean
theorem quotientConnectingUnionBudget :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {L : AddSubgroup HexCoord} [Finite (QSite L)]
        {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ]
        (A : Finset (QSite L)) (r : ℕ) (B : QSite L → Prop)
        (exceptional : Set Ω)
        (occurs : QCollection L → Set Ω)
        (w : QCollection L → ℝ) (Q : QCollection L → ℝ)
        (a b δ C₀ : ℝ),
        0 < a → 0 ≤ b → 0 < δ → δ < 1 →
        (∀ ξ, 0 ≤ w ξ) →
        (∀ ξ, μ (occurs ξ) ≤ ENNReal.ofReal (w ξ)) →
        (∀ U : QPattern L, IsQPattern (L := L) U →
          (∑' ξ : {ξ : QCollection L // qCollectionUnion ξ = U},
            ENNReal.ofReal (Real.exp (a * Q ξ.1)) * ENNReal.ofReal (w ξ.1)) ≤
              ENNReal.ofReal (Real.exp (b * (U.card : ℝ)))) →
        (∀ x ∈ (A : Set (QSite L)), ∀ U : QPattern L,
          x ∈ U → IsQPattern (L := L) U → ∀ ξ,
          qCollectionUnion ξ = U →
          Q ξ < δ * (U.card : ℝ) → B x) →
        [∀ (x : QSite L) (m : ℕ), Fintype (RootedQPattern L x m)] →
        (∀ x : QSite L, ∀ m : ℕ,
          (Fintype.card (RootedQPattern L x m) : ℝ) ≤ C₀ ^ m) →
        1 ≤ a * δ - b - Real.log C₀ →
        exceptional ⊆ {ω | ∃ x ∈ (A : Set (QSite L)), ∃ U : QPattern L,
          x ∈ U ∧ IsQPattern (L := L) U ∧ r ≤ qPatternDiameter U ∧
          ∃ ξ, qCollectionUnion ξ = U ∧ ω ∈ occurs ξ} →
      μ exceptional ≤ ENNReal.ofReal
          (C * (A.card : ℝ) * Real.exp (-c * (a * δ - b - Real.log C₀) * (r : ℝ)) +
            ∑ x ∈ A, referenceIndicator (B x))
```

* `C,c` are chosen before the quotient; `[Finite (QSite L)]` is the finite-quotient source setting.
* The finite root set, radius, and reference events are `(A : Finset (QSite L))`, `r`, and `B`.
* Nonnegative envelopes and event domination are the first two assumptions after `a b δ C₀`.
* The fixed-pattern exponential budget and low-cost forcing are the next two assumptions.
* The rooted connected-triangle count is the Fintype and cardinal-bound pair over `RootedQPattern`.
* The exponential-tail condition is `1 ≤ a * δ - b - Real.log C₀`.
* The witness inclusion is the final assumption before the conclusion.
* The conclusion has the same constants for every finite quotient; this proof chooses `C = 5`
  and `c = 1/4`.
* Source: Lemma 6.11 [`lem:connecting-union-budget`].
-/

end TiltedIsing.Impl.Interface.QuotientBudget

end
