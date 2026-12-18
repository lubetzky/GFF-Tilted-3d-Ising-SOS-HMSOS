-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasConcreteGeometry
public import TiltedIsing.Impl.Ising.MatchingCylinderCarrierEquiv
public import TiltedIsing.Impl.Lozenge.TorusExactSector
import Mathlib.Tactic

/-!
# Finite-height tuples as images in the common contour carrier

The finite-height carrier consists of common-cylinder contours whose canonical fillings vanish
outside the two end slabs. Its inclusion into the unrestricted contour carrier is used on each
entry of an ordered Ursell tuple (§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open Filter

/-- The finite-height contour inclusion is injective. -/
theorem matchingSectorFiniteHeightContourInclusion_injective {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :
    Function.Injective (matchingSectorFiniteHeightContourInclusion M N) :=
  Subtype.val_injective

/-- Membership in the finite-image cutoff is exactly vanishing of every tuple filling on the two
end slabs. -/
theorem matchingSectorUrsellTupleAdmitted_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellTupleAdmitted M N K = true ↔
      ∀ i c, (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c ∨
          TiltedIsing.InTopSlab n Θ₁ Θ₂ N c) →
        filling (K.2 i) (QuotientAddGroup.mk c) = false := by
  classical
  constructor
  · intro h
    have himage : ∃ K₀ : MatchingSectorFiniteHeightUrsellTuple M N,
        matchingSectorFiniteHeightTupleInclusion M N K₀ = K := by
      simpa [matchingSectorUrsellTupleAdmitted] using h
    rcases himage with ⟨K₀, hK₀⟩
    rcases K with ⟨k, xs⟩
    rcases K₀ with ⟨l, ys⟩
    change (⟨l, fun i => matchingSectorFiniteHeightContourInclusion M N (ys i)⟩ :
      MatchingSectorUrsellTuple n Θ₁ Θ₂ M) = ⟨k, xs⟩ at hK₀
    have hk : l = k := congrArg Sigma.fst hK₀
    cases hk
    have hxs : (fun i => matchingSectorFiniteHeightContourInclusion M N (ys i)) = xs :=
      eq_of_heq (Sigma.ext_iff.mp hK₀).2
    intro i c hc
    have hi := congrFun hxs i
    change filling (xs i) (QuotientAddGroup.mk c) = false
    rw [← hi]
    rcases hc with hb | ht
    · exact (ys i).property.1 c hb
    · exact (ys i).property.2 c ht
  · intro h
    apply decide_eq_true_eq.mpr
    refine ⟨⟨K.1, fun i => ⟨K.2 i, ?_⟩⟩, ?_⟩
    · constructor
      · intro c hc
        exact h i c (Or.inl hc)
      · intro c hc
        exact h i c (Or.inr hc)
    · cases K
      rfl

/-- A unit-coordinate step does not decrease diagonal height. -/
private theorem matchingSectorHeight_add_unitVec {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (i : Fin 3) :
    contourSectorHeight n Θ₁ Θ₂ M
        (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) =
      contourSectorHeight n Θ₁ Θ₂ M q + diagonalFaceDensity n Θ₁ Θ₂ M i := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← QuotientAddGroup.mk_add]
  rw [contourSectorHeight_mk, contourSectorHeight_mk]
  fin_cases i <;>
    simp [diagonalHeightFunction, diagonalFaceDensity, TiltedIsing.unitVec,
      Prod.add_def, Prod.mk_add_mk] <;> ring

/-- A unit-coordinate step does not decrease the matching-cylinder height. -/
private theorem matchingSectorHeight_unitVec_le {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (i : Fin 3) :
    contourSectorHeight n Θ₁ Θ₂ M q ≤
      contourSectorHeight n Θ₁ Θ₂ M (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) := by
  rw [matchingSectorHeight_add_unitVec]
  have hρ : 0 ≤ diagonalFaceDensity n Θ₁ Θ₂ M i := by
    unfold diagonalFaceDensity
    positivity
  linarith

/-- Height increases by one under a diagonal translate. -/
private theorem matchingSectorHeight_add_diagonal {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    contourSectorHeight n Θ₁ Θ₂ M (q + QuotientAddGroup.mk (1, 1, 1)) =
      contourSectorHeight n Θ₁ Θ₂ M q + 1 := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← QuotientAddGroup.mk_add, contourSectorHeight_mk, contourSectorHeight_mk]
  have hsum : diagonalFaceDensity n Θ₁ Θ₂ M 0 +
      diagonalFaceDensity n Θ₁ Θ₂ M 1 +
      diagonalFaceDensity n Θ₁ Θ₂ M 2 = 1 := by
    have h := (diagonal_height_function_node n Θ₁ Θ₂ M).2.2.1
    simpa [diagonalHeightFunction] using h
  simp only [diagonalHeightFunction, Prod.add_def, Int.cast_add, Int.cast_one]
  nlinarith [hsum]

/-- Translation by a natural number of diagonal steps adds that amount to height. -/
private theorem matchingSectorHeight_diagWalk {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (j : ℕ) :
    contourSectorHeight n Θ₁ Θ₂ M
        (q + j • QuotientAddGroup.mk (1, 1, 1)) =
      contourSectorHeight n Θ₁ Θ₂ M q + (j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, AddMonoid.nsmul_succ]
    rw [show q + (j • QuotientAddGroup.mk (1, 1, 1) +
        QuotientAddGroup.mk (1, 1, 1)) =
        (q + j • QuotientAddGroup.mk (1, 1, 1)) +
          QuotientAddGroup.mk (1, 1, 1) by abel]
    rw [matchingSectorHeight_add_diagonal, ih]
    ring

/-- The common-carrier support records exactly the filling's disagreement bonds. -/
private theorem matchingSectorSupport_iff_fillingDisagrees {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) (i : Fin 3) :
    (q, i) ∈ γ.val ↔
      filling γ q ≠ filling γ (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h := (filling_spec γ).2 (c, i)
  simpa [project, QuotientAddGroup.mk_add] using h.symm

/-- Any unequal endpoints of a finite Boolean sequence have an unequal adjacent pair. -/
private theorem exists_adjacent_ne {α : Type*} [DecidableEq α]
    (f : ℕ → α) (k : ℕ) (h : f 0 ≠ f k) :
    ∃ j, j < k ∧ f j ≠ f (j + 1) := by
  induction k generalizing f with
  | zero => simp at h
  | succ k ih =>
    by_cases h01 : f 0 ≠ f 1
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h01⟩
    · have heq : f 0 = f 1 := by simpa using h01
      have htail : (fun j => f (j + 1)) 0 ≠ (fun j => f (j + 1)) k := by
        simpa only [Nat.zero_add] using (fun heq' => h (heq.trans heq'))
      rcases ih (fun j => f (j + 1)) htail with ⟨j, hj, hstep⟩
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      simpa [Nat.add_assoc] using hstep

/-- A changed diagonal step contains a changed coordinate bond; its plaquette belongs to the
contour support. -/
private theorem matchingSectorDiagonalStep_hasSupportBond {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M))
    (h : filling γ q ≠ filling γ (q + QuotientAddGroup.mk (1, 1, 1))) :
    ∃ i : Fin 3, ∃ q' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M),
      (q', i) ∈ γ.val ∧
      (q' = q ∨ q' = q + QuotientAddGroup.mk (TiltedIsing.unitVec 0) ∨
        q' = q + QuotientAddGroup.mk (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1)) := by
  classical
  by_contra hnone
  have h0 : filling γ q = filling γ
      (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) := by
    by_contra hneq
    exact hnone ⟨0, q,
      (matchingSectorSupport_iff_fillingDisagrees γ q 0).2 hneq, Or.inl rfl⟩
  have h1 : filling γ (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) =
      filling γ (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
        TiltedIsing.unitVec 1)) := by
    by_contra hneq
    exact hnone ⟨1, q + QuotientAddGroup.mk (TiltedIsing.unitVec 0),
      (matchingSectorSupport_iff_fillingDisagrees γ
        (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) 1).2 (by
          simpa [add_assoc] using hneq), Or.inr (Or.inl rfl)⟩
  have hvec : (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) +
      TiltedIsing.unitVec 2 = (1, 1, 1) := by
    ext <;> simp [TiltedIsing.unitVec]
  have hendpoint :
      (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1)) +
        QuotientAddGroup.mk (TiltedIsing.unitVec 2) =
        q + QuotientAddGroup.mk (1, 1, 1) := by
    calc
      _ = q + (QuotientAddGroup.mk (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) +
          QuotientAddGroup.mk (TiltedIsing.unitVec 2)) := by abel
      _ = q + QuotientAddGroup.mk
          ((TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) + TiltedIsing.unitVec 2) := by
            exact congrArg (fun x => q + x)
              (QuotientAddGroup.mk_add (contourSectorLattice n Θ₁ Θ₂ M)
                (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1)
                (TiltedIsing.unitVec 2)).symm
      _ = q + QuotientAddGroup.mk (1, 1, 1) := by
            exact congrArg (fun x : Cube =>
              q + (QuotientAddGroup.mk x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) hvec
  have h2 : filling γ (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
      TiltedIsing.unitVec 1)) = filling γ
        (q + QuotientAddGroup.mk (1, 1, 1)) := by
    by_contra hneq
    exact hnone ⟨2, q + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
      TiltedIsing.unitVec 1),
      (matchingSectorSupport_iff_fillingDisagrees γ
        (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
          TiltedIsing.unitVec 1)) 2).2 (by
            rw [hendpoint]
            exact hneq),
      Or.inr (Or.inr rfl)⟩
  exact h (h0.trans (h1.trans h2))

/-- A filling that is nonzero outside a height cutoff has a support plaquette in the exterior
boundary set. The crossing is found along the diagonal ray, whose coordinate steps each
nondecrease height (§6.6.1 [`sec:ising-bubbles`]; the exterior boundary layer). -/
private def matchingSectorDiagonalBoundary {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :
    Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :=
  {p | (N : ℝ) < |contourSectorHeight n Θ₁ Θ₂ M p.1|}

private theorem matchingSectorContour_nonzeroOutside_hasBoundary
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M))
    (hqN : (N : ℝ) < |contourSectorHeight n Θ₁ Θ₂ M q|
    ) (hq : filling γ q = true) :
    ∃ p ∈ γ.val, p ∈ matchingSectorDiagonalBoundary M N := by
  classical
  obtain ⟨H, hzero⟩ := (filling_spec γ).1
  let hqval := contourSectorHeight n Θ₁ Θ₂ M q
  by_cases hqpos : 0 ≤ hqval
  · have hqgt : (N : ℝ) < hqval := by
      simpa [hqval, abs_of_nonneg hqpos] using hqN
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (H - hqval))
    have hknat : H - hqval < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    let d : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) :=
      QuotientAddGroup.mk (1, 1, 1)
    let f : ℕ → Bool := fun j => filling γ (q + j • d)
    have hfar : H < contourSectorHeight n Θ₁ Θ₂ M (q + k • d) := by
      rw [matchingSectorHeight_diagWalk]
      dsimp [hqval] at hknat ⊢
      linarith
    have hfarpos : 0 < contourSectorHeight n Θ₁ Θ₂ M (q + k • d) := by
      rw [matchingSectorHeight_diagWalk]
      have hNnonneg : (0 : ℝ) ≤ N := by positivity
      have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      linarith
    have hfarzero : filling γ (q + k • d) = false := by
      apply hzero
      rw [abs_of_pos hfarpos]
      exact hfar
    have hends : f 0 ≠ f k := by
      simp [f, hq, hfarzero]
    obtain ⟨j, hj, hstep⟩ := exists_adjacent_ne f k hends
    let qj := q + j • d
    have hnext : q + (j + 1) • d = qj + QuotientAddGroup.mk (1, 1, 1) := by
      dsimp [qj, d]
      simp only [AddMonoid.nsmul_succ]
      abel
    have hdiag : filling γ qj ≠ filling γ
        (qj + QuotientAddGroup.mk (1, 1, 1)) := by
      dsimp [f, qj]
      rw [← hnext]
      exact hstep
    obtain ⟨i, q', hp, hprefix⟩ :=
      matchingSectorDiagonalStep_hasSupportBond γ qj hdiag
    have hqj : hqval ≤ contourSectorHeight n Θ₁ Θ₂ M qj := by
      dsimp [qj, hqval]
      rw [matchingSectorHeight_diagWalk]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hbase : hqval ≤ contourSectorHeight n Θ₁ Θ₂ M q' := by
      rcases hprefix with hq' | hq' | hq'
      · simpa [hq'] using hqj
      · rw [hq']
        exact hqj.trans (matchingSectorHeight_unitVec_le M qj 0)
      · rw [hq']
        have hfirst := matchingSectorHeight_unitVec_le M qj 0
        have hsecond := matchingSectorHeight_unitVec_le
          M (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) 1
        have heq01 : (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) +
            QuotientAddGroup.mk (TiltedIsing.unitVec 1) =
              qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
                TiltedIsing.unitVec 1) := by
          calc
            _ = qj + (QuotientAddGroup.mk (TiltedIsing.unitVec 0) +
                QuotientAddGroup.mk (TiltedIsing.unitVec 1)) := by abel
            _ = qj + QuotientAddGroup.mk
                (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) := by
              exact congrArg (fun x => qj + x)
                (QuotientAddGroup.mk_add (contourSectorLattice n Θ₁ Θ₂ M)
                  (TiltedIsing.unitVec 0) (TiltedIsing.unitVec 1)).symm
        have hstep2 : contourSectorHeight n Θ₁ Θ₂ M
            (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) ≤
          contourSectorHeight n Θ₁ Θ₂ M
            (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1)) := by
          calc
            _ ≤ contourSectorHeight n Θ₁ Θ₂ M
                ((qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) +
                  QuotientAddGroup.mk (TiltedIsing.unitVec 1)) := hsecond
            _ = _ := congrArg (contourSectorHeight n Θ₁ Θ₂ M) heq01
        exact hqj.trans (hfirst.trans hstep2)
    have hbasegt : (N : ℝ) < contourSectorHeight n Θ₁ Θ₂ M q' :=
      hqgt.trans_le hbase
    have hboundaryDiag : (q', i) ∈ matchingSectorDiagonalBoundary M N := by
      change (N : ℝ) < |contourSectorHeight n Θ₁ Θ₂ M q'|
      have hNnonneg : (0 : ℝ) ≤ N := by positivity
      have hpos : 0 < contourSectorHeight n Θ₁ Θ₂ M q' := by linarith
      rw [abs_of_pos hpos]
      exact hbasegt
    exact ⟨(q', i), hp, hboundaryDiag⟩
  · have hqneg : hqval < 0 := lt_of_not_ge hqpos
    have hqlt : hqval < -(N : ℝ) := by
      have habs : |hqval| = -hqval := abs_of_neg hqneg
      change (N : ℝ) < |hqval| at hqN
      rw [habs] at hqN
      linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (hqval + H))
    have hknat : hqval + H < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hknonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    let d : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) :=
      QuotientAddGroup.mk (1, 1, 1)
    let qstart := q - k • d
    have hstartrel : qstart + k • d = q := by
      dsimp [qstart]
      exact sub_add_cancel _ _
    have hstartEq : contourSectorHeight n Θ₁ Θ₂ M qstart + (k : ℝ) = hqval := by
      have h := matchingSectorHeight_diagWalk M qstart k
      rw [hstartrel] at h
      exact h.symm
    have hstartNeg : contourSectorHeight n Θ₁ Θ₂ M qstart < 0 := by
      linarith
    have hstartFar : H < |contourSectorHeight n Θ₁ Θ₂ M qstart| := by
      rw [abs_of_neg hstartNeg]
      linarith
    have hstartzero : filling γ qstart = false := hzero qstart hstartFar
    let f : ℕ → Bool := fun j => filling γ (qstart + j • d)
    have hends : f 0 ≠ f k := by
      simp [f, hstartzero, hstartrel, hq]
    obtain ⟨j, hj, hstep⟩ := exists_adjacent_ne f k hends
    let qj := qstart + j • d
    have hnext : qstart + (j + 1) • d = qj + QuotientAddGroup.mk (1, 1, 1) := by
      dsimp [qj, d]
      simp only [AddMonoid.nsmul_succ]
      abel
    have hdiag : filling γ qj ≠ filling γ
        (qj + QuotientAddGroup.mk (1, 1, 1)) := by
      dsimp [f, qj]
      rw [← hnext]
      exact hstep
    obtain ⟨i, q', hp, hprefix⟩ :=
      matchingSectorDiagonalStep_hasSupportBond γ qj hdiag
    have hqj : contourSectorHeight n Θ₁ Θ₂ M qj ≤ hqval := by
      dsimp [qj]
      rw [matchingSectorHeight_diagWalk]
      have hjle : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt hj)
      linarith
    have hprefixUpper : contourSectorHeight n Θ₁ Θ₂ M q' ≤
        contourSectorHeight n Θ₁ Θ₂ M
          (qj + QuotientAddGroup.mk (1, 1, 1)) := by
      have hvec : (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) +
          TiltedIsing.unitVec 2 = (1, 1, 1) := by
        ext <;> simp [TiltedIsing.unitVec]
      have h0 := matchingSectorHeight_unitVec_le M qj 0
      have h1 := matchingSectorHeight_unitVec_le
        M (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) 1
      have h2 := matchingSectorHeight_unitVec_le
        M (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
          TiltedIsing.unitVec 1)) 2
      have heq01 : (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) +
          QuotientAddGroup.mk (TiltedIsing.unitVec 1) =
            qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
              TiltedIsing.unitVec 1) := by
        calc
          _ = qj + (QuotientAddGroup.mk (TiltedIsing.unitVec 0) +
              QuotientAddGroup.mk (TiltedIsing.unitVec 1)) := by abel
          _ = qj + QuotientAddGroup.mk
              (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) := by
            exact congrArg (fun x => qj + x)
              (QuotientAddGroup.mk_add (contourSectorLattice n Θ₁ Θ₂ M)
                (TiltedIsing.unitVec 0) (TiltedIsing.unitVec 1)).symm
      have hvec012 : (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) +
          TiltedIsing.unitVec 2 = (1, 1, 1) := by
        ext <;> simp [TiltedIsing.unitVec]
      have heq12 : (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
          TiltedIsing.unitVec 1)) + QuotientAddGroup.mk (TiltedIsing.unitVec 2) =
            qj + QuotientAddGroup.mk (1, 1, 1) := by
        calc
          _ = qj + (QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
              TiltedIsing.unitVec 1) + QuotientAddGroup.mk (TiltedIsing.unitVec 2)) := by abel
          _ = qj + QuotientAddGroup.mk ((TiltedIsing.unitVec 0 +
              TiltedIsing.unitVec 1) + TiltedIsing.unitVec 2) := by
            exact congrArg (fun x => qj + x)
              (QuotientAddGroup.mk_add (contourSectorLattice n Θ₁ Θ₂ M)
                (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1)
                (TiltedIsing.unitVec 2)).symm
          _ = qj + QuotientAddGroup.mk (1, 1, 1) := by
            exact congrArg (fun x => qj + x) (congrArg QuotientAddGroup.mk hvec012)
      have h01 : contourSectorHeight n Θ₁ Θ₂ M
          (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) ≤
          contourSectorHeight n Θ₁ Θ₂ M
            (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
              TiltedIsing.unitVec 1)) := by
        calc
          _ ≤ contourSectorHeight n Θ₁ Θ₂ M
              ((qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) +
                QuotientAddGroup.mk (TiltedIsing.unitVec 1)) := h1
          _ = _ := congrArg (contourSectorHeight n Θ₁ Θ₂ M) heq01
      have h12 : contourSectorHeight n Θ₁ Θ₂ M
          (qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
            TiltedIsing.unitVec 1)) ≤
          contourSectorHeight n Θ₁ Θ₂ M
            (qj + QuotientAddGroup.mk (1, 1, 1)) := by
        calc
          _ ≤ contourSectorHeight n Θ₁ Θ₂ M
              ((qj + QuotientAddGroup.mk (TiltedIsing.unitVec 0 +
                TiltedIsing.unitVec 1)) + QuotientAddGroup.mk (TiltedIsing.unitVec 2)) := h2
          _ = _ := congrArg (contourSectorHeight n Θ₁ Θ₂ M) heq12
      rcases hprefix with hq' | hq' | hq'
      · simpa [hq'] using h0.trans (h01.trans h12)
      · simpa [hq'] using h01.trans h12
      · simpa [hq'] using h12
    have hdiagEnd : contourSectorHeight n Θ₁ Θ₂ M
        (qj + QuotientAddGroup.mk (1, 1, 1)) ≤ hqval := by
      calc
        _ = contourSectorHeight n Θ₁ Θ₂ M (qstart + (j + 1) • d) := by
          rw [← hnext]
        _ = contourSectorHeight n Θ₁ Θ₂ M qstart + ((j + 1 : ℕ) : ℝ) :=
          matchingSectorHeight_diagWalk M qstart (j + 1)
        _ ≤ hqval := by
          have hj1le : j + 1 ≤ k := Nat.succ_le_of_lt hj
          have hj1cast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj1le
          linarith [hstartEq]
    have hbase : contourSectorHeight n Θ₁ Θ₂ M q' ≤ hqval :=
      hprefixUpper.trans hdiagEnd
    have hbaseLt : contourSectorHeight n Θ₁ Θ₂ M q' < -(N : ℝ) :=
      hbase.trans_lt hqlt
    have hboundary : (q', i) ∈ matchingSectorDiagonalBoundary M N := by
      change (N : ℝ) < |contourSectorHeight n Θ₁ Θ₂ M q'|
      have hNnonneg : (0 : ℝ) ≤ N := by positivity
      have hneg : contourSectorHeight n Θ₁ Θ₂ M q' < 0 :=
        lt_of_lt_of_le hbaseLt (neg_nonpos.mpr hNnonneg)
      rw [abs_of_neg hneg]
      linarith
    exact ⟨(q', i), hp, hboundary⟩

/-! ### Node-level omission and exhaustion for the finite-image cutoff -/

private theorem matchingSectorGammaCompatible {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M := by
  change (∀ p : HexCoord,
    matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M)
      ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ = physicalPeriods n Θ₁ Θ₂ p) at hM
  intro p
  have hp := congrArg (fun q : Cube => q.2.2) (hM p)
  change matchingHeight
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (diagonalPeriods n Θ₁ Θ₂ p) = _ at hp
  have hp' : matchingHeight
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (diagonalPeriods n Θ₁ Θ₂ p) =
        -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) := by
    simpa [physicalPeriods] using hp
  calc
    _ = -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) := hp'
    _ = -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ)) := by ring

private theorem matchingSectorDensity_two_pos {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    0 < diagonalFaceDensity n Θ₁ Θ₂ M 2 := by
  have hΓ := matchingSectorGammaCompatible M hM
  have hcounts := (exactSector_orientationCounts n Θ₁ Θ₂ M).mp hΓ
  have hcount : lozengeCount n Θ₁ Θ₂ M 2 = (n : ℕ) * (n : ℕ) := by
    simpa [physicalTorusOrientationCounts] using hcounts 2
  rw [diagonalFaceDensity, hcount]
  unfold torusArea
  positivity

private def matchingSectorPhysicalCenterHeight (n Θ₁ Θ₂ : ℕ+)
    (c : Cube) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

private theorem matchingSectorBottomSlab_iff_center {n Θ₁ Θ₂ : ℕ+} (N : ℕ)
    (c : Cube) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c ↔
      matchingSectorPhysicalCenterHeight n Θ₁ Θ₂ c < -(N : ℝ) := by
  rcases c with ⟨x, y, z⟩
  unfold TiltedIsing.InBottomSlab matchingSectorPhysicalCenterHeight
  change (z : ℝ) + 1 / 2 < -(N : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ↔ _
  constructor <;> intro h <;> linarith

private theorem matchingSectorTopSlab_iff_center {n Θ₁ Θ₂ : ℕ+} (N : ℕ)
    (c : Cube) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ N c ↔
      (N : ℝ) < matchingSectorPhysicalCenterHeight n Θ₁ Θ₂ c := by
  rcases c with ⟨x, y, z⟩
  unfold TiltedIsing.InTopSlab matchingSectorPhysicalCenterHeight
  change (N : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) <
      (z : ℝ) + 1 / 2 ↔ _
  constructor <;> intro h <;> linarith

private theorem matchingSectorScaledPhysicalCenterHeight {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (c : Cube) :
    diagonalFaceDensity n Θ₁ Θ₂ M 2 * matchingSectorPhysicalCenterHeight n Θ₁ Θ₂ c =
      diagonalHeightFunction n Θ₁ Θ₂ M c + 1 / 2 := by
  let A : ℝ := (n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)
  have hΓ := matchingSectorGammaCompatible M hM
  have hcounts := (exactSector_orientationCounts n Θ₁ Θ₂ M).mp hΓ
  have hcount₀ : lozengeCount n Θ₁ Θ₂ M 0 =
      (n : ℕ) * (Θ₁ : ℕ) := by
    simpa [physicalTorusOrientationCounts] using hcounts 0
  have hcount₁ : lozengeCount n Θ₁ Θ₂ M 1 =
      (n : ℕ) * (Θ₂ : ℕ) := by
    simpa [physicalTorusOrientationCounts] using hcounts 1
  have hcount₂ : lozengeCount n Θ₁ Θ₂ M 2 =
      (n : ℕ) * (n : ℕ) := by
    simpa [physicalTorusOrientationCounts] using hcounts 2
  have harea : (torusArea n Θ₁ Θ₂ : ℝ) = (n : ℝ) * A := by
    unfold torusArea
    dsimp [A]
    push_cast
    ring
  have hρ₀ : diagonalFaceDensity n Θ₁ Θ₂ M 0 = (Θ₁ : ℝ) / A := by
    rw [diagonalFaceDensity, hcount₀, harea]
    dsimp [A]
    have hn : (n : ℝ) ≠ 0 := by positivity
    have hA : (n : ℝ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) ≠ 0 := by positivity
    push_cast
    field_simp [hn, hA]
  have hρ₁ : diagonalFaceDensity n Θ₁ Θ₂ M 1 = (Θ₂ : ℝ) / A := by
    rw [diagonalFaceDensity, hcount₁, harea]
    dsimp [A]
    have hn : (n : ℝ) ≠ 0 := by positivity
    have hA : (n : ℝ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) ≠ 0 := by positivity
    push_cast
    field_simp [hn, hA]
  have hρ₂ : diagonalFaceDensity n Θ₁ Θ₂ M 2 = (n : ℝ) / A := by
    rw [diagonalFaceDensity, hcount₂, harea]
    dsimp [A]
    have hn : (n : ℝ) ≠ 0 := by positivity
    have hA : (n : ℝ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) ≠ 0 := by positivity
    push_cast
    field_simp [hn, hA]
  dsimp [matchingSectorPhysicalCenterHeight, diagonalHeightFunction]
  rw [hρ₀, hρ₁, hρ₂]
  dsimp [A]
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hA : (n : ℝ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) ≠ 0 := by positivity
  push_cast
  field_simp [hn, hA] <;> ring

private theorem matchingSectorMk_add_nsmul {L : AddSubgroup Cube} (c v : Cube) (j : ℕ) :
    (QuotientAddGroup.mk (c + j • v) : CubeClass L) =
      QuotientAddGroup.mk c + j • QuotientAddGroup.mk v := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [AddMonoid.nsmul_succ]
    rw [show c + (j • v + v) = (c + j • v) + v by abel,
      QuotientAddGroup.mk_add, ih]
    abel

private theorem matchingSectorMk_sub_nsmul {L : AddSubgroup Cube} (c v : Cube) (j : ℕ) :
    (QuotientAddGroup.mk (c - j • v) : CubeClass L) =
      QuotientAddGroup.mk c - j • QuotientAddGroup.mk v := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [AddMonoid.nsmul_succ]
    rw [show c - (j • v + v) = (c - j • v) - v by abel,
      QuotientAddGroup.mk_sub, ih]
    abel

private theorem matchingSectorTopSlab_add_vertical {n Θ₁ Θ₂ : ℕ+} (N : ℕ)
    (c : Cube) (j : ℕ) (hc : TiltedIsing.InTopSlab n Θ₁ Θ₂ N c) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ N
      (c + j • TiltedIsing.unitVec 2) := by
  rcases c with ⟨x, y, z⟩
  simp [TiltedIsing.InTopSlab, TiltedIsing.unitVec, Prod.smul_def,
    Prod.add_def] at hc ⊢
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  linarith

private theorem matchingSectorBottomSlab_sub_vertical {n Θ₁ Θ₂ : ℕ+} (N : ℕ)
    (c : Cube) (j : ℕ) (hc : TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ N
      (c - j • TiltedIsing.unitVec 2) := by
  rcases c with ⟨x, y, z⟩
  simp [TiltedIsing.InBottomSlab, TiltedIsing.unitVec, Prod.smul_def,
    Prod.add_def] at hc ⊢
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  linarith

private theorem matchingSectorContour_topSlabTrue_hasBoundary
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) (c : Cube)
    (hc : TiltedIsing.InTopSlab n Θ₁ Θ₂ N c)
    (hfill : filling γ (QuotientAddGroup.mk c) = true) :
    ∃ p ∈ γ.val, p ∈ matchingSectorUrsellTupleBoundary M N := by
  classical
  let ρ := diagonalFaceDensity n Θ₁ Θ₂ M 2
  have hρ : 0 < ρ := matchingSectorDensity_two_pos M hM
  obtain ⟨H, hzero⟩ := (filling_spec γ).1
  let H₀ := max H 0
  have hH₀ : H ≤ H₀ := le_max_left _ _
  have hH₀nonneg : 0 ≤ H₀ := le_max_right _ _
  let e : Cube := TiltedIsing.unitVec 2
  let d : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := QuotientAddGroup.mk e
  let q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := QuotientAddGroup.mk c
  have hwalk : ∀ j : ℕ,
      contourSectorHeight n Θ₁ Θ₂ M (q + j • d) =
        contourSectorHeight n Θ₁ Θ₂ M q + (j : ℝ) * ρ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, AddMonoid.nsmul_succ]
      rw [show q + (j • d + d) = (q + j • d) + d by abel]
      rw [matchingSectorHeight_add_unitVec, ih]
      dsimp [d, e, ρ]
      ring
  have hmkWalk : ∀ j : ℕ,
      (QuotientAddGroup.mk (c + j • e) :
        CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) = q + j • d := by
    intro j
    simpa [q, d] using matchingSectorMk_add_nsmul
      (contourSectorLattice n Θ₁ Θ₂ M) c e j
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 ((H₀ -
    contourSectorHeight n Θ₁ Θ₂ M q) / ρ))
  have hk' : (H₀ - contourSectorHeight n Θ₁ Θ₂ M q) / ρ < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hk
  have hfar : H₀ < contourSectorHeight n Θ₁ Θ₂ M (q + k • d) := by
    rw [hwalk]
    have := (div_lt_iff₀ hρ).mp hk'
    linarith
  have hfarpos : 0 < contourSectorHeight n Θ₁ Θ₂ M (q + k • d) :=
    lt_of_le_of_lt hH₀nonneg hfar
  have hfarzero : filling γ (q + k • d) = false := by
    apply hzero
    rw [abs_of_pos hfarpos]
    linarith
  let f : ℕ → Bool := fun j => filling γ (q + j • d)
  have hends : f 0 ≠ f k := by
    dsimp [f]
    simp only [zero_nsmul, add_zero]
    rw [hfill, hfarzero]
    decide
  obtain ⟨j, hj, hstep⟩ := exists_adjacent_ne f k hends
  let c' := c + j • e
  have hcTop : TiltedIsing.InTopSlab n Θ₁ Θ₂ N c' := by
    dsimp [c']
    exact matchingSectorTopSlab_add_vertical N c j hc
  have hcube : c' + e = c + (j + 1) • e := by
    dsimp [c', e]
    ext <;> simp [TiltedIsing.unitVec, Prod.smul_def] <;> ring
  have hleft : (QuotientAddGroup.mk c' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) =
      q + j • d := by simpa [c', q, d] using hmkWalk j
  have hright : (QuotientAddGroup.mk (c' + e) :
      CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) = q + (j + 1) • d := by
    rw [hcube]
    exact hmkWalk (j + 1)
  have hdis : filling γ (QuotientAddGroup.mk c') ≠
      filling γ (QuotientAddGroup.mk (c' + e)) := by
    rw [hleft, hright]
    exact hstep
  have hp : (QuotientAddGroup.mk c', (2 : Fin 3)) ∈ γ.val :=
    (matchingSectorSupport_iff_fillingDisagrees γ
      (QuotientAddGroup.mk c') 2).2 (by simpa [e] using hdis)
  refine ⟨(QuotientAddGroup.mk c', 2), hp, ?_⟩
  change ∃ c₀, QuotientAddGroup.mk c' = QuotientAddGroup.mk c₀ ∧
    (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c₀ ∨ TiltedIsing.InTopSlab n Θ₁ Θ₂ N c₀)
  exact ⟨c', rfl, Or.inr hcTop⟩

private theorem matchingSectorContour_bottomSlabTrue_hasBoundary
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) (c : Cube)
    (hc : TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c)
    (hfill : filling γ (QuotientAddGroup.mk c) = true) :
    ∃ p ∈ γ.val, p ∈ matchingSectorUrsellTupleBoundary M N := by
  classical
  let ρ := diagonalFaceDensity n Θ₁ Θ₂ M 2
  have hρ : 0 < ρ := matchingSectorDensity_two_pos M hM
  obtain ⟨H, hzero⟩ := (filling_spec γ).1
  let H₀ := max H 0
  have hH₀ : H ≤ H₀ := le_max_left _ _
  have hH₀nonneg : 0 ≤ H₀ := le_max_right _ _
  let e : Cube := TiltedIsing.unitVec 2
  let d : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := QuotientAddGroup.mk e
  let q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := QuotientAddGroup.mk c
  have hwalk : ∀ j : ℕ,
      contourSectorHeight n Θ₁ Θ₂ M (q - j • d) =
        contourSectorHeight n Θ₁ Θ₂ M q - (j : ℝ) * ρ := by
    have hminus (x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
        contourSectorHeight n Θ₁ Θ₂ M (x - d) =
          contourSectorHeight n Θ₁ Θ₂ M x - ρ := by
      have h := matchingSectorHeight_add_unitVec M (x - d) 2
      have heq : (x - d) + d = x := by abel
      rw [heq] at h
      dsimp [ρ, d, e] at h ⊢
      linarith
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, AddMonoid.nsmul_succ]
      rw [show q - (j • d + d) = (q - j • d) - d by abel]
      rw [hminus, ih]
      ring
  have hmkWalk : ∀ j : ℕ,
      (QuotientAddGroup.mk (c - j • e) :
        CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) = q - j • d := by
    intro j
    simpa [q, d] using matchingSectorMk_sub_nsmul
      (contourSectorLattice n Θ₁ Θ₂ M) c e j
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 ((contourSectorHeight n Θ₁ Θ₂ M q + H₀) / ρ))
  have hk' : (contourSectorHeight n Θ₁ Θ₂ M q + H₀) / ρ < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hk
  have hfar : contourSectorHeight n Θ₁ Θ₂ M (q - k • d) < -H₀ := by
    rw [hwalk]
    have := (div_lt_iff₀ hρ).mp hk'
    linarith
  have hfarneg : contourSectorHeight n Θ₁ Θ₂ M (q - k • d) < 0 :=
    lt_of_lt_of_le hfar (neg_nonpos.mpr hH₀nonneg)
  have hfarzero : filling γ (q - k • d) = false := by
    apply hzero
    rw [abs_of_neg hfarneg]
    linarith
  let f : ℕ → Bool := fun j => filling γ (q - j • d)
  have hends : f 0 ≠ f k := by
    dsimp [f]
    simp only [zero_nsmul, sub_zero]
    rw [hfill, hfarzero]
    decide
  obtain ⟨j, hj, hstep⟩ := exists_adjacent_ne f k hends
  let c' := c - (j + 1) • e
  have hcBottom : TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c' := by
    dsimp [c']
    exact matchingSectorBottomSlab_sub_vertical N c (j + 1) hc
  have hcube : c' + e = c - j • e := by
    dsimp [c', e]
    ext <;> simp [TiltedIsing.unitVec, Prod.smul_def] <;> ring
  have hleft : (QuotientAddGroup.mk c' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) =
      q - (j + 1) • d := by simpa [c', q, d] using hmkWalk (j + 1)
  have hright : (QuotientAddGroup.mk (c' + e) :
      CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) = q - j • d := by
    rw [hcube]
    exact hmkWalk j
  have hdis : filling γ (QuotientAddGroup.mk c') ≠
      filling γ (QuotientAddGroup.mk (c' + e)) := by
    rw [hleft, hright]
    have hstep' : filling γ (q - j • d) ≠ filling γ (q - (j + 1) • d) := by
      simpa [f] using hstep
    exact hstep'.symm
  have hp : (QuotientAddGroup.mk c', (2 : Fin 3)) ∈ γ.val :=
    (matchingSectorSupport_iff_fillingDisagrees γ
      (QuotientAddGroup.mk c') 2).2 (by simpa [e] using hdis)
  refine ⟨(QuotientAddGroup.mk c', 2), hp, ?_⟩
  change ∃ c₀, QuotientAddGroup.mk c' = QuotientAddGroup.mk c₀ ∧
    (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c₀ ∨ TiltedIsing.InTopSlab n Θ₁ Θ₂ N c₀)
  exact ⟨c', rfl, Or.inl hcBottom⟩

/-- A tuple omitted by the finite-height image cutoff touches an exterior boundary plaquette. -/
theorem matchingSectorUrsellTuple_missing_touchesBoundary
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hmiss : matchingSectorUrsellTupleAdmitted M N K = false) :
    ClusterMeetsSet matchingSectorUrsellTupleTouches K
      (matchingSectorUrsellTupleBoundary M N) := by
  classical
  have hnot : ¬ ∀ i c, (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c ∨
      TiltedIsing.InTopSlab n Θ₁ Θ₂ N c) →
        filling (K.2 i) (QuotientAddGroup.mk c) = false := by
    intro h
    have ht := (matchingSectorUrsellTupleAdmitted_iff M N K).2 h
    rw [hmiss] at ht
    contradiction
  push_neg at hnot
  rcases hnot with ⟨i, c, hcslab, hqne⟩
  have hq : filling (K.2 i) (QuotientAddGroup.mk c) = true := by
    cases hv : filling (K.2 i) (QuotientAddGroup.mk c) <;> simp_all
  rcases hcslab with hbottom | htop
  · obtain ⟨p, hp, hpB⟩ := matchingSectorContour_bottomSlabTrue_hasBoundary
      M hM N (K.2 i) c hbottom hq
    refine ⟨p, hpB, ?_⟩
    have hps : p ∈ matchingSectorUrsellTupleSupport K :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    exact (matchingSectorUrsellTupleTouches_iff K p).2
      ⟨p, hps, Or.inl rfl⟩
  · obtain ⟨p, hp, hpB⟩ := matchingSectorContour_topSlabTrue_hasBoundary
      M hM N (K.2 i) c htop hq
    refine ⟨p, hpB, ?_⟩
    have hps : p ∈ matchingSectorUrsellTupleSupport K :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    exact (matchingSectorUrsellTupleTouches_iff K p).2
      ⟨p, hps, Or.inl rfl⟩

/-- Every fixed common-carrier tuple eventually lies in the physical finite-cylinder image. -/
theorem matchingSectorUrsellTuple_eventually_admitted
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    ∀ᶠ N : ℕ in atTop,
      matchingSectorUrsellTupleAdmitted M N K = true := by
  classical
  let ρ := diagonalFaceDensity n Θ₁ Θ₂ M 2
  have hρ : 0 < ρ := matchingSectorDensity_two_pos M hM
  let H : Fin (K.1 + 1) → ℝ := fun i => max (filling_spec (K.2 i)).1.choose 0
  let B : Fin (K.1 + 1) → ℕ := fun i => ⌈(H i + 1 / 2) / ρ⌉₊
  let N₀ := Finset.univ.sup B
  have hBi : ∀ i, B i ≤ N₀ := by
    intro i
    exact Finset.le_sup (Finset.mem_univ i)
  filter_upwards [eventually_atTop.2 ⟨N₀, fun N hN => hN⟩] with N hN
  apply (matchingSectorUrsellTupleAdmitted_iff M N K).2
  intro i c hslab
  let q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := QuotientAddGroup.mk c
  cases hfill : filling (K.2 i) q with
  | false => simpa [q] using hfill
  | true =>
    have hH : (filling_spec (K.2 i)).1.choose ≤ H i := le_max_left _ _
    have hHnonneg : 0 ≤ H i := le_max_right _ _
    have hheight : |contourSectorHeight n Θ₁ Θ₂ M q| ≤ H i := by
      by_contra hnot
      have hgt : H i < |contourSectorHeight n Θ₁ Θ₂ M q| := lt_of_not_ge hnot
      have hzero := (filling_spec (K.2 i)).1.choose_spec q
        (lt_of_le_of_lt hH hgt)
      rw [hfill] at hzero
      contradiction
    have hscaled : ρ * matchingSectorPhysicalCenterHeight n Θ₁ Θ₂ c =
        contourSectorHeight n Θ₁ Θ₂ M q + 1 / 2 := by
      rw [contourSectorHeight_mk]
      exact matchingSectorScaledPhysicalCenterHeight M hM c
    have hratio : (H i + 1 / 2) / ρ ≤ (N : ℝ) := by
      have hceil : (H i + 1 / 2) / ρ ≤ (B i : ℝ) := Nat.le_ceil _
      have hBN : B i ≤ N := le_trans (hBi i) hN
      exact hceil.trans (by exact_mod_cast hBN)
    have hreserve : H i + 1 / 2 ≤ ρ * (N : ℝ) := by
      calc
        H i + 1 / 2 ≤ (N : ℝ) * ρ := (div_le_iff₀ hρ).mp hratio
        _ = ρ * (N : ℝ) := by ring
    rcases hslab with hbottom | htop
    · have hcenter : matchingSectorPhysicalCenterHeight n Θ₁ Θ₂ c < -(N : ℝ) :=
        (matchingSectorBottomSlab_iff_center N c).mp hbottom
      have hscaledLt := mul_lt_mul_of_pos_left hcenter hρ
      rw [show ρ * -(N : ℝ) = -(ρ * (N : ℝ)) by ring] at hscaledLt
      have hheightLower : -(H i + 1 / 2) ≤
          contourSectorHeight n Θ₁ Θ₂ M q + 1 / 2 := by
        have := (neg_le_abs (contourSectorHeight n Θ₁ Θ₂ M q))
        linarith [hheight]
      rw [← hscaled] at hheightLower
      linarith
    · have hcenter : (N : ℝ) < matchingSectorPhysicalCenterHeight n Θ₁ Θ₂ c :=
        (matchingSectorTopSlab_iff_center N c).mp htop
      have hscaledLt := mul_lt_mul_of_pos_left hcenter hρ
      have hheightUpper : contourSectorHeight n Θ₁ Θ₂ M q + 1 / 2 ≤
          H i + 1 / 2 := by
        have := le_abs_self (contourSectorHeight n Θ₁ Θ₂ M q)
        linarith [hheight]
      rw [← hscaled] at hheightUpper
      linarith

end TiltedIsing.Impl.Ising

end
