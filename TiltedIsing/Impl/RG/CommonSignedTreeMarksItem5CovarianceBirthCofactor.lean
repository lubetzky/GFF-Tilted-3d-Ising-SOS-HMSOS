-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthRows

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SineResidual
import Mathlib.Tactic

/-! # A signed cofactor birth on both charts -/

public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

private theorem centeredGramVector_le {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ R : ℝ} (A : JetKernelTreeShellControl g κ s c₁ cΓ)
    (U : JetLeg × Pt → A.gramSpace)
    (l : JetLeg) (x : Pt) (a : Option (Fin 2)) :
    letI := A.normedGroup
    letI := A.innerSpace
    (‖U (l, x)‖ ≤ Real.sqrt (cΓ * s) * s ^ l.2.order) →
    (a.isSome → 0 ≤ R ∧ ∀ y z, ‖U (l, y) - U (l, z)‖ ≤
      R * ‖jetShellSite y - jetShellSite z‖ * ‖U (l, z)‖) →
    ‖item5SineGramVector (fun y => U (l, y)) a x‖ ≤
      Real.sqrt (cΓ * s) * item5CenteredLegCost R s a l := by
  letI group := A.normedGroup
  letI space := A.innerSpace
  intro hU hdisp
  cases a with
  | none => simpa only [item5SineGramVector, item5CenteredLegCost, Option.elim_none, one_mul] using hU
  | some i =>
    obtain ⟨hR, h⟩ := hdisp rfl
    simpa only [item5SineGramVector, item5CenteredLegCost, Option.elim_some, mul_left_comm] using
      (norm_sineCentral_le_of_displacement (fun y => U (l, y)) i x h).trans
        (mul_le_mul_of_nonneg_left hU hR)

private theorem centeredPairing_has_gram {D : KernelChart} (j : ℕ)
    {g : JetKernelOneStepPairingData D.p} {κ c₁ cΓ M : ℝ}
    (hg : D.item5ShellControl j g κ c₁ cΓ M) {q : ℕ}
    (a a' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, a i = none) ∧ (∀ k, a' k = none)) :
    let s := infraredScale D.shell j
    ∃ (E : Type) (N : NormedAddCommGroup E), letI := N
      ∃ (I : InnerProductSpace ℂ E) (L R : Fin q → E), letI := I
      (∀ i k, sineWickCovariance g.value (a i) (a' k) (l i) (m k) = ⟪L i, R k⟫_ℂ) ∧
      (∀ i, ‖L i‖ ≤ Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (a i) (l i).1) ∧
      (∀ k, ‖R k‖ ≤ Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (a' k) (m k).1) := by
  intro s
  let Realized : Prop :=
    ∃ (E : Type) (N : NormedAddCommGroup E), letI := N
      ∃ (I : InnerProductSpace ℂ E) (L R : Fin q → E), letI := I
      (∀ i k, sineWickCovariance g.value (a i) (a' k) (l i) (m k) = ⟪L i, R k⟫_ℂ) ∧
      (∀ i, ‖L i‖ ≤ Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (a i) (l i).1) ∧
      (∀ k, ‖R k‖ ≤ Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (a' k) (m k).1)
  change Realized
  have build {rate : ℝ} (A : JetKernelTreeShellControl g rate s c₁ cΓ)
      (hd : ((∃ i, (a i).isSome) ∨ (∃ k, (a' k).isSome)) →
        0 ≤ M * s ∧ A.HasDisplacementBound (M * s)) : Realized := by
    letI group := A.normedGroup
    letI space := A.innerSpace
    let L i := item5SineGramVector (fun y => A.left ((l i).1, y)) (a i) (l i).2
    let R k := item5SineGramVector (fun y => A.right ((m k).1, y)) (a' k) (m k).2
    refine ⟨A.gramSpace, group, space, L, R, ?_, ?_, ?_⟩
    · intro i k
      simp only [sineWickCovariance, A.gram]
      exact sineWickPairing_eq_inner (a i) (a' k) (fun y => A.left ((l i).1, y))
        (fun y => A.right ((m k).1, y)) (l i).2 (m k).2
    · intro i
      exact centeredGramVector_le A A.left (l i).1 (l i).2 (a i) (A.left_bound (l i)) fun hi =>
        let h := hd (Or.inl ⟨i, hi⟩)
        ⟨h.1, h.2.1 (l i).1⟩
    · intro k
      exact centeredGramVector_le A A.right (m k).1 (m k).2 (a' k) (A.right_bound (m k)) fun hk =>
        let h := hd (Or.inr ⟨k, hk⟩)
        ⟨h.1, h.2.2 (m k).1⟩
  have plain (A : JetKernelTreeShellControl g κ s c₁ cΓ)
      (h₀ : ∀ i, a i = none) (h₁ : ∀ k, a' k = none) : Realized := by
    apply build A
    rintro (⟨i, hi⟩ | ⟨k, hk⟩)
    · simp only [h₀ i, Option.isSome_none, Bool.false_eq_true] at hi
    · simp only [h₁ k, Option.isSome_none, Bool.false_eq_true] at hk
  cases hl : D.loc with
  | taylor =>
    have hnone := haxes.resolve_left (fun h => by simp [hl] at h)
    obtain ⟨A⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := by
      simpa only [KernelChart.item5ShellControl, hl] using hg
    exact plain A hnone.1 hnone.2
  | sine =>
    cases j with
    | zero =>
      have hnone := haxes.resolve_left (fun h => Nat.not_lt_zero _ h.2)
      obtain ⟨A⟩ : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hl] using hg
      exact plain A hnone.1 hnone.2
    | succ j =>
      obtain ⟨A⟩ : Nonempty (SineBranchShellControl g κ s c₁ cΓ M) := by
        simpa only [KernelChart.item5ShellControl, hl] using hg
      letI group := A.shell.normedGroup
      apply build A.shell
      intro _
      refine ⟨A.radius_nonneg.trans A.radius_le, ?_, ?_⟩
      · intro leg y z
        exact (A.displacement.1 leg y z).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A.radius_le (norm_nonneg _))
            (norm_nonneg (A.shell.left (leg, z))))
      · intro leg y z
        exact (A.displacement.2 leg y z).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A.radius_le (norm_nonneg _))
            (norm_nonneg (A.shell.right (leg, z))))

namespace Item5PrescribedExpansion

/-- The whole cofactor integral of a selected covariance birth at the
original forest point. A complete signed sine entry is bounded once by
the relative budget, and all surviving rows and columns use the ordinary
endpoint Gram bounds. Plain labels use the same estimate with absent axes. -/
theorem relativePairing_cofactorBirth_le_of_budget {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d) (hM : 0 ≤ M)
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (u : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (a a' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ k, a k = none) ∧ (∀ k, a' k = none))
    (e : Fin (n + 1) ≃ Fin (q - S.toList.length)) (i k : Fin (n + 1)) :
    let s := infraredScale D.shell j
    let W (Z : Item5PrescribedExpansion D) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (wickResidualMatrix S b w
        (fun i k => sineWickCovariance (Z.oldPair j).value (a i) (a' k) (l i) (m k)) u h).submatrix e e
    let b₀ := contractionResidualBlack h ∘ e
    let w₀ := contractionResidualWhite h ∘ e
    let B k := item5CenteredLegCost (M * s) s (a (b₀ k)) (l (b₀ k)).1
    let C k := item5CenteredLegCost (M * s) s (a' (w₀ k)) (m (w₀ k)).1
    ‖∫ t in (0 : ℝ)..1,
      jetGramEntryMark (W X + (t : ℂ) • (W Y - W X)) (W Y - W X) i k‖ ≤
      ((d * cΓ * s) * B i * C k) *
        ((∏ r, Real.sqrt (cΓ * s) * B (i.succAbove r)) *
          ∏ r, Real.sqrt (cΓ * s) * C (k.succAbove r)) := by
  intro s W b₀ w₀ B C
  obtain ⟨E, NE, IE, L, R, he, hL, hR⟩ := centeredPairing_has_gram j hX a a' l m haxes
  obtain ⟨E', NE', IE', L', R', he', hL', hR'⟩ := centeredPairing_has_gram j hY a a' l m haxes
  letI group := NE
  letI space := IE
  letI group' := NE'
  letI space' := IE'
  have hbnd := item5_wickResidualEntry_integral_norm_le S b w u h L R L' R'
    (fun r => Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (a r) (l r).1)
    (fun r => Real.sqrt (cΓ * s) * item5CenteredLegCost (M * s) s (a' r) (m r).1)
    hL hL' hR hR' e i k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hleg (o : Option (Fin 2)) (z : JetLeg) :
      0 ≤ item5CenteredLegCost (M * s) s o z := by
    cases o <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hentry : ‖(W Y - W X) i k‖ ≤ (d * cΓ * s) * B i * C k :=
    X.relativePairing_residualEntry_le_of_budget Y j hXY S b w u h a a' l m (e i) (e k)
      (haxes.imp id fun ha => ⟨ha.1 _, ha.2 _⟩)
  calc
    _ ≤ ‖(W Y - W X) i k‖ *
        ((∏ r, Real.sqrt (cΓ * s) * B (i.succAbove r)) *
          ∏ r, Real.sqrt (cΓ * s) * C (k.succAbove r)) := by
      simpa only [W, he, he', B, C, b₀, w₀, Function.comp_apply] using hbnd
    _ ≤ _ := mul_le_mul_of_nonneg_right hentry
      (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (hleg _ _))
        (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (hleg _ _)))

/-- Summing over all selected residual entries costs exactly the square
of the residual dimension. The paired slot costs are restored by
inserting the one row and column that each cofactor omits. -/
theorem relativePairing_cofactorBirth_sum_le_of_budget {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d) (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ)
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (u : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (a a' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ k, a k = none) ∧ (∀ k, a' k = none))
    (e : Fin (n + 1) ≃ Fin (q - S.toList.length)) :
    let s := infraredScale D.shell j
    let W (Z : Item5PrescribedExpansion D) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (wickResidualMatrix S b w
        (fun i k => sineWickCovariance (Z.oldPair j).value (a i) (a' k) (l i) (m k)) u h).submatrix e e
    let b₀ := contractionResidualBlack h ∘ e
    let w₀ := contractionResidualWhite h ∘ e
    let B k := item5CenteredLegCost (M * s) s (a (b₀ k)) (l (b₀ k)).1
    let C k := item5CenteredLegCost (M * s) s (a' (w₀ k)) (m (w₀ k)).1
    (∑ i, ∑ k, ‖∫ t in (0 : ℝ)..1,
      jetGramEntryMark (W X + (t : ℂ) • (W Y - W X)) (W Y - W X) i k‖) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * (d * (cΓ * s) ^ (n + 1) * ((∏ k, B k) * ∏ k, C k)) := by
  intro s W b₀ w₀ B C
  let G := cΓ * s
  let R := Real.sqrt G
  let cap := d * G ^ (n + 1) * ((∏ k, B k) * ∏ k, C k)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hG : 0 ≤ G := mul_nonneg hΓ hs.le
  have hR : R ^ n * R ^ n = G ^ n := by
    rw [← mul_pow, ← pow_two, Real.sq_sqrt hG]
  have hbound (i k : Fin (n + 1)) :
      ‖∫ t in (0 : ℝ)..1,
        jetGramEntryMark (W X + (t : ℂ) • (W Y - W X)) (W Y - W X) i k‖ ≤ cap := by
    refine (X.relativePairing_cofactorBirth_le_of_budget Y j hX hY hXY hM S b w u h
      a a' l m haxes e i k).trans_eq ?_
    change ((d * cΓ * s) * B i * C k) *
      ((∏ r, R * B (i.succAbove r)) * ∏ r, R * C (k.succAbove r)) = cap
    rw [mul_assoc d cΓ s]
    change ((d * G) * B i * C k) *
      ((∏ r, R * B (i.succAbove r)) * ∏ r, R * C (k.succAbove r)) = cap
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ = d * (G * (R ^ n * R ^ n)) *
        ((B i * ∏ r, B (i.succAbove r)) * (C k * ∏ r, C (k.succAbove r))) := by ac_rfl
      _ = cap := by
        rw [hR, ← Fin.prod_univ_succAbove B i, ← Fin.prod_univ_succAbove C k, ← pow_succ']
  calc
    _ ≤ ∑ _i : Fin (n + 1), ∑ _k : Fin (n + 1), cap :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hbound i k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, pow_two, mul_assoc, cap, G]

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
