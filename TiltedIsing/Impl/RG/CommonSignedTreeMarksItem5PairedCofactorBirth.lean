-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SinePairingUnits

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthCofactor
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.ReferencePlanarSiteGraph
import Mathlib.Tactic

/-! # Covariance cofactor births in the units of the recursive wick factor -/

public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- Rescaling an ordinary covariance gives the ordinary controls in
the paired units, with the same admissible sine radius. -/
theorem KernelChart.item5ShellControl_rescale (D : KernelChart) (j : ℕ)
    {g : JetKernelOneStepPairingData D.p} {κ c₁ cΓ M : ℝ}
    (h : D.item5ShellControl j g κ c₁ cΓ M) (ζ : ℂ) (hζ : ζ ≠ 0) :
    D.item5ShellControl j (rescalePairing g ζ) κ (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M := by
  have plain {s : ℝ} (H : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ)) :
      Nonempty (JetKernelTreeShellControl (rescalePairing g ζ) κ s (‖ζ‖ * c₁) (‖ζ‖ * cΓ)) :=
    H.map fun S => rescalePairing_shellControl S ζ ‖ζ‖ (norm_pos_iff.mpr hζ) le_rfl
  cases hD : D.loc with
  | taylor =>
    simp only [KernelChart.item5ShellControl, hD] at h ⊢
    exact plain h
  | sine =>
    cases j with
    | zero =>
      simp only [KernelChart.item5ShellControl, hD] at h ⊢
      exact plain h
    | succ j =>
      simp only [KernelChart.item5ShellControl, hD] at h ⊢
      exact h.map fun S => (S.rescale ζ hζ).val

namespace Item5PrescribedExpansion

/-- The entry difference in the actual paired covariances is paid by
the old-unit relative entry and the incoming-ratio change. -/
theorem pairedEntry_difference_le_of_shell {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d) (hΓ : 0 ≤ cΓ)
    (α β : Option (Fin 2)) (l m : JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    ‖sineWickCovariance (Y.toPrimitive.paired j).value α β l m -
      sineWickCovariance (X.toPrimitive.paired j).value α β l m‖ ≤
      (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) *
        (cΓ * s * item5CenteredLegCost (M * s) s α l.1 * item5CenteredLegCost (M * s) s β m.1) := by
  intro s
  let C := item5CenteredLegCost (M * s) s α l.1
  let E := item5CenteredLegCost (M * s) s β m.1
  let G (Z : Item5PrescribedExpansion D) := sineWickCovariance (Z.oldPair j).value α β l m
  obtain ⟨A, N, I, L, R, hG, hL, hR⟩ := centeredPairing_has_gram j hX
    (fun _ : Fin 1 => α) (fun _ => β) (fun _ => l) (fun _ => m)
    (haxes.imp id fun h => ⟨fun _ => h.1, fun _ => h.2⟩)
  let group := N
  let space := I
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hPlain : ‖G X‖ ≤ cΓ * s * C * E := by
    rw [show G X = ⟪L 0, R 0⟫_ℂ from hG 0 0]
    have hbudget : (Real.sqrt (cΓ * s) * C) * (Real.sqrt (cΓ * s) * E) = cΓ * s * C * E := by
      calc
        _ = (Real.sqrt (cΓ * s)) ^ 2 * C * E := by ring
        _ = _ := by rw [Real.sq_sqrt (mul_nonneg hΓ hs.le)]
    have hmul := mul_le_mul (hL 0) (hR 0) (norm_nonneg _) ((norm_nonneg _).trans (hL 0))
    exact (norm_inner_le_norm (L 0) (R 0)).trans (hmul.trans_eq hbudget)
  have hRelative : ‖G Y - G X‖ ≤ d * (cΓ * s * C * E) := by
    calc
      _ ≤ (d * cΓ * s) * C * E := (hXY α β haxes).2 l m
      _ = _ := by ring
  rw [X.centeredPaired_sub Y j α β l m]
  calc
    _ ≤ ‖1 + (Y.history j).2‖ * ‖G Y - G X‖ +
        ‖(Y.history j).2 - (X.history j).2‖ * ‖G X‖ := by
      simpa only [G, norm_mul] using
        norm_add_le ((1 + (Y.history j).2) * (G Y - G X))
          (((Y.history j).2 - (X.history j).2) * G X)
    _ ≤ ‖1 + (Y.history j).2‖ * (d * (cΓ * s * C * E)) +
        ‖(Y.history j).2 - (X.history j).2‖ * (cΓ * s * C * E) :=
      add_le_add (mul_le_mul_of_nonneg_left hRelative (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hPlain (norm_nonneg _))
    _ = _ := by ring

/-- The actual paired cofactor uses ordinary Gram realizations at both
endpoints and the relative entry bound at the selected slot. -/
theorem pairedCofactorBirth_le_of_budget {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ)
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (u : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (a a' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ k, a k = none) ∧ (∀ k, a' k = none))
    (e : Fin (n + 1) ≃ Fin (q - S.toList.length)) (i k : Fin (n + 1)) :
    let s := infraredScale D.shell j
    let W (Z : Item5PrescribedExpansion D) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (wickResidualMatrix S b w
        (fun i k => sineWickCovariance (Z.toPrimitive.paired j).value (a i) (a' k) (l i) (m k))
        u h).submatrix e e
    let b₀ := contractionResidualBlack h ∘ e
    let w₀ := contractionResidualWhite h ∘ e
    let B k := item5CenteredLegCost (M * s) s (a (b₀ k)) (l (b₀ k)).1
    let C k := item5CenteredLegCost (M * s) s (a' (w₀ k)) (m (w₀ k)).1
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let g := (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
    ‖∫ t in (0 : ℝ)..1,
      jetGramEntryMark (W X + (t : ℂ) • (W Y - W X)) (W Y - W X) i k‖ ≤
      (g * B i * C k) *
        ((∏ r, Real.sqrt (ζ * cΓ * s) * B (i.succAbove r)) *
          ∏ r, Real.sqrt (ζ * cΓ * s) * C (k.succAbove r)) := by
  intro s W b₀ w₀ B C ζ g
  let ζX : ℂ := 1 + (X.history j).2
  let ζY : ℂ := 1 + (Y.history j).2
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hleg (o : Option (Fin 2)) (z : JetLeg) :
      0 ≤ item5CenteredLegCost (M * s) s o z := by
    cases o <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hXp : D.item5ShellControl j (X.toPrimitive.paired j) κ (‖ζX‖ * c₁) (‖ζX‖ * cΓ) M :=
    D.item5ShellControl_rescale j hX ζX hζX
  have hYp : D.item5ShellControl j (Y.toPrimitive.paired j) κ (‖ζY‖ * c₁) (‖ζY‖ * cΓ) M :=
    D.item5ShellControl_rescale j hY ζY hζY
  obtain ⟨E, NE, IE, L, R, he, hL, hR⟩ := centeredPairing_has_gram j hXp a a' l m haxes
  obtain ⟨E', NE', IE', L', R', he', hL', hR'⟩ := centeredPairing_has_gram j hYp a a' l m haxes
  let group := NE
  let space := IE
  let group' := NE'
  let space' := IE'
  let A (k : Fin q) := Real.sqrt (ζ * cΓ * s) * item5CenteredLegCost (M * s) s (a k) (l k).1
  let A' (k : Fin q) := Real.sqrt (ζ * cΓ * s) * item5CenteredLegCost (M * s) s (a' k) (m k).1
  have hcap (z : ℂ) (hz : ‖z‖ ≤ ζ) : Real.sqrt (‖z‖ * cΓ * s) ≤ Real.sqrt (ζ * cΓ * s) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hΓ) hs.le)
  have hCx := hcap ζX (le_max_left _ _)
  have hCy := hcap ζY (le_max_right _ _)
  have hbound := item5_wickResidualEntry_integral_norm_le S b w u h L R L' R' A A'
    (fun r => (hL r).trans (mul_le_mul_of_nonneg_right hCx (hleg _ _)))
    (fun r => (hL' r).trans (mul_le_mul_of_nonneg_right hCy (hleg _ _)))
    (fun r => (hR r).trans (mul_le_mul_of_nonneg_right hCx (hleg _ _)))
    (fun r => (hR' r).trans (mul_le_mul_of_nonneg_right hCy (hleg _ _))) e i k
  have hEntry : ‖(W Y - W X) i k‖ ≤ g * B i * C k := by
    have hLine := X.pairedEntry_difference_le_of_shell Y j hX hXY hΓ (a (b₀ i)) (a' (w₀ k))
      (l (b₀ i)) (m (w₀ k)) (haxes.imp id fun ha => ⟨ha.1 _, ha.2 _⟩)
    have hForest := referencePlanar_forestInterpolation_norm_le
      (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
      (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S u)
      (b (b₀ i)) (w (w₀ k))
    simp only [W, Matrix.sub_apply, Matrix.submatrix_apply, wickResidualMatrix, ← mul_sub, norm_mul,
      Complex.norm_real]
    refine (mul_le_mul_of_nonneg_right hForest (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact hLine.trans_eq (by dsimp only [g, B, C]; ring)
  calc
    _ ≤ ‖(W Y - W X) i k‖ *
        ((∏ r, Real.sqrt (ζ * cΓ * s) * B (i.succAbove r)) *
          ∏ r, Real.sqrt (ζ * cΓ * s) * C (k.succAbove r)) := by
      simpa only [W, he, he', B, C, b₀, w₀, A, A', Function.comp_apply] using hbound
    _ ≤ _ := mul_le_mul_of_nonneg_right hEntry
      (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (hleg _ _))
        (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (hleg _ _)))

/-- The cofactor count in the paired units restores the omitted
row and column costs at every selected entry. Both activities can
vanish, since the estimate only multiplies the entry budget. -/
theorem pairedCofactorBirth_sum_le_of_budget {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ)
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (u : S → ℝ)
    (h : ContractionHistory q S.toList.length)
    (a a' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ k, a k = none) ∧ (∀ k, a' k = none))
    (e : Fin (n + 1) ≃ Fin (q - S.toList.length)) :
    let s := infraredScale D.shell j
    let W (Z : Item5PrescribedExpansion D) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      (wickResidualMatrix S b w
        (fun i k => sineWickCovariance (Z.toPrimitive.paired j).value (a i) (a' k) (l i) (m k))
        u h).submatrix e e
    let b₀ := contractionResidualBlack h ∘ e
    let w₀ := contractionResidualWhite h ∘ e
    let B k := item5CenteredLegCost (M * s) s (a (b₀ k)) (l (b₀ k)).1
    let C k := item5CenteredLegCost (M * s) s (a' (w₀ k)) (m (w₀ k)).1
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let g := (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
    (∑ i, ∑ k, ‖∫ t in (0 : ℝ)..1,
      jetGramEntryMark (W X + (t : ℂ) • (W Y - W X)) (W Y - W X) i k‖) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * (g * (ζ * cΓ * s) ^ n * ((∏ k, B k) * ∏ k, C k)) := by
  intro s W b₀ w₀ B C ζ g
  let G := ζ * cΓ * s
  let R := Real.sqrt G
  let cap := g * G ^ n * ((∏ k, B k) * ∏ k, C k)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans (le_max_left _ _)
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg hζ hΓ) hs.le
  have hR : R ^ n * R ^ n = G ^ n := by
    rw [← mul_pow, ← pow_two, Real.sq_sqrt hG]
  have hbound (i k : Fin (n + 1)) :
      ‖∫ t in (0 : ℝ)..1,
        jetGramEntryMark (W X + (t : ℂ) • (W Y - W X)) (W Y - W X) i k‖ ≤ cap := by
    refine (X.pairedCofactorBirth_le_of_budget Y j hX hY hXY hζX hζY hM hΓ S b w u h
      a a' l m haxes e i k).trans_eq ?_
    change (g * B i * C k) * ((∏ r, R * B (i.succAbove r)) *
      ∏ r, R * C (k.succAbove r)) = cap
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ = g * (R ^ n * R ^ n) *
        ((B i * ∏ r, B (i.succAbove r)) * (C k * ∏ r, C (k.succAbove r))) := by ac_rfl
      _ = cap := by
        rw [hR, ← Fin.prod_univ_succAbove B i, ← Fin.prod_univ_succAbove C k]
  calc
    _ ≤ ∑ _i : Fin (n + 1), ∑ _k : Fin (n + 1), cap :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hbound i k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      pow_two, mul_assoc, cap, G]

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
