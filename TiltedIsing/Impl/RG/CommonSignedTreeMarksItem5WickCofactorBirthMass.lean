-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PairedCofactorBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredChildExpansion

/-! # The centered cofactor birth through the forest integral -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem integratedEntry_submatrix_finCongr {n m : ℕ} (e : n = m)
    (B B' : Matrix (Fin m) (Fin m) ℂ) (i k : Fin n) :
    item5IntegratedEntry (B.submatrix (finCongr e) (finCongr e))
      (B'.submatrix (finCongr e) (finCongr e)) i k =
      item5IntegratedEntry B B' (finCongr e i) (finCongr e k) := by
  subst m
  rfl

/-- On the actual residual-entry mark, keep the new tree lines
and apply the paired cofactor bound through the unit forest cube.
The interpolation uses the two ordinary Gram controls and the
relative entry budget. -/
theorem Item5PrescribedExpansion.integral_centeredCofactorBirth_norm_le_of_budget
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ) {κ c₁ cΓ M d : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ)
    {r q n k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (axis axis' : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt)
    (haxes : D.loc = .sine ∧ 0 < j ∨ (∀ i, axis i = none) ∧ (∀ i, axis' i = none))
    (hr : k + 1 = q - h.1.val.toList.length) (b w : Fin (k + 1)) :
    let e := finCongr hr
    let s := infraredScale D.shell j
    let C (Z : Item5PrescribedExpansion D) : Matrix (Fin q) (Fin q) ℂ := fun i j' =>
      sineWickCovariance (Z.toPrimitive.paired j).value (axis i) (axis' j') (l i) (m j')
    let line (i : Fin h.1.val.toList.length) :=
      C Y (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
        (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)
    let b₀ := contractionResidualBlack h.2.val ∘ e
    let w₀ := contractionResidualWhite h.2.val ∘ e
    let B i := item5CenteredLegCost (M * s) s (axis (b₀ i)) (l (b₀ i)).1
    let W i := item5CenteredLegCost (M * s) s (axis' (w₀ i)) (m (w₀ i)).1
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let rel := (‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
    ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h u (C X) (C Y) (.inr (.inr (e b, e w)))‖ ≤
      ‖∏ i, line i‖ * ((rel * B b * W w) *
        ((∏ i, Real.sqrt (ζ * cΓ * s) * B (b.succAbove i)) *
          ∏ i, Real.sqrt (ζ * cΓ * s) * W (w.succAbove i))) := by
  intro e s C line b₀ w₀ B W ζ rel
  let cube := Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1)
  letI forestFiniteMeasure : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let f (u : h.1.val → ℝ) := item5WickMarkCovarianceFactor a h u (C X) (C Y) (.inr (.inr (e b, e w)))
  let Q := (rel * B b * W w) *
    ((∏ i, Real.sqrt (ζ * cΓ * s) * B (b.succAbove i)) *
      ∏ i, Real.sqrt (ζ * cΓ * s) * W (w.succAbove i))
  have hf (u : h.1.val → ℝ) : ‖f u‖ ≤ ‖∏ i, line i‖ * Q := by
    let R (Z : Item5PrescribedExpansion D) :=
      wickResidualMatrix h.1.val a.blackVertex a.whiteVertex (C Z) u h.2.val
    change ‖(∏ i, line i) * item5IntegratedEntry (R X) (R Y) (e b) (e w)‖ ≤ _
    rw [norm_mul, show item5IntegratedEntry (R X) (R Y) (e b) (e w) =
        item5IntegratedEntry ((R X).submatrix e e) ((R Y).submatrix e e) b w from
      (integratedEntry_submatrix_finCongr hr (R X) (R Y) b w).symm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact X.pairedCofactorBirth_le_of_budget Y j hX hY hXY hζX hζY hM hΓ h.1.val
      a.blackVertex a.whiteVertex u h.2.val axis axis' l m haxes e b w
  have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (Filter.Eventually.of_forall hf)
  simpa [f, Q, cube, Real.volume_Icc_pi, Measure.real] using hI

end TiltedIsing.Impl.RG.Packet3
