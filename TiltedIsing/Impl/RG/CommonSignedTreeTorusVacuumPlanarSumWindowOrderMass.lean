-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowNonvanishing
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowTupleMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # A source-independent majorant at each finite-window order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

/-- The rooted tuple majorant bounds each order of the window log
uniformly whenever the individual amplitudes satisfy the same bound. -/
theorem vacuumPlanarWindow_order_le_of_activity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (window : Finset HexVertex) (A : Finset TorusFirstTreesPlanarInput)
    (hA : ∀ P ∈ A, P.support ⊆ window)
    {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1)
    (k : ℕ) (amp : TorusFirstTreesPlanarInput → ℂ)
    (hamp : ∀ P ∈ A, ‖amp P‖ ≤ 2 * (∑ c, (if P.isRight then a else 1) *
      vacuumPlanarSplitCoefficient Q K.weights c P)) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let act P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C : Matrix (Fin n) (Fin n) ℂ := fun i l => f (site i - site l)
    let X := ∑ P ∈ A, vacuumPlanarWindowInput loc amp P
    let c := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X)
    ENNReal.ofReal ‖c (k+1)‖ ≤ ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
      if (p 0).support ⊆ window then firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support
        (fun P => 2 * act P) (vacuumPlanarAbsorbedLine f) p / (k.factorial : ℝ≥0∞) else 0 := by
  classical
  intro f act C X c
  let term (P : Fin (k+1) → TorusFirstTreesPlanarInput) :=
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support (fun P => 2 * act P) (vacuumPlanarAbsorbedLine f) P /
      ((k+1).factorial : ℝ≥0∞)
  have hterm (P : Fin (k+1) → A) :
      ENNReal.ofReal ‖((k+1).factorial : ℂ)⁻¹ *
        firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
          (fun i => vacuumPlanarWindowInput loc amp (P i).val)‖ ≤ term (Subtype.val ∘ P) := by
    let p := Subtype.val ∘ P
    let word := vacuumBarePlanarWords p
    let label := firstTreeInputSlotLabel word
    have hmem i : label i ∈ window := by
      let slot := firstTreeInputSlotEnum word i
      apply hA (p slot.1) (P slot.1).property
      apply (vacuumPlanar_bareWords_mem_iff_support p slot.1 (label i)).mp
      exact List.get_mem _ _
    have hC : C.submatrix (loc ∘ label) (loc ∘ label) =
        (fun i l => f (torusFirstStepModeCoordinates (label i).1 -
          torusFirstStepModeCoordinates (label l).1)) := by
      ext i l
      exact congrArg f (congrArg₂ Sub.sub (hsite _ (hmem i)) (hsite _ (hmem l)))
    change ENNReal.ofReal ‖((k+1).factorial : ℂ)⁻¹ *
      firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
        (fun v => vacuumPlanarWindowInput loc amp (p v))‖ ≤ term p
    rw [vacuumPlanarWindow_cumulant_eq_histories C loc amp p]
    rw [show C.submatrix (loc ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords p))
      (loc ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords p)) = _ from hC,
      ← mul_assoc, ← tsum_mul_left]
    let amp' (v : Fin (k+1)) := amp (p v) / 2
    have hamp' (v : Fin (k+1)) : ‖amp' v‖ ≤ ∑ c, (if (p v).isRight then a else 1) *
        vacuumPlanarSplitCoefficient Q K.weights c (p v) := by
      unfold amp'
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2 (by
        rw [mul_comm]
        exact hamp (p v) (P v).property)
    have hscale (v : Fin (k+1)) : amp (p v) = 2 * amp' v := by
      unfold amp'
      ring
    let entry (h : VacuumBarePlanarHistory p) :=
      torusFirstStepBBFCoordinateEntry
        (fun i l => f (torusFirstStepModeCoordinates (label i).1 -
          torusFirstStepModeCoordinates (label l).1)) (firstTreeInputWordFamily word)
          (fun i => !(label i).2) id id (fun _ => 0) ∅ h
    let fct : ℂ := ((k+1).factorial : ℂ)⁻¹
    let base (h : VacuumBarePlanarHistory p) := fct * (∏ v, amp' v) * entry h
    have hscaled (h : VacuumBarePlanarHistory p) :
        fct * (∏ v, amp (p v)) * entry h = 2^(k+1) * base h := by
      have hp : (∏ v, amp (p v)) = (2:ℂ)^(k+1) * ∏ v, amp' v := by
        conv_lhs => rw [Finset.prod_congr rfl (fun v _ => hscale v)]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hp]
      unfold base
      ring
    change ENNReal.ofReal ‖∑' h : VacuumBarePlanarHistory p,
      fct * (∏ v, amp (p v)) * entry h‖ ≤ term p
    simp_rw [hscaled, tsum_mul_left, norm_mul, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num,
      ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^(k+1)),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    have ht := vacuumPlanar_windowTupleHistoryMass_le_of_localMass Q S O j K hK u W B hGram
      L M m a hm ha hdet hlocal hmass p amp' hamp'
    have hbase : ENNReal.ofReal ‖∑' h, base h‖ ≤ ∑' h, ENNReal.ofReal ‖base h‖ := by
      rw [tsum_fintype, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    have hmul : (2 : ℝ≥0∞)^(k+1) * ENNReal.ofReal ‖∑' h, base h‖ ≤
        (2 : ℝ≥0∞)^(k+1) * (firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support
          act (vacuumPlanarAbsorbedLine f) p / ((k+1).factorial : ℝ≥0∞)) :=
      mul_le_mul_of_nonneg_left (hbase.trans ht) bot_le
    refine hmul.trans_eq ?_
    unfold term firstTreePatternTupleWeight
    simp only [firstTreePatternUnrootedTerm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_assoc, ← Finset.mul_sum, div_eq_mul_inv]
  rw [show c (k+1) = _ from vacuumPlanarWindow_logOrder_eq_cumulants C loc amp A]
  let F (P : Fin (k+1) → A) := ((k+1).factorial : ℂ)⁻¹ *
    firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
      (fun i => vacuumPlanarWindowInput loc amp (P i).val)
  let g (p : Fin (k+1) → TorusFirstTreesPlanarInput) :=
    if (p 0).support ⊆ window then firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support
      (fun P => 2 * act P) (vacuumPlanarAbsorbedLine f) p / (k.factorial : ℝ≥0∞) else 0
  have hinj : Function.Injective (fun P : Fin (k+1) → A => (Subtype.val ∘ P)) := by
    intro P P' h
    funext i
    exact Subtype.ext (congrFun h i)
  calc
    ENNReal.ofReal ‖∑ P, F P‖ ≤ ∑ P, ENNReal.ofReal ‖F P‖ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ ≤ ∑ P, g (Subtype.val ∘ P) := by
      apply Finset.sum_le_sum
      intro P _
      rw [show g (Subtype.val ∘ P) = _ from ite_eq_left (hA _ (P 0).property)]
      apply (hterm P).trans
      exact ENNReal.div_le_div_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)) _
    _ ≤ ∑' p, g p := by
      have heq : (∑' P : Fin (k+1) → A, g (Subtype.val ∘ P)) =
          ∑ P : Fin (k+1) → A, g (Subtype.val ∘ P) := tsum_fintype _
      exact heq.symm.le.trans (ENNReal.tsum_comp_le_tsum_of_injective hinj g)
end TiltedIsing.Impl.RG.Packet3

