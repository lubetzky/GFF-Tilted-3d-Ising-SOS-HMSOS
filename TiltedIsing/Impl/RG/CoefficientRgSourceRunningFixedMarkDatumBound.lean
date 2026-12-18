-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickCoordinateTaylor
import Mathlib.Tactic

/-! # Signed coefficients in the fixed-tuple datum norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-tuple absolute Wick mass controls the entire retained
word sum of the signed coefficient of a color datum. The coefficient
uses the actual sampled ordinary input and the actual running source
field on the same support. -/
theorem sourceRGOutgoingFixedMarkTaylorDatum_bound_of_wickMass
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hζ : H.normalization j ≠ 0)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :
    let s := infraredScale D.shell j
    let ζ := H.normalization j
    let G := sourceRGPairing D g j
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let input (t : CoefficientRgFiniteSource E) :=
      sourceRGRawAdd (sourceRGSourceFreeInput D g H V j).value (δ t)
    let Z := Fin d.external → JetLeg × (ℤ × ℤ)
    let I := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
    let a (z : Z) := fun k => (z k).1
    let x (z : Z) := fun k => (z k).2
    let weight {m : ℕ} (e : Fin m → E) (z : Z) :=
      s ^ jetWordOrder (a z) * sourceRGFixedMarkOutgoingWeight κ s (x z) (Subtype.val ∘ e)
    let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let term (z : Z) (u : SourceRGOutgoingWickIndex d) (t : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm G d (fun _ => input t) (a z) (x z) u
    (∀ z, Summable fun u => ‖term z u 0‖) →
    (∀ n a x, AnalyticOnNhd ℂ (fun t => δ t n a x) (Metric.ball 0 (R : ℝ))) →
    (∀ {m : ℕ} (_hm : m ≠ 0) (e : Fin m → E) (h : Hist) (π : Equiv.Perm (Fin d.external)),
      Summable fun u : I × Z =>
        weight e u.2 * ‖coefficientRgSourceTaylorReadout (term u.2 (π, u.1, h)) e‖) →
    (Summable fun m : ℕ =>
      (∑ e : Fin (m + 1) → E, sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e) *
        (R : ℝ) ^ (m + 1)) →
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      let row (z : Z) := weight e z * ‖coefficientRgSourceTaylorReadout (fun t =>
        sourceRGRawColorContraction G (r + 1) d (fun _ => input t) d.external (a z) (x z)) e‖
      let C := ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 1) *
        ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
      (∀ z, AnalyticAt ℂ (fun t =>
        sourceRGRawColorContraction G (r + 1) d (fun _ => input t) d.external (a z) (x z)) 0) ∧
      Summable row ∧ (C / (d.external.factorial : ℝ)) * ∑' z, row z ≤
        sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e := by
  classical
  intro s ζ G δ input Z I a x weight Hist term hOrdinary hAnalytic hRows hMass m hm e row C
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hR' : 0 < (R : ℝ) := hR
  have hSlice (z : Z) (l : ℕ) (hl : l ≠ 0) :=
    sourceRGOutgoingWickBasisMass_le_of_fixedMarkMasses D g H V w j hκ hρ.le hR'.le
      (m := l) d (a z) (x z) (fun v h π => hRows hl v h π)
  have hBasis (z : Z) : Summable (sourceRGOutgoingWickBasisMass G d input (a z) (x z) ρ s ζ R) := by
    apply (summable_nat_add_iff 1).mp
    apply (hMass.mul_left (2 / s)).of_nonneg_of_le
    · intro l
      unfold sourceRGOutgoingWickBasisMass
      positivity
    · intro l
      exact (hSlice z (l + 1) (by omega)).2.trans_eq (mul_assoc _ _ _)
  let Wick := SourceRGOutgoingWickIndex d
  have hRowsAt (z : Z) (l : ℕ) (v : Fin l → E) :
      Summable fun u : Wick => ‖coefficientRgSourceTaylorReadout (term z u) v‖ := by
    by_cases hl : l = 0
    · subst l
      simpa only [coefficientRgSourceTaylorReadout_zero_order] using hOrdinary z
    apply (summable_prod_of_nonneg (fun _ : Wick => norm_nonneg _)).mpr
    refine ⟨?_, Summable.of_finite⟩
    intro π
    apply (Equiv.prodComm Hist I).summable_iff.mp
    apply (summable_prod_of_nonneg (fun _ : Hist × I => norm_nonneg _)).mpr
    exact ⟨fun h => (hSlice z l hl).1 v h π, Summable.of_finite⟩
  let raw (z : Z) (t : CoefficientRgFiniteSource E) :=
    sourceRGRawColorContraction G (r + 1) d (fun _ => input t) d.external (a z) (x z)
  have hCoeff (z : Z) : AnalyticAt ℂ (raw z) 0 ∧
      coefficientRgSourceTaylorReadout (raw z) e =
        ∑' u : Wick, coefficientRgSourceTaylorReadout (term z u) e := by
    obtain ⟨_, hp, _, hReadout⟩ := sourceRGRawColorContraction_hasPowerSeries_of_wickBasisMass
      G d input (a z) (x z) hρ hs hζ hR
      (fun i => sourceRGOutgoingWickTerm_analyticOnNhd_of_running D g H V w j d (a z) (x z) i
        hAnalytic) (hRowsAt z) (hBasis z)
    exact ⟨hp.analyticAt, hReadout e⟩
  let f (z : Z × Wick) := weight e z.1 * ‖coefficientRgSourceTaylorReadout (term z.1 z.2) e‖
  let P := Equiv.Perm (Fin d.external)
  let reorder : (Hist × P) × (I × Z) ≃ Z × Wick :=
    { toFun := fun u => (u.2.2, u.1.2, u.2.1, u.1.1)
      invFun := fun u => ((u.2.2.2, u.2.1), (u.2.2.1, u.1))
      left_inv := by rintro ⟨⟨h, π⟩, i, z⟩; rfl
      right_inv := by rintro ⟨z, π, i, h⟩; rfl }
  have hw (z : Z) : 0 ≤ weight e z := by unfold weight sourceRGFixedMarkOutgoingWeight; positivity
  have hf₀ (z : Z × Wick) : 0 ≤ f z := mul_nonneg (hw z.1) (norm_nonneg _)
  have hpack : Summable (f ∘ reorder) :=
    (summable_prod_of_nonneg (fun u => hf₀ (reorder u))).mpr
      ⟨fun u => hRows hm e u.1 u.2, Summable.of_finite⟩
  have hf : Summable f := reorder.summable_iff.mp hpack
  have hle (z : Z) : row z ≤ ∑' u : Wick, f (z, u) := by
    change weight e z * ‖_‖ ≤ _
    rw [(hCoeff z).2]
    exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hRowsAt z m e)) (hw z)).trans_eq
      (tsum_mul_left.symm)
  have hM := (summable_prod_of_nonneg hf₀).mp hf
  have hrow : Summable row := hM.2.of_nonneg_of_le (fun z => mul_nonneg (hw z) (norm_nonneg _)) hle
  refine ⟨fun z => (hCoeff z).1, hrow, (mul_le_mul_of_nonneg_left (hrow.tsum_le_tsum hle hM.2)
    (show 0 ≤ C / (d.external.factorial : ℝ) by dsimp only [C]; positivity)).trans_eq ?_⟩
  rw [← hf.tsum_prod, ← reorder.tsum_eq f]
  change C / (d.external.factorial : ℝ) * (∑' c, (f ∘ reorder) c) = _
  rw [hpack.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  change C / (d.external.factorial : ℝ) *
    (∑ h : Hist, ∑ π : P, ∑' u : I × Z,
      weight e u.2 * ‖coefficientRgSourceTaylorReadout (term u.2 (π, u.1, h)) e‖) = _
  change _ = C * ∑ h : Hist, ((∑ π : P, ∑' u : I × Z,
    weight e u.2 * ‖coefficientRgSourceTaylorReadout (term u.2 (π, u.1, h)) e‖) /
      (d.external.factorial : ℝ))
  rw [← Finset.sum_div]
  ring

end TiltedIsing.Impl.RG

end
