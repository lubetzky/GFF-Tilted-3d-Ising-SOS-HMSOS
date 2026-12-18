-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferencePhysicalDatum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceDegreeRows
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import Mathlib.Tactic

/-! # Weighted source difference masses from the counted canonical rows -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The sum of the positive single-mark row bounds, in the original
jet units. A disconnected retained diagram has zero contribution. -/
@[expose] noncomputable def sourceRGRawColorDifferenceRowMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (s cΓ : ℝ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (A B : SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) : ℝ :=
  if r ≤ d.pairs then
    (∑ l, sourceRGRescaledColorRowMass g s cΓ d (Function.update (fun _ => B) l A) α x) /
      s ^ jetWordOrder α
  else 0

/-- Summability of the canonical retained-sector bounds gives the
weighted difference mass in the exact raw source recursion. The
majorant and the derivative use the same signed canonical data.
The ordinary norm supplies the base values and the pinned child
masses (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceWeightedDifferenceMass_of_canonicalRows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s ρ c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (w : HmsosSampledSourceCoefficient → ℝ)
    (hw : ∀ i, 0 < w i) (hζ : ζ ≠ 0)
    (V : JetKernel p) {x₀ : ℝ} (hx : 0 ≤ x₀) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x₀)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * x₀ ≤ 1)
    (F : ℂ → SourceRGRawKernel) (U A B : SourceRGRawKernel)
    {R : ℝ} (hR : 0 < R) (h₀ : F 0 = V.value)
    (hF : ∀ n, 2 ≤ n → ∀ α x t, t ∈ Metric.ball (0 : ℂ) R → ‖F t n α x‖ ≤ ‖B n α x‖)
    (hΔ : ∀ n α x t, t ∈ Metric.ball (0 : ℂ) R →
      ‖F t n α x - F 0 n α x‖ ≤ ‖A n α x‖ * ‖t‖)
    (hU : ∀ n α x, ‖U n α x‖ ≤ ‖A n α x‖)
    (hD : ∀ n α x, HasDerivAt (fun t => F t n α x) (U n α x) 0)
    (hB : ∀ n α x t, ‖B n α (fun j => x j + t)‖ = ‖B n α x‖)
    (hMass : ∀ n, Summable (sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 A) ∧
      Summable (sourceRGChildMassTerm False (0 : Fin (n + 2)) κ s 0 B)) :
    let D := Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)
    let X (n : ℕ) := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    let W (i : HmsosSampledSourceCoefficient) := w i * ‖ζ⁻¹‖ ^ (i.1 / 2)
    let M {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
      sourceRGRawColorDifferenceRowMass g s cΓ d A B
    (Summable (fun z : Σ d : JetKernelOneStepCanonicalSelfIndex, X d.datum.external =>
      W ⟨z.1.datum.external, z.2⟩ * M z.1.datum z.2.1 z.2.2)) →
    (Summable (fun z : Σ d : D, X d.2.external =>
      W ⟨z.1.2.external, z.2⟩ * (((z.1.1 + 2).factorial : ℝ)⁻¹ * M z.1.2 z.2.1 z.2.2))) →
    Nonempty (HmsosSampledSourceWeightedDifferenceMass g F U R ζ w) := by
  intro D X W M hself hbranch
  have hW i : 0 < W i := mul_pos (hw i)
    (pow_pos (norm_pos_iff.mpr (inv_ne_zero hζ)) _)
  have hM {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) α x : 0 ≤ M d α x := by
    unfold M sourceRGRawColorDifferenceRowMass
    split
    · unfold sourceRGRescaledColorRowMass sourceRGAlternatingMarkedRowMass
        jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
      positivity [G.scale_pos]
    · exact le_rfl
  let S := JetKernelOneStepCanonicalSelfIndex
  let ms (z : S) := M z.datum
  let mb (z : D) (α : Fin z.2.external → JetLeg) (x : Fin z.2.external → ℤ × ℤ) :=
    (((z.1 + 2).factorial : ℝ)⁻¹ * M z.2 α x)
  let RS := hmsosSampledSourceRetainedRowMass (fun z : S => z.datum.external) ms
  let RB := hmsosSampledSourceRetainedRowMass (fun z : D => z.2.external) mb
  have hms : ∀ d α x, 0 ≤ ms d α x := fun d => hM d.datum
  have hmb : ∀ d α x, 0 ≤ mb d α x := fun d α x => mul_nonneg (by positivity) (hM d.2 α x)
  obtain ⟨hSs, hST, _⟩ := hmsosSampledSourceRetainedRowMass_summable_of_sectorMass
    (fun z : S => z.datum.external) ms hms W hW hself
  obtain ⟨hBs, hBT, _⟩ := hmsosSampledSourceRetainedRowMass_summable_of_sectorMass
    (fun z : D => z.2.external) mb hmb W hW hbranch
  have hVfin : V.FiniteAt κ ρ s := hV.trans_lt ENNReal.ofReal_lt_top
  have hDatum {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
      (i : HmsosSampledSourceCoefficient) :
      let C (t : ℂ) := sourceRGRawColorContraction g (r + 1) d (fun _ => F t) i.1 i.2.1 i.2.2
      let CM := hmsosSampledSourceRetainedRowMass (fun _ : Unit => d.external) (fun _ => M d) () i
      0 ≤ CM ∧ (∀ t, t ∈ Metric.ball (0 : ℂ) R → ‖C t - C 0‖ ≤ CM * ‖t‖) ∧
      HasDerivAt C (∑ l, sourceRGRawColorContraction g (r + 1) d
        (Function.update (fun _ => F 0) l U) i.1 i.2.1 i.2.2) 0 := by
    rcases i with ⟨n, α, x⟩
    by_cases h : n = d.external
    · subst n
      intro C CM
      have hCM : CM = M d α x := by simp [CM, hmsosSampledSourceRetainedRowMass]
      rw [hCM]
      refine ⟨hM d α x, ?_⟩
      by_cases hq : r ≤ d.pairs
      · have hd := sourceRGRawColorContraction_atZero_of_endpointBudgets G hρ d V hVfin
          F U A B hR h₀ hF hΔ hU hD hB hMass α x
        refine ⟨fun t ht => ?_, by simpa only [h₀] using hd.1⟩
        have hpos := pow_pos G.scale_pos (jetWordOrder α)
        apply (mul_le_mul_iff_right₀ hpos).mp
        rw [show M d α x = (∑ l, sourceRGRescaledColorRowMass g s cΓ d
            (Function.update (fun _ => B) l A) α x) / s ^ jetWordOrder α by
          simp [M, sourceRGRawColorDifferenceRowMass, hq]]
        exact (hd.2 t ht).trans_eq (by field_simp [hpos.ne'])
      · have hz (K : Fin (r + 1) → SourceRGRawKernel) :
            sourceRGRawColorContraction g (r + 1) d K = 0 :=
          sourceRGRawColorContraction_eq_zero_of_pairs_lt g d (by omega) K
        simp only [C, hz, Pi.zero_apply, Finset.sum_const_zero, sub_self, norm_zero,
          M, sourceRGRawColorDifferenceRowMass, ite_eq_right hq, zero_mul, le_refl, implies_true,
          true_and]
        exact hasDerivAt_const _ _
    · have hz (K : Fin (r + 1) → SourceRGRawKernel) :
          sourceRGRawColorContraction g (r + 1) d K n α x = 0 := dite_eq_right h
      simp only [hz, Finset.sum_const_zero, sub_self, norm_zero,
        hmsosSampledSourceRetainedRowMass, dite_eq_right h, zero_mul, le_refl, implies_true, true_and]
      exact hasDerivAt_const _ _
  let self (i : HmsosSampledSourceCoefficient) : HmsosSampledSourceDifferenceMass R
      (fun z : S => fun t => sourceRGRawColorContraction g 1 z.datum (fun _ => F t) i.1 i.2.1 i.2.2)
      (fun z : S => sourceRGRawColorContraction g 1 z.datum (fun _ => U) i.1 i.2.1 i.2.2) :=
    { mass := fun z : S => RS z i
      nonneg := fun z => by
        simpa only [RS, ms, hmsosSampledSourceRetainedRowMass] using (hDatum z.datum i).1
      summable := hSs i
      base := by
        simpa only [h₀] using (sourceRGRawContractedStep_base_summable_of_shellControl
          G hρ hreserve V hx hV hsmall i.1 i.2.1 i.2.2).1
      difference_bound := fun z => by
        simpa only [RS, ms, hmsosSampledSourceRetainedRowMass] using (hDatum z.datum i).2.1
      derivative := fun z => by
        have hu : Function.update (fun _ : Fin 1 => F 0) (0 : Fin 1) U = fun _ => U := by
          funext l
          rw [Fin.eq_zero l, Function.update_self]
        have h := (hDatum z.datum i).2.2
        change HasDerivAt
          (fun t => sourceRGRawColorContraction g 1 z.datum (fun _ => F t) i.1 i.2.1 i.2.2)
          (∑ l : Fin 1, sourceRGRawColorContraction g 1 z.datum
            (Function.update (fun _ => F 0) l U) i.1 i.2.1 i.2.2) 0 at h
        rw [Fin.sum_univ_one, hu] at h
        exact h }
  have hb (z : D) (i : HmsosSampledSourceCoefficient) :
      RB z i = ((z.1 + 2).factorial : ℝ)⁻¹ *
        hmsosSampledSourceRetainedRowMass (fun _ : Unit => z.2.external) (fun _ => M z.2) () i := by
    unfold RB hmsosSampledSourceRetainedRowMass
    split <;> simp [mb, *]
  let branch (i : HmsosSampledSourceCoefficient) : HmsosSampledSourceDifferenceMass R
      (fun z : D => fun t => (Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
        sourceRGRawColorContraction g (z.1 + 2) z.2 (fun _ => F t) i.1 i.2.1 i.2.2)
      (fun z : D => (Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ∑ l : Fin (z.1 + 2),
        sourceRGRawColorContraction g (z.1 + 2) z.2
          (Function.update (fun _ => F 0) l U) i.1 i.2.1 i.2.2) :=
    { mass := fun z : D => RB z i
      nonneg := fun z => by rw [hb]; exact mul_nonneg (by positivity) (hDatum z.2 i).1
      summable := hBs i
      base := by
        simpa only [h₀] using (sourceRGRawContractedStep_base_summable_of_shellControl
          G hρ hreserve V hx hV hsmall i.1 i.2.1 i.2.2).2
      difference_bound := fun z t ht => by
        rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, hb]
        exact (mul_le_mul_of_nonneg_left ((hDatum z.2 i).2.1 t ht) (by positivity)).trans_eq
          (by ring)
      derivative := fun z => ((hDatum z.2 i).2.2).const_mul _ }
  refine ⟨⟨self, branch, ?_⟩⟩
  change Summable (fun i => W i * ((∑' l, RS l i) + ∑' l, RB l i))
  simpa only [mul_add] using hST.add hBT

end TiltedIsing.Impl.RG
