-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumArity
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkIncoming
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumArity
import Mathlib.Tactic

/-! # The carried pair in the signed vacuum readout -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge

/-- In the vacuum sector with one marked child the entire source pair
arrives on that child. The signed Taylor mass is linear in its incoming
word bound. The shell factor converts the incoming inverse-length units
into the vacuum units. -/
theorem sourceRGTwoSourceVacuumCarry_sum_le_of_fixedMarkBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D shells H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) {X : ℝ} (hX : 0 ≤ X) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    let ec := Subtype.val ∘ e
    let word {m : ℕ} (e' : Fin m → CoefficientRgEdge) :=
      let T := coefficientRgSourceTupleSupport e'
      let eT (i : Fin m) : T := ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D shells H V w j κ ρ eT
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge, Summable (word e')) →
    (∀ σ : Equiv.Perm (Fin 2), ∑' z, word (ec ∘ σ) z ≤ X) →
    let row (u : SourceRGRunningVacuumIndex) :=
      if u.2.2.1.val.card = 1 then coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D shells H V
          (coefficientRgFirstStepSourceField w D.shell.p) j A u) e else 0
    Summable (fun u => ‖row u‖) ∧ ‖∑' u, row u‖ ≤ 8 * (s * X) := by
  intro s w ec word hAnalytic hWord hPair row
  let cap (f _ : ℕ) := s * X / (ρ * Real.sqrt s) ^ f
  let Bfix (f m : ℕ) (e' : Fin m → CoefficientRgEdge) :=
    (∑' z, sourceRGMixedRunningFixedMarkRow D shells H V w j κ (f := f) (fun _ => True) e' z) /
      (f.factorial : ℝ)
  have hs := G.scale_pos
  have hCg := G.gram_pos
  have hCi := G.line_pos
  have hCap₀ (f l : ℕ) : 0 ≤ cap f l := by unfold cap; positivity
  have hOrdinary : 4 * Real.sqrt Cgram ≤ ρ :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)).trans hDegree
  obtain ⟨hB, hCaps⟩ := sourceRGFixedMarkVacuum_degreeCap_of_wordBound D shells H V w j κ hρ
    (fun _ f => ∑' z, word f z) (fun hm e' => ⟨hWord hm e', le_rfl⟩)
  have hCap (f l : ℕ) (i : Fin l ↪ Fin 2) (hf : 2 ≤ f) (hl : l = 2) :
      Bfix f l (ec ∘ i) ≤ cap f l := by
    subst l
    have he := hCaps f 2 (ec ∘ i) hf (by decide)
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp i.injective)
    exact he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hPair σ) hs.le) (by positivity))
  let W := sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) ec
  let weighted (u : SourceRGRunningVacuumIndex) := W * ‖row u‖
  have hw₀ (u : SourceRGRunningVacuumIndex) : 0 ≤ weighted u :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let U := (Cint / Cgram) *
    ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ s).toReal
  have hU₀ : 0 ≤ U := by unfold U; positivity
  have hf (r : ℕ) (M : VacuumMarkedSets r) (d : SourceRGVacuumColorDatum (r + 1)) :
      Summable (fun z : VacuumPositions d => weighted ⟨r, d, M, z⟩) := by
    by_cases hM : M.val.card = 1
    · have h := (sourceRGRunningVacuumTaylorRow_sum_le_of_fixedMarkBudget Q Kf L₀ M₀ sites y
        D shells H V j hρ hCpoint G hpoint hU Bfix cap r d M (0 : Fin 2) e
        (fun f l i hf hok => hCap f l i hf (hok hM)) hAnalytic hB).1
      have hsn : (s ^ 2) ^ r ≠ 0 := by positivity
      apply (summable_mul_left_iff hsn).mp
      simpa only [weighted, row, ite_eq_left hM, ← mul_assoc, W, s, w, ec] using h
    · simp only [weighted, row, ite_eq_right hM, norm_zero, mul_zero, summable_zero]
  have hp (r : ℕ) (M : VacuumMarkedSets r) :
      let v (d : SourceRGVacuumColorDatum (r + 1)) :=
        ∑' z : VacuumPositions d, weighted ⟨r, d, M, z⟩
      Summable v ∧ (∑' d, v d) ≤ if M.val.card = 1 then 4 * (s * X) * U ^ r else 0 := by
    intro v
    by_cases hM : M.val.card = 1
    · have h := sourceRGRunningVacuumTaylorDegrees_sum_le_of_fixedMarkBudgets
        Q Kf L₀ M₀ sites y D shells H V j hρ hCpoint G hpoint hU cap hCap₀ Bfix hOrdinary
        (mul_nonneg hs.le hX) (by norm_num : (0 : ℝ) ≤ 1) r M (0 : Fin 2) e
        (fun l _ _ => by
          simpa only [one_pow, mul_one, cap] using
            sourceRGFixedMarkVacuum_degreeCap_sum hs hρ hCg.le hDegree hX)
        (fun f l i hf hok => hCap f l i hf (hok hM)) hAnalytic hB
      simp only [v, weighted, row, ite_eq_left hM]
      refine ⟨h.1, h.2.trans_eq ?_⟩
      simp only [hM, ite_eq_left (by decide : (1 : ℕ) ≤ 2), Nat.sub_self, Nat.add_sub_cancel,
        pow_zero, pow_one, one_pow, one_mul, mul_one,
        show (2 : ℝ) ^ (2 + 1 - 1 : ℕ) = 4 by norm_num]
      change U ^ r * (s * X) * 4 = _
      ring
    · simp only [v, weighted, row, ite_eq_right hM, norm_zero, mul_zero, tsum_zero, summable_zero, le_refl, and_self]
  have hSum (r : ℕ) : (∑ M : VacuumMarkedSets r,
       ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' z : VacuumPositions d, weighted ⟨r, d, M, z⟩) ≤
        (8 * (s * X)) * (1 / 2 : ℝ) ^ (r + 1) := by
    refine (Finset.sum_le_sum fun M _ => (hp r M).2).trans ?_
    rw [← Finset.sum_filter]
    let S := (Finset.univ : Finset (VacuumMarkedSets r)).filter (fun M => M.val.card = 1)
    have hCard : S.card ≤ r + 1 := by
      let pick (M : S) := Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp M.property).2)
      have hpick (M : S) : M.val.val = {pick M} :=
        Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp M.property).2)
      have hInj : Function.Injective pick := fun M N h => Subtype.ext (Subtype.ext
        ((hpick M).trans (h ▸ (hpick N).symm)))
      have h := Fintype.card_le_of_injective pick hInj
      simpa only [Fintype.card_coe, Fintype.card_fin] using h
    change (∑ _M ∈ S, 4 * (s * X) * U ^ r) ≤ _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hGeom : (r + 1 : ℝ) * U ^ r ≤ (1 / 2 : ℝ) ^ r := by
      calc
        _ ≤ (2 : ℝ) ^ r * (1 / 4 : ℝ) ^ r :=
          mul_le_mul (by exact_mod_cast (show r + 1 ≤ 2 ^ r by simpa using Nat.choose_succ_le_two_pow r 1))
            (pow_le_pow_left₀ hU₀ hSmall r) (pow_nonneg hU₀ _) (by positivity)
        _ = _ := by rw [← mul_pow]; norm_num
    calc
      _ ≤ (r + 1 : ℝ) * (4 * (s * X) * U ^ r) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
      _ = (4 * (s * X)) * ((r + 1 : ℝ) * U ^ r) := by ring
      _ ≤ (4 * (s * X)) * (1 / 2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hGeom (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hWeighted := vacuumRows_sum_of_arity weighted hw₀ (8 * (s * X))
    hf (fun r M => (hp r M).1) hSum
  have hW : 1 ≤ W := Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))
  have hdom (u : SourceRGRunningVacuumIndex) : ‖row u‖ ≤ weighted u :=
    le_mul_of_one_le_left (norm_nonneg _) hW
  have hS := hWeighted.1.of_nonneg_of_le (fun u => norm_nonneg (row u)) hdom
  exact ⟨hS, (norm_tsum_le_tsum_norm hS).trans ((hS.tsum_le_tsum hdom hWeighted.1).trans hWeighted.2)⟩

/-- The new merger in the vacuum is controlled by the running fixed-tuple
field budget. Each marked child pays its own vacuum scale. -/
theorem sourceRGTwoSourceCurrentMerger_of_fixedMarkField
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D shells H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput D shells H V j).normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 4)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) {Cmark R : ℝ}
    (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
    let damp := (2 : ℝ) ^ (-(3 : ℝ) * j / 4)
    let word {m : ℕ} (e' : Fin m → CoefficientRgEdge) :=
      let T := coefficientRgSourceTupleSupport e'
      let eT (i : Fin m) : T := ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D shells H V w j κ ρ eT
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge,
      Summable (word e') ∧ s * (∑' z, word e' z) ≤ Cmark * damp * R ^ m) →
    let L := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * R
    let row (u : SourceRGRunningVacuumIndex) :=
      if 2 ≤ u.2.2.1.val.card then coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D shells H V
          (coefficientRgFirstStepSourceField w D.shell.p) j A u) e else 0
    (Summable fun u => ‖row u‖) ∧ ‖∑' u, row u‖ ≤
      L ^ 2 * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * j) *
        Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter (Subtype.val ∘ e)))) := by
  intro s w damp word hAnalytic hWord L row
  have hs := G.scale_pos
  have hcg := G.gram_pos
  have hOrdinary : 4 * Real.sqrt Cgram ≤ ρ :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)).trans hDegree
  let b (m : ℕ) := Cmark * damp * R ^ m / s
  have hb (m : ℕ) : 0 ≤ b m := by unfold b damp; positivity
  let cap (f m : ℕ) := s * b m / (ρ * Real.sqrt s) ^ f
  have hcap (f m : ℕ) : 0 ≤ cap f m := by unfold cap; positivity
  obtain ⟨hB, hCaps⟩ := sourceRGFixedMarkVacuum_degreeCap_of_wordBound D shells H V w j κ hρ
    (fun m _ => b m) (fun hm e' => ⟨(hWord hm e').1, (le_div_iff₀ hs).mpr (by
      simpa only [mul_comm] using (hWord hm e').2)⟩)
  let Bfix (f m : ℕ) (e' : Fin m → CoefficientRgEdge) :=
    if m = 0 then 0 else
      (∑' z, sourceRGMixedRunningFixedMarkRow D shells H V w j κ (f := f) (fun _ => True) e' z) /
        (f.factorial : ℝ)
  have hBfix : SourceRGRunningFixedMarkBudget D shells H V w j κ Bfix := by
    intro f m e' hf hm
    simpa only [Bfix, ite_eq_right hm] using hB f m e' hf hm
  have hBudget (m : ℕ) (_ : m ≠ 0) :
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * s)) ^ (n + 2) * cap (n + 2) m
      Summable a ∧ ∑' n, a n ≤ Cmark * damp * R ^ m := by
    have h := sourceRGFixedMarkVacuum_degreeCap_sum hs hρ hcg.le hDegree (hb m)
    exact ⟨h.1, h.2.trans_eq (by
      change s * b m = _
      unfold b
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne'])⟩
  refine sourceRGTwoSourceCurrentMerger_sum_le_of_fixedMarkBudgets Q Kf L₀ M₀ sites y
    D shells H V j hρ hCpoint G hpoint hU cap hcap Bfix hOrdinary hCmark hR
    hBudget hSmall e ?_ hAnalytic hBfix
  intro f l i hf
  by_cases hl : l = 0
  · simpa only [Bfix, ite_eq_left hl] using hcap f l
  · simpa only [Bfix, ite_eq_right hl] using hCaps f l (fun k => (e (i k)).val) hf hl

/-- The actual signed two-source readout splits by whether the vacuum
root has one or at least two marked children. Both sums use exactly
the signed Taylor rows on the same finite support. -/
theorem sourceRGTwoSourceVacuumReadout_le_of_sectors
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (e : Fin 2 → E) {X Y : ℝ} :
    let δ := coefficientRgFirstStepSourceField w D.shell.p (F := E)
    let row (u : SourceRGRunningVacuumIndex) :=
      coefficientRgSourceTaylorReadout (fun A => sourceRGRunningVacuumTerm D g H V δ j A u) e
    let carry (u : SourceRGRunningVacuumIndex) := if u.2.2.1.val.card = 1 then row u else 0
    let fresh (u : SourceRGRunningVacuumIndex) := if 2 ≤ u.2.2.1.val.card then row u else 0
    coefficientRgSourceTaylorReadout (sourceRGSourceOnlyScaleTerm D g H V δ j) e = ∑' u, row u →
    (Summable (fun u => ‖carry u‖) ∧ ‖∑' u, carry u‖ ≤ X) →
    (Summable (fun u => ‖fresh u‖) ∧ ‖∑' u, fresh u‖ ≤ Y) →
    ‖coefficientRgSourceTaylorReadout (sourceRGSourceOnlyScaleTerm D g H V δ j) e‖ ≤ X + Y := by
  intro δ row carry fresh hReadout hCarry hFresh
  have hrow : row = fun u => carry u + fresh u := by
    funext u
    have hp := Finset.card_pos.mpr (Finset.mem_filter.mp u.2.2.1.property).2
    by_cases h : u.2.2.1.val.card = 1
    · have he : ¬ 2 ≤ u.2.2.1.val.card := by omega
      simp only [carry, fresh, ite_eq_left h, ite_eq_right he, add_zero]
    · have he : 2 ≤ u.2.2.1.val.card := by omega
      simp only [carry, fresh, ite_eq_right h, ite_eq_left he, zero_add]
  rw [hReadout, hrow, Summable.tsum_add hCarry.1.of_norm hFresh.1.of_norm]
  exact (norm_add_le _ _).trans (add_le_add hCarry.2 hFresh.2)

end TiltedIsing.Impl.RG

end
