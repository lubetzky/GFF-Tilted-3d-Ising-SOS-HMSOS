-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStep
import all TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import Mathlib.Tactic

/-! # Incoming degree masses on an arbitrary finite source support -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal ENNReal

/-- The actual incoming row in the word norm at a tuple in a finite support. -/
@[expose] noncomputable def sourceRGFixedMarkWordRow
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ ρ : ℝ) {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E)
    (z : SourceRGFixedMarkWord) : ℝ :=
  sourceRGFixedMarkWordWeight κ ρ (infraredScale D.shell j) (Subtype.val ∘ e) z *
    ‖coefficientRgSourceTaylorReadout (fun t => sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) (F := E) j t z.1.val
      (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖

/-- Extending the source space changes neither the physical tuple nor the
Taylor coefficient of its running field word. -/
theorem sourceRGFixedMarkWordRow_eq_on_tupleSupport_of_series
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ ρ : ℝ) {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E)
    (z : SourceRGFixedMarkWord) {r : ℝ≥0∞}
    (p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ)
    (hp : HasFPowerSeriesOnBall (fun t => sourceRGSourceFieldDifference D g H V
      (coefficientRgFirstStepSourceField w D.shell.p) (F := E) j t z.1.val
      (fun i => (z.2 i).1) (fun i => (z.2 i).2)) p 0 r) :
    let T := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
    let eT (i : Fin m) : T := ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    sourceRGFixedMarkWordRow D g H V w j κ ρ eT z = sourceRGFixedMarkWordRow D g H V w j κ ρ e z := by
  intro T eT
  let G (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F) :=
    sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      j A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
  have h (F : Finset CoefficientRgEdge) (hFE : F ⊆ E) (A : CoefficientRgFiniteSource F) :
      G F A = G E (coefficientRgSourceExtendTo F E A) := by
    have he := sourceRGSourceFieldDifference_comp D g H V
      (coefficientRgFirstStepSourceField w D.shell.p)
      (coefficientRgFirstStepSourceField w D.shell.p) (coefficientRgSourceExtendTo F E)
      (fun A' => by
        unfold coefficientRgFirstStepSourceField
        rw [coefficientRgFirstStepSourcePart_eq_of_extension w A' _
          (coefficientRgSourceExtendTo_zeroExtension hFE A')]) j A
    exact congrFun (congrFun (congrFun he.symm z.1.val) (fun i => (z.2 i).1)) (fun i => (z.2 i).2)
  have hEq := sourceTupleReadout_eq_on_of_powerSeries G hp (fun hFE A => h _ hFE A) e
  unfold sourceRGFixedMarkWordRow
  exact congrArg (fun c : ℂ => sourceRGFixedMarkWordWeight κ ρ (infraredScale D.shell j)
    (Subtype.val ∘ e) z * ‖c‖) hEq

/-- The actual fixed-tuple norm decomposes into incoming degree rows.
In the units of the counted Wick bound, their sum is exactly the word
mass, and the degree bound can be chosen as the actual spatial mass. -/
theorem sourceRGFixedMarkIncomingDegree_of_summable
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let s := infraredScale D.shell j
    let word {m : ℕ} (e : Fin m → CoefficientRgEdge) :=
      let T := coefficientRgSourceTupleSupport e
      let eT (i : Fin m) : T := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D g H V w j κ ρ eT
    let B (f m : ℕ) (e : Fin m → CoefficientRgEdge) :=
      (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := f) (fun _ => True) e z) /
        (f.factorial : ℝ)
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge, Summable (word e)) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B ∧
      ∀ {m : ℕ} (_ : m ≠ 0) (e : Fin m → CoefficientRgEdge),
        let row (d : ℕ) := s⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) * B (d + 2) m e
        Summable row ∧ ∑' d, row d = ∑' z, word e z := by
  intro s word B h
  have hFib (m : ℕ) (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :=
    (sourceRGFixedMarkWordMass_eq_degreeRows D g H V w j κ hρ hm e)
  refine ⟨?_, ?_⟩
  · intro f m e hf hm
    refine ⟨((hFib m hm e).1.mp (h hm e)).1 ⟨f, hf⟩, ?_⟩
    dsimp only [B]
    rw [mul_div_cancel₀ _ (by positivity : (f.factorial : ℝ) ≠ 0)]
  · intro m hm e row
    let shift : ℕ ≃ {n : ℕ // 2 ≤ n} :=
      { toFun := fun d => ⟨d + 2, by omega⟩
        invFun := fun d => d.val - 2
        left_inv := fun d => Nat.add_sub_cancel d 2
        right_inv := fun d => Subtype.ext (Nat.sub_add_cancel d.property) }
    let mass (d : {n : ℕ // 2 ≤ n}) :=
      s⁻¹ * ρ ^ d.val * (Real.sqrt s) ^ d.val * B d.val m e
    have hword := h hm e
    have hmass : Summable mass := ((hFib m hm e).1.mp hword).2
    exact ⟨shift.summable_iff.mpr hmass, (shift.tsum_eq mass).trans ((hFib m hm e).2 hword).symm⟩

end TiltedIsing.Impl.RG

end
