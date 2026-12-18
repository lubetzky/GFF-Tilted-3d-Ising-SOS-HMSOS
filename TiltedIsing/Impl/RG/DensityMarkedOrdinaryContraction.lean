-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityRawWickContraction
public import TiltedIsing.Impl.RG.DensityOrdinarySlot

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Replace the entire ordinary background of one signed datum while holding
the source-relative marked child fixed. The marked disc mass pays the
complete majorants for every intermediate assignment. -/
theorem sourceRGRawColorContraction_tested_eq_of_markedDiscMass_and_ordinaryAction
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    {K L : JetKernel D.shell.p} (hAct : (sourceRGActionSetoid D j).r K L)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    {R : ℝ} (hR : R ≤ Real.pi) (φ : JetLowFamily R d.external)
    (hφ : ∀ l α, ∀ᵐ q ∂(φ l α).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
    let g := sourceRGPairing D shells j
    let read (V : JetKernel D.shell.p) :=
      ∑ α : Fin d.external → JetLeg, ∑' x,
        sourceRGRawColorContraction g (r + 1) d (Function.update (fun _ => V.value) root U)
          d.external α x * ∏ l, φ.jetValue l (α l) (x l)
    read K = read L := by
  classical
  intro g read
  obtain ⟨G⟩ := H.1.2
  let V (S : Finset (Fin (r + 1))) (i : Fin (r + 1)) := if i ∈ S then L else K
  let A S := Function.update (fun i => (V S i).value) root U
  let test (A : Fin (r + 1) → SourceRGRawKernel) :=
    ∑ α : Fin d.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g (r + 1) d A d.external α x *
        ∏ l, φ.jetValue l (α l) (x l)
  have hMass (S : Finset (Fin (r + 1))) (T : ℝ) (hT : 0 ≤ T) :
      Summable (jetKernelOneStepCompleteMajorant d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (A S)) T (fun _ _ => 1)) :=
    sourceRGRawCompleteMajorant_of_finiteAt_children_and_markedDiscMass G hs hρ d root (V S)
      (fun i _ => by by_cases h : i ∈ S <;> simp [V, h, hK, hL]) U hU T hT
  have hEq (S : Finset (Fin (r + 1))) : test (A ∅) = test (A S) := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i S hi hIH =>
      rw [hIH]
      by_cases hiRoot : i = root
      · have hSame : A S = A (insert i S) := by
          funext l
          by_cases hl : l = root
          · subst l
            simp [A]
          · simp [A, V, Finset.mem_insert, hl, hiRoot]
        rw [hSame]
      · have hFrom : Function.update (A S) i K.value = A S := by
          apply Function.update_eq_self_iff.mpr
          simp [A, V, hiRoot, hi]
        have hTo : Function.update (A S) i L.value = A (insert i S) := by
          funext l
          by_cases hl : l = i
          · subst l
            simp [A, V, hiRoot]
          · by_cases hroot : l = root
            · subst l
              simp [A, hl]
            · simp [A, V, hl, hroot]
        have h := sourceRGRawColorContraction_tested_eq_of_ordinaryAction
          D shells j H d i (A S) root (Ne.symm hiRoot) hAct hρ hK hL hR φ hφ
        have he : test (Function.update (A S) i K.value) = test (Function.update (A S) i L.value) := by
          apply h
          intro Y hY T hT
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
          rcases hY with rfl | rfl
          · simpa only [hFrom] using hMass S T hT
          · simpa only [hTo] using hMass (insert i S) T hT
        rwa [hFrom, hTo] at he
  simpa only [test, A, V, Finset.notMem_empty, Finset.mem_univ, ite_false, ite_true, read] using
    hEq Finset.univ

end TiltedIsing.Impl.RG
