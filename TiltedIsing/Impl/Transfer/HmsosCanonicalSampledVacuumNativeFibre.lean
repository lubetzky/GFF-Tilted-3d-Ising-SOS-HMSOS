-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumNativeCoefficient

/-! # From the native position sum to the absolute occurrence words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- When there are no external fields, the native fast position table
and the complete canonical occurrence table have the same slots. -/
@[expose] def hmsosSampledShell_vacuumFastOccurrencesEquiv
    {q n : ℕ} (hn : n = 0) (A : Type*) :
    (Fin (q + q) → A) ≃ (Fin (q + q + n) → A) where
  toFun z := Fin.append z (fun i : Fin n => (Fin.cast hn i).elim0)
  invFun z := z ∘ Fin.castAdd n
  left_inv z := funext (Fin.append_left _ _)
  right_inv z := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => (Fin.cast hn l).elim0) i
    exact Fin.append_left _ _ l

/-- Order the native position sum by absolute complete occurrences.
At each occurrence word the finite marked masks become the canonical
allocation sum. The position sum is exchanged only with a finite sum
of absolutely summable native coefficients. -/
theorem hmsosSampledShell_nativeVacuumTsum_eq_allocations
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) {ρ cg : ℝ} (hρ : 0 < ρ) (hc : 0 < cg)
    {r m : ℕ} (t : SourceRGVacuumColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (e : Fin (m + 1) → E) :
    let δ := sourceRGSourceFieldDifference D g H V (F := E)
      (coefficientRgFirstStepSourceField w D.shell.p) j
    (∀ n α x, ∃ p R, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n α x) p 0 R) →
    let role := jetKernelOneStepInputRole t.selection
      (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let M := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty
    let native (b : M) (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      coefficientRgSourceTaylorReadout
        (fun A => sourceRGRunningVacuumTerm D g H V (coefficientRgFirstStepSourceField w D.shell.p)
          j A ⟨r, t, b, z⟩) e
    Summable (fun v : M × (Fin (q + q) → JetLeg × (ℤ × ℤ)) => ‖native v.1 v.2‖) →
    let s := infraredScale D.shell j
    let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
      jetKernelOneStepUnitPairing s cg (sourceRGPairing D g j).value l v
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let labels (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (Fintype.equivFin {l : Fin (m + 1) // owner l = i}).symm
    (∑' v : M × (Fin (q + q) → JetLeg × (ℤ × ℤ)), native v.1 v.2) =
      ∑' z : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
        ∑ owner : Fin (m + 1) → Fin (r + 1),
          ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
            ((m + 1).factorial : ℂ)) *
          (∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
            let J := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
            let endpt (i : Fin (r + 1)) := hmsosSampledShell_planarVacuumChild τ ρ s
              (fun a x => sourceRGMixedRunningChild D g H V w j (t.mask i) a x
                (fun l => (e (labels owner i l).val).val))
              (fun l => (z ((t.family.words i).get l)).1)
              (fun l => (z ((t.family.words i).get l)).2)
            (c * ∏ i, endpt i) * renormalizedVertexBBFChannel t.family J h.1.val h.2.val) := by
  intro δ hSeries role q n M native hNative s G c labels
  let X := Fin (q + q) → JetLeg × (ℤ × ℤ)
  let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
  let eqv : X ≃ Z := hmsosSampledShell_vacuumFastOccurrencesEquiv t.vacuum _
  let g₁ (z : Z) :=
    let J := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
    ∑ owner : Fin (m + 1) → Fin (r + 1),
      ((∏ i, ((Fintype.card {l : Fin (m + 1) // owner l = i}).factorial : ℂ)) /
        ((m + 1).factorial : ℂ)) *
        ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
          let endpt (i : Fin (r + 1)) := hmsosSampledShell_planarVacuumChild τ ρ s
            (fun a x => sourceRGMixedRunningChild D g H V w j (t.mask i) a x
              (fun l => (e (labels owner i l).val).val))
            (fun l => (z ((t.family.words i).get l)).1)
            (fun l => (z ((t.family.words i).get l)).2)
          (c * ∏ i, endpt i) * renormalizedVertexBBFChannel t.family J h.1.val h.2.val
  have hAbs' (b : M) : Summable (fun z : X => ‖native b z‖) :=
    ((summable_prod_of_nonneg (fun v : M × X => norm_nonneg (native v.1 v.2))).mp hNative).1 b
  have hLocal (z : X) : (∑ b : M, native b z) = g₁ (eqv z) := by
    have hz : (Fin.append z (fun l : Fin n => (Fin.cast t.vacuum l).elim0)) ∘ Fin.castAdd n = z :=
      funext (Fin.append_left _ _)
    have hWord : eqv z = Fin.append z (fun l : Fin n => (Fin.cast t.vacuum l).elim0) := rfl
    refine (hmsosSampledShell_nativeVacuumTaylor_eq_allocations D g H V w τ j hρ hc t e hSeries z).trans ?_
    simp only [g₁, hWord, hz, Finset.mul_sum]
    rfl
  calc
    _ = ∑' b : M, ∑' z : X, native b z := hNative.of_norm.tsum_prod
    _ = ∑' z : X, ∑ b : M, native b z :=
      (tsum_fintype _).trans (Summable.tsum_finsetSum
        (fun b _ => (hAbs' b).of_norm)).symm
    _ = ∑' z : X, g₁ (eqv z) := tsum_congr hLocal
    _ = ∑' z : Z, g₁ z := eqv.tsum_eq g₁

end TiltedIsing.Impl.Transfer

end
