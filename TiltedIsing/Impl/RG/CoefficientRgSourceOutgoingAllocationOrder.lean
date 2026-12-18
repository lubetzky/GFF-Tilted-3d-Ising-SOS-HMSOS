-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingCount
import all TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
import Mathlib.Tactic

/-! # Order independence within each allocated source block -/

public section

namespace TiltedIsing.Impl.RG

/-- Reordering the marks of one child preserves its signed Taylor
coefficient. A common finite support witnesses both readouts, so the
permutation can repeat physical edges. -/
theorem sourceRGMixedRunningChild_comp_perm_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg)
    (x : Fin f → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) (π : Equiv.Perm (Fin m))
    (hAnalytic : ∀ (E : Finset CoefficientRgEdge), AnalyticAt ℂ
      (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A f α x) 0) :
    sourceRGMixedRunningChild D g H V w j mask α x (e ∘ π) =
      sourceRGMixedRunningChild D g H V w j mask α x e := by
  classical
  by_cases hmask : mask α
  · by_cases hm : m = 0
    · simp only [sourceRGMixedRunningChild, hmask, hm, ite_true]
    · simp only [sourceRGMixedRunningChild, hmask, hm, ite_true, ite_false]
      let G (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :=
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p) j A f α x
      let E := coefficientRgSourceTupleSupport e
      let v (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      obtain ⟨p, R, hP⟩ := hAnalytic E
      have hCompat {F : Finset CoefficientRgEdge} (hFE : F ⊆ E)
          (A : CoefficientRgFiniteSource F) :
          G F A = G E (coefficientRgSourceExtendTo F E A) := by
        have hz (t : CoefficientRgFiniteSource F) :
            coefficientRgFirstStepSourceField w D.shell.p (coefficientRgSourceExtendTo F E t) =
              coefficientRgFirstStepSourceField w D.shell.p t := by
          have he := coefficientRgFirstStepSourcePart_eq_of_extension w t
            (coefficientRgSourceExtendTo F E t) (coefficientRgSourceExtendTo_zeroExtension hFE t)
          funext n a u
          simp only [coefficientRgFirstStepSourceField, ← he]
        exact (congrArg (fun K : SourceRGRawKernel => K f α x)
          (sourceRGSourceFieldDifference_comp D g H V _ _ _ hz j A)).symm
      have hCoefficient (u : Fin m → E) : coefficientRgSourceTupleReadout G (Subtype.val ∘ u) =
          coefficientRgSourceTaylorReadout (G E) u :=
        sourceTupleReadout_eq_on_of_powerSeries G hP hCompat u
      change coefficientRgSourceTupleReadout G (Subtype.val ∘ (v ∘ π)) =
        coefficientRgSourceTupleReadout G (Subtype.val ∘ v)
      rw [hCoefficient, hCoefficient]
      unfold coefficientRgSourceTaylorReadout
      exact congrArg ((m.factorial : ℂ)⁻¹ * ·) (hP.analyticAt.contDiffAt.iteratedFDeriv_comp_perm
        (fun i => (Pi.single (v i) 1 : CoefficientRgFiniteSource E)) π)
  · simp only [sourceRGMixedRunningChild, hmask, ite_false]

/-- The full absolute outgoing row is independent of the enumerations
of the fibres of its source allocation. This permits one enumeration
for the entire degree and Wick history sum. -/
theorem sourceRGOutgoingColorRow_labels_eq_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (pin : Fin d.external) (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ)
    (labels labels' : ∀ i, Fin (count i) ≃ {l : Fin m // owner l = i})
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (hAnalytic : ∀ (E : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ
      (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference D g H V
        (coefficientRgFirstStepSourceField w D.shell.p) j A n a u) 0) :
    sourceRGOutgoingColorRow D g H V w j κ d pin owner typ count labels h =
      sourceRGOutgoingColorRow D g H V w j κ d pin owner typ count labels' h := by
  funext v
  let e (l : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (v.2 l), typ l)
  let K (L : ∀ i, Fin (count i) ≃ {l : Fin m // owner l = i})
      (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg)
      (u : Fin (d.family.words i).length → ℤ × ℤ) :=
    sourceRGMixedRunningChild D g H V w j (d.mask i) a u (fun l => e (L i l).val)
  have hK : K labels = K labels' := by
    funext i a u
    let π := (labels' i).trans (labels i).symm
    have hperm (l : Fin (count i)) : labels i (π l) = labels' i l :=
      (labels i).apply_symm_apply (labels' i l)
    have he : (fun l => e (labels i l).val) ∘ π = fun l => e (labels' i l).val :=
      funext fun l => congrArg (fun k : {l : Fin m // owner l = i} => e k.val) (hperm l)
    have hv := sourceRGMixedRunningChild_comp_perm_of_analytic D g H V w j (d.mask i) a u
      (fun l => e (labels i l).val) π (fun E => hAnalytic E _ _ _)
    rw [he] at hv
    exact hv.symm
  unfold sourceRGOutgoingColorRow
  dsimp only
  change _ * (‖_ * (_ * (jetKernelOneStepInputProduct d.family (K labels) v.1.val * _))‖ / _) =
    _ * (‖_ * (_ * (jetKernelOneStepInputProduct d.family (K labels') v.1.val * _))‖ / _)
  rw [hK]

end TiltedIsing.Impl.RG

end
