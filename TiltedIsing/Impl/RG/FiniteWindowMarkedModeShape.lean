-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedScalarShapeRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import all TiltedIsing.Impl.RG.FiniteWindowMarkedTestModes
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferReanchor
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import Mathlib.Tactic

public section

open MeasureTheory TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem markedTransferCharacter_eq_densityPhase (T : ℝ) (q : ℤ × ℤ) (x : ℝ × ℝ) :
    (finiteWindowTransferCharacter T x q)⁻¹ =
      referenceUV_densityPhase T (-q) (referenceUV_toSquareTorus T x) := by
  rw [finiteWindowTransferCharacter_inv_eq_fourier, referenceUV_densityPhase_toSquareTorus]
  congr 1
  simp only [dot, packet7C3WardPeriodicMode, referenceDensityTorusDifferencePhase,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  push_cast
  ring

private theorem markedTransferWord_eq_integrated (w : Window) {f m : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) (q : Fin m → ℤ × ℤ)
    (V : VM f m) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let F (y : Pos f m) := ∏ i, (finiteWindowTransferCharacter T (y (.inr i)) (q i))⁻¹
    let W (y : Pos f m) := ExteriorAlgebra.ιMulti ℂ f (fun l =>
      nativeOrdinaryOccurrenceJet c w.L T a (β l) ((dirs l).map ![(1,0),(0,1)]) (y (.inl l)))
    (∑ u : Finset (Fin (4*irDim c w.L)),
      (∫ᵛ y, F y * (basis _).coord u (W y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T V]) • basis _ u) =
      finiteWindowTransferWord w β dirs q V := by
  classical
  intro c T a F W
  unfold finiteWindowTransferWord
  dsimp only
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  apply VectorMeasure.integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    unfold nativeOrdinaryLabelledRetainedRead F W
    simp only [Function.comp_apply]
    exact mul_comm _ _

/-- The restored transfer-word cumulant of a fixed shape and a conserving ordered list of
modes reads the placed histories through the same relative source phases as the profile
product. The factor is the Haar area of one common translation. -/
theorem packet9MarkedScalarModeShape_read_eq_placed
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {m : ℕ} (anchor : Fin m)
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (hq : ∑ i, q i = 0) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let A := selectedPlaneOccurrenceFamily d
    let V := selectedPlaneVertexInput d U col
    let tr (i : Fin (d.r+1)) (a : Fin (d.sources i)) := q (d.sourceSlots.symm ⟨i,a⟩)
    let Dirs (i : Fin (d.r+1)) := selectedPlaneDirections ∘ d.legs i
    (∀ i, IsFiniteMeasure (V i).variation) →
    selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute
        (finiteWindowTransferWord w (Prod.fst ∘ d.legs i) (Dirs i) (tr i) (V i)))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        (T : ℂ)^2 * ∫ᵛ x, (∏ i, referenceUV_densityPhase T (-q i)
          (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L)
            A d.pick H 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            Dirs d.sourceSlots (.inr anchor) V (selectedPlaneOccurrenceFactor d)] := by
  classical
  intro c T C A V tr Dirs hV
  let G (i : Fin (d.r+1)) (y : Pos (d.fields i) (d.sources i)) :=
    ∏ a, (finiteWindowTransferCharacter T (y (.inr a)) (tr i a))⁻¹
  let φ (y : Fin m → ReferenceUVSquareTorus T) := ∏ i, referenceUV_densityPhase T (-q i) (y i)
  have hφ : Continuous φ := continuous_finsetProd _ fun i _ =>
    (continuous_densityPhase _ _).comp (continuous_apply i)
  have hNorm (p : ℤ × ℤ) (x : ReferenceUVSquareTorus T) :
      ‖referenceUV_densityPhase T p x‖ = 1 := by
    simp [referenceUV_densityPhase]
  have hφBound (y) : ‖φ y‖ ≤ 1 := by
    rw [show ‖φ y‖ = 1 by simp [φ, norm_prod, hNorm]]
  have hG (i : Fin (d.r+1)) : Continuous (G i) := by
    simp only [G, markedTransferCharacter_eq_densityPhase]
    apply continuous_finsetProd _ fun a _ => (continuous_densityPhase _ _).comp ?_
    exact (((AddCircle.continuous_mk' T).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' T).comp continuous_snd)).comp (continuous_apply _)
  have hGB (i : Fin (d.r+1)) (y) : ‖G i y‖ ≤ 1 := by
    rw [show ‖G i y‖ = 1 by simp [G, norm_prod, markedTransferCharacter_eq_densityPhase, hNorm]]
  have hProd (y : ∀ i, Pos (d.fields i) (d.sources i)) :
      let x : Pos 0 m := Sum.elim Fin.elim0 (fun l => y (d.sourceSlots l).1 (.inr (d.sourceSlots l).2))
      (∏ i, G i (y i)) = φ (fun l => referenceUV_relativeTorusPositions T (.inr anchor) x (.inr l)) := by
    intro x
    let f (p : Σ i, Fin (d.sources i)) :=
      (finiteWindowTransferCharacter T (y p.1 (.inr p.2)) (q (d.sourceSlots.symm p)))⁻¹
    have hGprod : (∏ i, G i (y i)) = ∏ l, f (d.sourceSlots l) := by
      rw [d.sourceSlots.prod_comp f]
      exact (Fintype.prod_sigma' (fun i a => f ⟨i,a⟩)).symm
    rw [hGprod]
    simp only [f, Equiv.symm_apply_apply, markedTransferCharacter_eq_densityPhase]
    change (∏ i, referenceUV_densityPhase T (-q i) (referenceUV_toSquareTorus T (x (.inr i)))) = _
    let u := referenceUV_toSquareTorus T (x (.inr anchor))
    let z (i : Fin m) := referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i)
    have hz (i : Fin m) : referenceUV_toSquareTorus T (x (.inr i)) = z i + u := by
      dsimp only [z, u, referenceUV_relativeTorusPositions]
      rw [referencePlanar_toSquareTorus_sub, sub_add_cancel]
    simp_rw [hz, densityPhase_add]
    rw [Finset.prod_mul_distrib, markedDensityPhase_prod, Finset.sum_neg_distrib, hq, neg_zero]
    simp [φ, z, referenceUV_densityPhase]
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let W (i : Fin (d.r+1)) (y : Pos (d.fields i) (d.sources i)) :=
    ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
      nativeOrdinaryOccurrenceJet c w.L T a (d.legs i l).1
        ((Dirs i l).map ![(1,0),(0,1)]) (y (.inl l)))
  have hQ (i : Fin (d.r+1)) :
      (∑ u : Finset (Fin (4*irDim c w.L)),
        (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_restoreCoefficient T (V i)]) • basis _ u) =
      finiteWindowTransferWord w (Prod.fst ∘ d.legs i) (Dirs i) (tr i) (V i) :=
    markedTransferWord_eq_integrated w (Prod.fst ∘ d.legs i) (Dirs i) (tr i) (V i)
  have hShape := packet9MarkedScalarShape_read_eq_placed w g j anchor d U col G
    (fun i => (hG i).measurable) (fun _ => 1) hGB φ 1 hV hφ.measurable hφBound hProd
  change selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute
      (∑ u : Finset (Fin (4*irDim c w.L)),
        (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_restoreCoefficient T (V i)]) • basis _ u))))) = _ at hShape
  simpa only [hQ, φ, T, c, A, V, Dirs, Function.comp_def] using hShape

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
