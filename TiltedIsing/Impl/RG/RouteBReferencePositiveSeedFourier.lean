-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactMarkedMeasure
public import TiltedIsing.Impl.Reference.W4MarkedSeedNormBound
public import TiltedIsing.Impl.Reference.W4B1OrdinarySector
public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter
import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf
import TiltedIsing.Impl.Reference.W4MarkedReadSymbol

/-! # The positive marked seed orders on conserving zero-transfer tests -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 GMT20Parameters
open Weak51.FiniteWindow

private theorem planeOrdinaryPhase_integral_reanchor
    (D : AdaptedInfraredCutoffData) {f : ℕ} (a : Fin f → Fin 4) (q : Fin f → ℝ × ℝ)
    (hzero : jetQuasiMomentum a q = 0)
    (j : Fin f ⊕ Fin 1) (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] :
    (∫ᵛ x, planeOrdinaryPhase D a q (fermionRestrict f 1 x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map (referenceUV_reanchor j)]) =
    ∫ᵛ x, planeOrdinaryPhase D a q (fermionRestrict f 1 x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let Q (i : Fin f) := (packet7InitialRadius D / 2)⁻¹ •
    (packet7C3Parameters D).chartInv (jetLabelSign (a i) • q i)
  let P : Fin f ⊕ Fin 1 → ℝ × ℝ := Sum.elim Q (fun _ => 0)
  have hQ : ∑ i, Q i = 0 := by
    simp only [Q, ← Finset.smul_sum]
    have h := chartInv_finsum_smul (packet7C3Parameters D) (fun _ : Fin f => 1)
      (fun i => jetLabelSign (a i) • q i)
    simp only [one_smul] at h
    rw [← h, show (∑ i, jetLabelSign (a i) • q i) = 0 from hzero]
    simp [GMT20Parameters.chartInv]
  have hP : ∑ i, P i = 0 := by simp [P, Fintype.sum_sum_type, hQ]
  have he (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) :
      (∏ i, o4WardSamplingPhase (P i) (x i)) =
        planeOrdinaryPhase D a q (fermionRestrict f 1 x) := by
    rw [Fintype.prod_sum_type]
    simp [P, Q, planeOrdinaryPhase, fermionRestrict, o4WardSamplingPhase, momentumPairing]
  simpa only [he] using routeB_uvConservingFourier_eq_of_reanchor j P hP μ

/-- The positive marked UV coefficient of the selected seed gives the native
marked symbol at the same order. The common source factor multiplies the
already signed permutation sum of the field-pinned measures. -/
theorem routeB_positiveSeedFourier_eq_markedOrder_of_fieldPinned
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders)
    (w : ℤˣ) (u : ℂ) (r n : ℕ) (a : Fin (n+1) → Fin 4) (q : Fin (n+1) → ℝ × ℝ)
    (hdegree : 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels a)
    (hcharge : jetWordMomentum D.shell.p (fun i => (a i, JetMultiIndex.zero)) = 0)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0) (hzero : jetQuasiMomentum a q = 0) :
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    let pin : Fin (n+1) ⊕ Fin 1 := .inl ⟨0, by omega⟩
    (∀ β, V (n+1) 1 hdegree.1 χ β (r+1) =
      (markedUVOrders D w (n+1) hdegree.1 β (r+1)).map (referenceUV_reanchor pin)) →
    (markedUVRead D (markedUVOrderMeasures D w u r)).symbol n a q =
      (packet7C3SeedPhysicalFactor D (n+1) : ℂ) *
        ∑ π : Equiv.Perm (Fin (n+1)), (π.sign : ℂ) *
          (markedUVSeedSourceFactor D *
          ∫ᵛ x, planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict (n+1) 1 x)
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              u^(r+1) • V (n+1) 1 hdegree.1 χ
                (packet7C3SeedLabelEquiv D (n+1) (fun i => referenceTorus_jetToLabel (a (π i)))) (r+1)]) := by
  intro χ pin hV
  rw [markedUVRead_symbol_eq_planeFourier D _ n a q
    (fun β => (markedUVOrderMeasures_pinned D w u r _ β).1)
    (fun β => (markedUVOrderMeasures_pinned D w u r _ β).2) hdegree hcharge hq hzero]
  congr 1
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  let β := fun i => planeColourOfLabel D (a (π i))
  let μ := markedUVOrders D w (n+1) hdegree.1 β (r+1)
  have : IsFiniteMeasure μ.variation :=
    markedUVOrders_isFiniteMeasure D w (n+1) ⟨hdegree.1,hdegree.2.1⟩ β r
  have : IsFiniteMeasure (u^(r+1) • μ).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hQ : jetQuasiMomentum (a ∘ π) (q ∘ π) = 0 := by
    unfold jetQuasiMomentum
    simpa only [Function.comp_apply] using
      (Equiv.sum_comp π (fun i => jetLabelSign (a i) • q i)).trans hzero
  have hLabel : packet7C3SeedLabelEquiv D (n+1)
      (fun i => referenceTorus_jetToLabel (a (π i))) = β :=
    seedLabelEquiv_jetToLabel_eq_planeColour D (a ∘ π)
  rw [hLabel, hV β,
    markedUVOrderMeasures_of_pos D w u r _ ⟨hdegree.1,hdegree.2.1⟩ β,
    ← VectorMeasure.map_smul, planeOrdinaryPhase_integral_reanchor D _ _ hQ]
  rw [mul_comm (u^(r+1)), ← smul_smul]
  exact integral_complex_smul_vectorMeasure (u^(r+1) • μ) _ _
    ((measurable_planeOrdinaryPhase D _ _).comp (measurable_fermionRestrict _ _))
    (fun x => norm_planeOrdinaryPhase_le D _ _ (fermionRestrict _ _ x))

end TiltedIsing.Impl.RG.Packet3
