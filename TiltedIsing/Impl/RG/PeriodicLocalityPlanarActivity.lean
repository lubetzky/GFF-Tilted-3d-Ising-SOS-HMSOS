-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarEnergy
public import TiltedIsing.Impl.Lozenge.GeometryMixedFiberProduct

/-! # Actual activity agreement on an embedded support

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the state correspondence preserves the full Boltzmann
weight and both HMSOS tests. No cardinality-only activity is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- An embedded planar support and its quotient image have the same
actual constrained defect activity. This is the activity ingredient of
periodic locality, conditional only on the support chart to be constructed
from the source's diameter bound. -/
theorem quotientHmsosDefectActivity_eq_planar_of_embeddedChart
    (β : ℝ) (Q : FiniteTransverseQuotient) (φ : PlanarFootprintReference)
    (hperiod : ∀ x : Square, ∀ p : Q.periods,
      TiltedIsing.columnHeight φ.spin (x+p.val) =
        TiltedIsing.columnHeight φ.spin x + Q.heightOffset p)
    (S : Finset Square) (hS : EmbeddedSupportChart Q S) :
    quotientHmsosDefectActivity β Q ⟨TiltedIsing.columnHeight φ.spin, hperiod⟩
      ((QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) =
        hmsosDefectActivity φ β S := by
  let h : QuotientPeriodicHeight Q := ⟨TiltedIsing.columnHeight φ.spin, hperiod⟩
  let D := (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)
  let X := {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D}
  let p : X → Prop := fun s => HMSOSLocalMonotonicity s.val.val
  let E := quotientPlanarHmsosFiberEquiv Q h S hS φ.height_localMonotonicity
  let regroup : {σ : Cube → Bool // IsAdmissiblePreimage σ h.val ∧
      PlaneDiffSupport σ h.val = (S : Set Square) ∧ HMSOSLocalMonotonicity σ} ≃
      HMSOSDefects φ S :=
    { toFun := fun σ => ⟨σ.val, ⟨σ.property.1, σ.property.2.1⟩, σ.property.2.2⟩
      invFun := fun σ => ⟨σ.val, σ.property.1.1, σ.property.1.2, σ.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : {s : X // p s} ≃ HMSOSDefects φ S :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun s : QuotientOneStepFiber Q h => quotientFiberDefectSupport Q h s = D)
      (fun s => HMSOSLocalMonotonicity s.val)).trans (E.trans regroup)
  have henergy (s : {s : X // p s}) :
      quotientFiberExcess Q h s.val.val = preimageExcessOn (e s).val S := by
    exact quotientPlanarFiberEquiv_excess Q h S hS s.val
  have hrestrict : (∑' s : X, if p s then
      ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h s.val) else 0) =
      ∑' s : {s : X // p s}, ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h s.val.val) := by
    exact (tsum_subtype (p : Set X)
      (fun s : X => ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h s.val))).symm
  change (∑' s : X, if p s then
    ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h s.val) else 0) = _
  rw [hrestrict, hmsosDefectActivity_eq_tsum_configurations]
  calc
    _ = ∑' s : {s : X // p s}, defectBoltzmannWeight β (preimageExcessOn (e s).val S) := by
      apply tsum_congr
      intro s
      unfold quotientFiberBoltzmannWeight defectBoltzmannWeight
      rw [henergy s]
    _ = _ := e.tsum_eq (fun σ => defectBoltzmannWeight β (preimageExcessOn σ.val S))

end
end TiltedIsing.Impl.RG

