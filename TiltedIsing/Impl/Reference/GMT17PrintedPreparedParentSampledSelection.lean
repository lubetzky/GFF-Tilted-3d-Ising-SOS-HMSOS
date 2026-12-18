-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledRetained
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledField

/-! # Joint sampling at the selected printed parent -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- At a fixed ordered parent, every retained occurrence has its own
sampling index, with the complete sampled fast forest as the prefactor.
This is the charge-resolved selected summand of the printed anchored
parent, at either cell start. -/
theorem preparedParentSampledSelection_hasSum (D : InfraredShellData) {j s d : ℕ}
    (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (A : PlaneWickDatum (s + 1) d) (α : PlaneSlot A.degree → Fin 4)
    (F : PlaneSlot A.degree → PlaneField) (q : Probe (j + 1) (2 * (d + 1)))
    (b : Fin 2) (u : Position) :
    let t := preparedParentCellAnchorEquiv (b, u)
    let R := chartCellSamplingRadius D j
    let φ (i : Fin (2 * (d + 1))) := preparedParentCellPacket D (q.packet i) (q.color i)
    let y (i : Fin (2 * (d + 1))) (v : Leg) := preparedParentChargeCellSite (q.color i) (v.1 + t)
    let c (i : Fin (2 * (d + 1))) :=
      fermiPhase (chartFirstMajorana (infraredLabelFlavor (α (A.external i)))) t *
        (if preparedParentAnchorCharge b (α (A.external i)) = q.color i then 1 else 0)
    HasSum (fun a : Fin (2 * (d + 1)) → Fin 2 → ℤ =>
      preparedParentSampledFastWeight D h A α F *
        ∏ i, (F (A.external i)).sum (fun v w =>
          (w * chartMajoranaInverseEntry v.2 (α (A.external i))) *
            (c i * preparedParentCellSample R (y i v) (a i) *
              (φ i).value (⟨(a i 0 : ℝ), (a i 1 : ℝ)⟩ : ℂ))))
      (preparedParentChargeFastWeight A j (KernelChart.z h) α F *
        ∏ i, preparedParentRestoredCellFieldTest D q t i
          (preparedParentChargeComponent (α (A.external i)) (F (A.external i)))) := by
  intro t R φ y c
  rw [preparedParentChargeFastWeight_eq_sampled D hj h hz]
  exact (hasSum_sampledFactors _ _ (fun i =>
    preparedParentRetainedComponent_hasSum D j q i (α (A.external i)) (F (A.external i)) b u)).mul_left _

/-- One retained prepared field at the receiving shell's lattice site,
including the charge mask and the phase of the restored start. -/
@[expose] noncomputable def preparedParentSampledRetainedComponentValue (D : InfraredShellData)
    (j : ℕ) {l n : ℕ} (q : Probe l n) (i : Fin n) (α : Fin 4) (F : PlaneField)
    (b : Fin 2) (u : Position) (a : Fin 2 → ℤ) : ℂ :=
  let t := preparedParentCellAnchorEquiv (b, u)
  let c := fermiPhase (chartFirstMajorana (infraredLabelFlavor α)) t *
    (if preparedParentAnchorCharge b α = q.color i then 1 else 0)
  let φ := preparedParentCellPacket D (q.packet i) (q.color i)
  F.sum fun v w => (w * chartMajoranaInverseEntry v.2 α) *
    (c * preparedParentCellSample (chartCellSamplingRadius D j)
      (preparedParentChargeCellSite (q.color i) (v.1 + t)) a *
      φ.value ⟨(a 0 : ℝ), (a 1 : ℝ)⟩)

/-- Sum the retained lattice variables at the whole fast part of the
actual tested parent. All finite selections, original child words,
colour assignments and the insertion factorial are kept in this sum.
The uncontracted unary word is accounted for by the other summand of
`preparedParent_chargeSignedForestAnchor_eq_cell`. -/
theorem preparedParentSampledFastAnchor_hasSum (D : InfraredShellData) {j s d : ℕ}
    (hj : 1 ≤ j) (h : Hist j) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hr : KernelChart.z h = (z : ℂ)) (P : Fin (s + 1) → TreeWords)
    (q : Probe (j + 1) (2 * (d + 1))) (b : Fin 2) (u : Position) :
    let t := preparedParentCellAnchorEquiv (b, u)
    let M (v : ∀ i, Fin (P i).length) := fun i => (P i).get (v i)
    let degree (v : ∀ i, Fin (P i).length) := fun i => (M v i).1
    let field (v : ∀ i, Fin (P i).length) (l : PlaneSlot (degree v)) := (M v l.1).2.field l.2
    HasSum (fun a : Fin (2 * (d + 1)) → Fin 2 → ℤ =>
      ((s + 1).factorial : ℂ)⁻¹ * ∑ v : ∀ i, Fin (P i).length,
        (∏ i, (M v i).2.weight) * ∑ α : PlaneSlot (degree v) → Fin 4,
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree v),
            preparedParentSampledFastWeight D h ⟨degree v, e, fun _ => (0, 0)⟩ α (field v) *
              ∏ i, preparedParentSampledRetainedComponentValue D j q i (α (e i)) (field v (e i))
                b u (a i))
      ((∑ γ : Fin (2 * (d + 1)) → Fin 4,
        preparedParentSignedForestAnchor j z P (preparedParentChargeProbe q γ) t) -
        (if s = 0 then
          (P 0).read fun v => if e : v.1 = d then
            (Matrix.of fun i l => preparedParentRestoredCellFieldTest D q t l ((e ▸ v.2) i)).det
            else 0
          else 0)) := by
  classical
  intro t M degree field
  have hh : ‖KernelChart.z h‖ < 1 := hr ▸ hz
  rw [preparedParent_chargeSignedForestAnchor_eq_cell D (Nat.succ_pos j), add_sub_cancel_left]
  have hsum (v : ∀ i, Fin (P i).length) (α : PlaneSlot (degree v) → Fin 4)
      (e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree v)) :=
    preparedParentSampledSelection_hasSum D hj h hh ⟨degree v, e, fun _ => (0, 0)⟩ α
      (field v) q b u
  simp only [hr] at hsum
  exact ((hasSum_sum (s := Finset.univ) fun v _ =>
    (hasSum_sum (s := Finset.univ) fun α _ =>
      hasSum_sum (s := Finset.univ) fun e _ => hsum v α e).mul_left
        (∏ i, (M v i).2.weight)).mul_left ((s + 1).factorial : ℂ)⁻¹)

end TiltedIsing.Impl.Reference.GMT17Printed
