-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InitialPaths

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalAddresses
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Positive-shell paths of the three prescribed local addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4_embed_quartic (D : KernelChart) (k : ℕ) (q : ℂ) :
    D.embed k (jetFlowLocalDecode (0, 0, q)) = jetLocalQuartic D.p q := by
  apply JetKernel.ext_value
  funext n a x
  cases hD : D.loc <;>
    simp [KernelChart.embed, jetFlowLocalDecode, hD, JetKernel.add, JetKernel.localize,
      JetKernel.finSum, JetKernel.smul, jetLocalQuadratic, JetKernel.onsite]

/-- Every visited positive-shell history entry is an affine map of the
activity-scaled sup-norm coordinates. -/
theorem Item4Pencil.positiveHistory_differentiable {D : KernelChart}
    (P : Item4Pencil D) {Q : JetKernelTreeNormParameters} {J k : ℕ} (hk : k < J) :
    Differentiable ℂ (fun x : Item4EndpointCoordinates D.p Q J =>
      (P.history + (x.pencil P.activity P.relativeActivity P.ratio).history) (k + 1)) := by
  let E := Item4EndpointCoordinates D.p Q J
  let i : Fin J := ⟨k, hk⟩
  have hP : Differentiable ℂ (fun x : E => x.2.2.1.2) :=
    (differentiable_id (𝕜 := ℂ) (E := E)).snd.snd.fst.snd
  have hE : Differentiable ℂ (fun f : Fin J → JetFlowLocalVector × ℂ => f i) :=
    differentiable_apply i
  have hH : Differentiable ℂ (fun x : E => x.2.2.1.2 i) := hE.comp hP
  have h : Differentiable ℂ
      (fun x : E => P.history (k + 1) + (P.activity : ℂ) • x.2.2.1.2 i) :=
    (differentiable_const (c := P.history (k + 1))).fun_add
      ((differentiable_const (c := (P.activity : ℂ))).fun_smul hH)
  simpa only [Pi.add_apply, Item4Coordinates.history, dite_eq_left hk, i,
    Item4EndpointCoordinates.pencil, Pi.smul_apply] using h

/-- The independently prescribed covariance coordinate is a bounded
linear scalar path at every visited shell. -/
theorem Item4Pencil.covariance_differentiable {D : KernelChart}
    (P : Item4Pencil D) {Q : JetKernelTreeNormParameters} {J k : ℕ} (hk : k ≤ J) :
    Differentiable ℂ (fun x : Item4EndpointCoordinates D.p Q J =>
      (x.pencil P.activity P.relativeActivity P.ratio).1.covariance k) := by
  let E := Item4EndpointCoordinates D.p Q J
  let i : Fin (J + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hP : Differentiable ℂ (fun x : E => x.2.1) :=
    (differentiable_id (𝕜 := ℂ) (E := E)).snd.fst
  have hE : Differentiable ℂ (fun f : Fin (J + 1) → ℂ => f i) := differentiable_apply i
  have h : Differentiable ℂ (fun x : E => x.2.1 i) := hE.comp hP
  simpa only [PrimitivePencilCoordinates.covariance, dite_eq_left (Nat.lt_succ_of_le hk),
    Item4EndpointCoordinates.pencil, div_eq_mul_inv, i] using h.mul_const ((P.relativeActivity k : ℂ)⁻¹)

/-- Each local insertion in the old-unit input has a differentiable lift
before the contraction. The kinetic addresses stay separate and the
quartic is restored by the square of the incoming divisor. -/
theorem KernelChart.item4LocalPaths_of_history {D : KernelChart} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : JetKernelTreeNormParameters) (k : ℕ) (hs : Q.s = infraredScale D.shell (k + 1))
    (H : E → Hist (k + 1)) (S : Set E)
    (hH : DifferentiableOn ℂ (fun x => H x (Fin.last (k + 1))) S) :
    ∃ A B C : E → JetKernelFiniteInputSpace D.p Q,
      DifferentiableOn ℂ A S ∧ DifferentiableOn ℂ B S ∧ DifferentiableOn ℂ C S ∧
      ∀ x, (A x).val = D.oldLocal (H x) ∧
        (B x).val = (D.kin (k + 1) (KernelChart.z (H x))).smul (-1) ∧
        (C x).val = (jetLocalQuartic D.p (H x (Fin.last (k + 1))).1.2.2).normalize
          (1 + KernelChart.z (H x))⁻¹ := by
  obtain ⟨L, hL⟩ := D.item4Embed_exists_clm Q (k + 1) hs
  let a (x : E) := (H x (Fin.last (k + 1))).1
  let z (x : E) := KernelChart.z (H x)
  let u : JetFlowLocalVector := (0, D.unitJet, 0)
  let w : JetFlowLocalVector := (0, 0, 1)
  let quadratic (x : E) : JetFlowLocalVector := ((a x).1, (a x).2.1, 0)
  let q (x : E) := (1 + z x) ^ 2 * (a x).2.2
  let K (x : E) := L (z x • u)
  let A (x : E) := L (quadratic x) + K x
  let B (x : E) := (-1 : ℂ) • K x
  let C (x : E) := L (q x • w)
  have ha : DifferentiableOn ℂ a S := hH.fst
  have hz : DifferentiableOn ℂ z S := hH.snd
  have hl : DifferentiableOn ℂ quadratic S := ha.fst.prodMk (ha.snd.fst.prodMk (differentiableOn_const 0))
  have hq : DifferentiableOn ℂ q S :=
    ((differentiableOn_const (c := (1 : ℂ))).add hz).pow 2 |>.mul ha.snd.snd
  have hK : DifferentiableOn ℂ K S :=
    L.differentiable.comp_differentiableOn (hz.smul (differentiableOn_const u))
  have hKval (x : E) : (K x).val = D.kin (k + 1) (z x) := by
    dsimp only [K]
    rw [hL]
    simp [KernelChart.kin, jetFlowLocalDecode, u, Pi.smul_def, smul_eq_mul]
    rfl
  refine ⟨A, B, C, (L.differentiable.comp_differentiableOn hl).add hK,
    (differentiableOn_const (c := (-1 : ℂ))).smul hK,
    L.differentiable.comp_differentiableOn (hq.smul (differentiableOn_const w)), ?_⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · change (L (quadratic x)).val.add (K x).val = _
    rw [hL, hKval]
    rfl
  · change ((K x).val).smul (-1) = _
    rw [hKval]
  · change (L (q x • w)).val = _
    rw [hL, oldUnitQuartic_eq]
    have hw : q x • w = (0, 0, q x) := by
      simp [w, smul_eq_mul]
    rw [hw]
    exact item4_embed_quartic D (k + 1) (q x)

end TiltedIsing.Impl.RG.Packet3
