-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairJoint
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairTopSupport
import TiltedIsing.Impl.RG.JetKernelOneStepWickUnpin
import Mathlib.Tactic

/-! # Absolute summability after adding the final packet to a bare contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- One summable retained packet pays for the common translation of
an input with finite support at that pinned slot. The remaining packets
and any uniformly bounded weight stay in the joint test. -/
theorem printedPrepared_jointPacket_summable_of_fixedSlot {L n : ℕ} {R : ℝ}
    (K : JetKernel chartCellFermi) (slot : Fin (n + 2) → Fin L)
    (hK : {v : Fin L → JetLeg × Position |
      (v (slot 0)).2 = 0 ∧ K.value L (fun j => (v j).1) (fun j => (v j).2) ≠ 0}.Finite)
    (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (G : (Fin L → JetLeg × Position) → ℂ)
    (c : ℝ) (hc : 0 ≤ c) (hG : ∀ v, ‖G v‖ ≤ c) :
    Summable (fun v : Fin L → JetLeg × Position =>
      ‖K.value L (fun j => (v j).1) (fun j => (v j).2) * G v *
        ∏ i, φ.jetValue i (v (slot i)).1 (v (slot i)).2‖) := by
  let X := Fin L → JetLeg × Position
  let j₀ := slot 0
  let F (v : X) := K.value L (fun j => (v j).1) (fun j => (v j).2)
  have htrans (v : X) (t : Position) :
      ‖F (fun j => ((v j).1, (v j).2 + t))‖ = ‖F v‖ := by
    unfold F
    rw [K.translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  have hpin : Summable (fun v : {v : X // (v j₀).2 = 0} => ‖F v.val‖) := by
    have hs : (Function.support (fun v : {v : X // (v j₀).2 = 0} => ‖F v.val‖)).Finite := by
      refine (hK.preimage Subtype.val_injective.injOn).subset ?_
      exact fun v hv => ⟨v.property, norm_ne_zero_iff.mp hv⟩
    exact summable_of_ne_finset_zero (s := hs.toFinset) (fun v hv => by
      by_contra hh
      exact hv (hs.mem_toFinset.mpr hh))
  let M (x : Position) := ∑ l : JetLeg, ‖φ.jetValue 0 l x‖
  have hM : Summable M := summable_sum fun l _ => hφ l
  have hM₀ (x : Position) : 0 ≤ M x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMle (l : JetLeg) (x : Position) : ‖φ.jetValue 0 l x‖ ≤ M x :=
    Finset.single_le_sum (f := fun l => ‖φ.jetValue 0 l x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  let mass (i : Fin (n + 1)) (l : JetLeg) :=
    ∫ q, ‖((φ i.succ l.1).jet l.2).density q‖ ∂((φ i.succ l.1).jet l.2).spectralMeasure
  let C (i : Fin (n + 1)) := ∑ l : JetLeg, mass i l
  let T (v : X) :=
    ∏ i : Fin (n + 1), φ.jetValue i.succ (v (slot i.succ)).1 (v (slot i.succ)).2
  have hm (i : Fin (n + 1)) (l : JetLeg) : 0 ≤ mass i l :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hC (i : Fin (n + 1)) : 0 ≤ C i := Finset.sum_nonneg fun l _ => hm i l
  have hCprod : 0 ≤ ∏ i, C i := Finset.prod_nonneg fun i _ => hC i
  have hT (v : X) : ‖G v * T v‖ ≤ c * ∏ i, C i := by
    rw [norm_mul]
    refine mul_le_mul (hG v) ?_ (norm_nonneg _) hc
    rw [show T v = _ from rfl, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    exact (JetLowFunction.norm_value_le _ _).trans
      (Finset.single_le_sum (f := mass i) (fun l _ => hm i l) (Finset.mem_univ _))
  have h := jetWick_full_summable_of_pinned j₀ F htrans hpin (φ.jetValue 0) M hM hM₀ hMle
    (fun v => G v * T v) (c * ∏ i, C i) (mul_nonneg hc hCprod) hT
  refine h.congr fun v => ?_
  rw [Fin.prod_univ_succ]
  change ‖F v * φ.jetValue 0 (v j₀).1 (v j₀).2 * (G v * T v)‖ =
    ‖F v * G v * (φ.jetValue 0 (v j₀).1 (v j₀).2 * T v)‖
  congr 1
  ring

/-- For a bare contour, the pinned support required by the packet
estimate holds for any slot of the original word. -/
theorem printedPreparedBare_jointPacket_summable_of_bound {L n : ℕ} {R : ℝ}
    (a : ℝ) (e : BareEndpoint) (hVal : L = 2 * (e.degree + 1))
    (slot : Fin (n + 2) → Fin L) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (G : (Fin L → JetLeg × Position) → ℂ)
    (c : ℝ) (hc : 0 ≤ c) (hG : ∀ v, ‖G v‖ ≤ c) :
    let K := printedPreparedBareTerm a e
    Summable (fun v : Fin L → JetLeg × Position =>
      ‖K.value L (fun j => (v j).1) (fun j => (v j).2) * G v *
        ∏ i, φ.jetValue i (v (slot i)).1 (v (slot i)).2‖) :=
  printedPrepared_jointPacket_summable_of_fixedSlot (printedPreparedBareTerm a e) slot
    (printedPreparedBareTerm_finite_fixedSlot_at a e L hVal (slot 0) 0) φ hφ G c hc hG

end TiltedIsing.Impl.Reference.GMT17Printed
