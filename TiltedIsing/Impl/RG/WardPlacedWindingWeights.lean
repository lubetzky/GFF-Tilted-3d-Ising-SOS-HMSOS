-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardEndpointWindingReserve
public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.ReferencePlanarWindingReserve
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The retained test and the winding length of one placed history
are paid by the same enlarged exponent on incoming blocks and tree
displacements. The output wrap has the actual antiperiodic pin. -/
theorem wardPlaced_winding_weight_le
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (F : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : F.blackVertex = fun i => (pick (.inl i)).1)
    (hw : F.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories F.blackVertex F.whiteVertex)
    (root : Fin (r+1)) (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (T R κ a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ)
    (z : Fin (q+q+t) → ℝ × ℝ)
    (slots : ∀ i, Fin (F.words i).length → Fin (f i) ⊕ Fin (src i))
    (v : Fin (r+1) → ℝ × ℝ)
    (hWord : ∀ i k, z ((F.words i).get k) = y i (slots i k) + v i) :
    let placed := nativePositionHistoryPlacement F pick H root y x
    let out : (Fin t ⊕ Fin m) → ℝ × ℝ :=
      Sum.elim (fun l => placed (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
        (fun l => placed (keepSource l).1 (.inr (keepSource l).2))
    let len := (∑ i, Real.sqrt (R * Metric.diam (Set.range (fun k => z ((F.words i).get k))))) +
      ∑ h, Real.sqrt (R * ‖x h‖)
    referenceUV_torusSteinerWeight (R*T) κ (R • referenceUV_wrapReanchor T anchor out) *
      ENNReal.ofReal (Real.exp (a*len)) ≤
        (∏ i, referencePlanar_steinerWeight (κ+a/2) (R • y i)) *
          ∏ h, ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+a/2) (R • x h) 0) := by
  intro placed out len
  letI : Nonempty (Fin t ⊕ Fin m) := ⟨anchor⟩
  let lenI (i : Fin (r+1)) := Real.sqrt (R * Metric.diam (Set.range (fun k => z ((F.words i).get k))))
  let lenE (h : Fin H.1.val.toList.length) := Real.sqrt (R * ‖x h‖)
  let Win (b : ℝ) (i : Fin (r+1)) := referencePlanar_steinerWeight b (R • y i)
  let edge (b : ℝ) (h : Fin H.1.val.toList.length) := referenceUV_steinerEdgeWeight b (R • x h) 0
  have hGeo := nativePositionPlanarPlacement_geometry F pick hb hw H root keepSource anchor
    R κ hR hκ hSlots y x
  have hWrap : referenceUV_torusSteinerWeight (R*T) κ (R • referenceUV_wrapReanchor T anchor out) ≤
      (∏ i, Win κ i) * ∏ h, ENNReal.ofReal (edge κ h) :=
    (referencePlanar_scaledTorusSteinerWeight_wrap_le_planar T R κ hκ anchor out).trans hGeo.2
  have hIn (i : Fin (r+1)) : Win κ i * ENNReal.ofReal (Real.exp (a*lenI i)) ≤
      Win (κ+a/2) i := by
    letI : Nonempty (Fin (f i) ⊕ Fin (src i)) := hSlots i
    have he : (fun k => z ((F.words i).get k)) = fun k => y i (slots i k) + v i := funext (hWord i)
    simpa only [Win, lenI, he] using wardEndpoint_winding_weight_le (y i) (slots i) (v i) R κ a hR ha
  have hExp : ENNReal.ofReal (Real.exp (a*len)) =
      (∏ i, ENNReal.ofReal (Real.exp (a*lenI i))) *
        ENNReal.ofReal (Real.exp (a * ∑ h, lenE h)) := by
    change ENNReal.ofReal (Real.exp (a*((∑ i, lenI i) + ∑ h, lenE h))) = _
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _),
      Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  have hEdge (b : ℝ) (h : Fin H.1.val.toList.length) : 0 ≤ edge b h := by
    dsimp only [edge, referenceUV_steinerEdgeWeight]
    positivity
  have hEdges : ENNReal.ofReal (Real.exp (a * ∑ h, lenE h)) *
      (∏ h, ENNReal.ofReal (edge κ h)) = ∏ h, ENNReal.ofReal (edge (κ+a/2) h) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun h _ => hEdge κ h),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_prod_of_nonneg (fun h _ => hEdge (κ+a/2) h)]
    congr 1
    simpa only [zero_add, mul_zero, Real.exp_zero, one_mul, edge, lenE] using
      referencePlanar_winding_edgeWeight_absorb R κ a hR.le x 0
  refine (mul_le_mul' hWrap le_rfl).trans ?_
  rw [hExp]
  calc
    _ = ((∏ i, Win κ i) * ∏ i, ENNReal.ofReal (Real.exp (a*lenI i))) *
        (ENNReal.ofReal (Real.exp (a * ∑ h, lenE h)) * ∏ h, ENNReal.ofReal (edge κ h)) := by ac_rfl
    _ ≤ _ := by
      rw [hEdges, ← Finset.prod_mul_distrib]
      exact mul_le_mul' (Finset.prod_le_prod fun i _ => hIn i) le_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
