-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalTuplePrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVRootedTupleHistory
import Mathlib.Tactic

/-! # Principal histories summed over all positive degrees and connected orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The principal BBF mass with one marked outgoing slot is summable under the
selected-line and primitive patch budgets. Each positive degree uses its own
degree weight, while the sum retains the connected-order factorial. -/
theorem uvPrincipalTuple_rootedMass_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    {E : Finset CoefficientRgEdge} (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M t α v : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (ht : 0 ≤ t) (hv : 0 < v)
    (δ L : ℝ≥0∞) (extra : TorusFirstTreesInput T J[T,E] → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (keep : ∀ (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]),
      UVNativeTupleHistory P → Prop)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0)
    (hpatch : ∀ k P h, keep k P h → uvPrincipalAllocatedPatchPrice C chart w G.twist η M
      (h.assign (n := 1) (fun _ => 0))) :
    let K := 4 * Real.exp 4
    let activity p := extra p * ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p)
    let A (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp ((t*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        activity p
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)
    (∀ x, (∑' y, line x y) ≤ L) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) := {h : UVNativeTupleHistory P // 0 < h.degree}
    let bb k P (h : UVNativeTupleHistory (k := k) P) := if keep k P h then
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
        (h.assign (n := 1) (fun _ => 0)) Fin.elim0 else 0
    ∀ slot : ∀ k P, (h : H k P) → Fin h.val.degree,
      (∑' k, ∑' P, ∑' h : H k P, ((∏ i, extra (P i)) *
        (ENNReal.ofReal (t^h.val.degree) * ENNReal.ofReal (h.val.selectedReserve α)) * ‖bb k P h.val‖ₑ) *
          leg (h.val.emitter (slot k P h)).2) ≤
        (δ / (1-4*(L*δ/ENNReal.ofReal v))) * ∑' x, leg x := by
  intro K activity A line hline hactivity H bb slot
  let row k P (h : UVNativeTupleHistory P) :=
    ((k+1).factorial : ℝ≥0∞) * (∏ i, extra (P i)) *
      ENNReal.ofReal (h.selectedReserve α) * ‖bb k P h‖ₑ
  have hK : 1 ≤ K := by dsimp only [K]; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
  have hbound k P (h : UVNativeTupleHistory P) : row k P h ≤
      h.selectedMass α C * (ENNReal.ofReal (K^(h.degree/2 + k)) * ∏ i, activity (P i)) := by
    by_cases hk : keep k P h
    · have hp := uvPrincipalTuple_historyPrice_le_of_patchPrice (α := α)
        Q hT cut w d hd hangle hcut G C chart hη hM h hdet (hpatch k P h hk)
      simp only [row, bb, ite_eq_left hk, activity, Finset.prod_mul_distrib]
      calc
        _ = (∏ i, extra (P i)) * (((k+1).factorial : ℝ≥0∞) *
            (ENNReal.ofReal (h.selectedReserve α) *
              ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
                (h.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ)) := by ac_rfl
        _ ≤ _ := (mul_le_mul' le_rfl hp).trans_eq (by dsimp only [K]; ac_rfl)
    · simp only [row, bb, ite_eq_right hk, enorm_zero, mul_zero, zero_le]
  let mass k P (h : H k P) := ENNReal.ofReal (t^h.val.degree) * row k P h.val
  have hMass k P : (∑' h : H k P, mass k P h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport A line P := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun h : UVNativeTupleHistory P => ENNReal.ofReal (t^h.degree) * row k P h)).trans ?_
    rw [tsum_fintype]
    simpa only [A, line] using UVNativeTupleHistory.mass_sum_le_of_historyBounds
      α C (row k P) activity ht hK (hbound k P)
  have hsum := uvRootedTupleHistory_mass_le_of_supportTrees torusFirstTreesInputSupport A line
    (fun x y => by dsimp only [line, vacuumTorusSelectedSupportLine]; rw [add_comm])
    H mass (fun k P h => (h.val.emitter (slot k P h)).1)
    (fun k P h => (h.val.emitter (slot k P h)).2)
    (fun _ _ h => h.val.emitter_mem _) hMass leg hv L δ hline (by
      intro x
      convert hactivity x using 1
      apply tsum_congr
      intro p
      by_cases hp : x ∈ torusFirstTreesInputSupport p
      · simp only [ite_eq_left hp]
      · simp only [ite_eq_right hp])
  refine le_trans ?_ hsum
  apply ENNReal.tsum_le_tsum
  intro k
  have hfac : ((k+1).factorial : ℝ≥0∞) ≠ 0 := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl hfac) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro P
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro h
  dsimp only [mass, row]
  exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Packet3
