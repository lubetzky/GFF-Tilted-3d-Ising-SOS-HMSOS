-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSpan
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVTupleMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusRooted
import TiltedIsing.Impl.RG.BulkFirstStepMarkedActivityScaling
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin

/-! # Endpoint-size reserve in the rooted UV order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => (Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E)

/-- Charge each endpoint size in the rooted sum for one allocated source word.
The same charge appears in the tuple mass and in the incident activity. -/
theorem physicalT3_uvSourcedChartRootedOrder_sizeMass_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M a t κ s σ : ℝ} (hη : 0 < η) (ha : 0 < a) (ha₁ : a ≤ 1) (ht : 0 ≤ t)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y tag p ≠ 0 →
      ‖((chart p tag).patchMatrix cut.cutoff.weights y).det‖ ≠ 0)
    (Gline δ : ℝ≥0∞) {v : ℝ} (hv : 0 < v) :
    let U := {p : Fin (k+1) → TorusFirstTreesInput T J[T,E] // VacuumTorusAllocationIncident e owner p}
    let K := 4 * Real.exp 4
    let α := κ * Real.sqrt s
    let base (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
        (fun _ : Fin 1 => p) 0).length : ℝ))) *
        ENNReal.ofReal ((if p.isRight then a else 1) * uvUnaryTorusPatchActivity Q hT cut.cutoff.weights y η M chart p)
    let reserve (p : TorusFirstTreesInput T J[T,E]) :=
      Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport p).card +
        σ * vacuumTorusInputSize p)
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)
    (∀ p : U, ∀ h : UVNativeTupleHistory p.val, uvPrincipalAllocatedPatchPrice (E := E) C
      chart cut.cutoff.weights y η M (h.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, line x y) ≤ Gline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (reserve p) * base p) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    4 * (Gline * δ / ENNReal.ofReal v) ≤ 1/4 →
    let src j := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val)).1.val.1
    let emit (p : U) (h : UVNativeTupleHistory p.val) i := torusFirstStepModeQuotientEquiv T (h.emitter i).2.1
    let spatial (p : U) (h : UVNativeTupleHistory p.val) :=
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src (emit p h))) +
        σ * ∑ i, vacuumTorusInputSize (p.val i))
    let row (p : U) (h : UVNativeTupleHistory p.val) :=
      ((t^h.degree * (spatial p h * a^(m+1)) : ℝ) : ℂ) *
        physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C e (h.assign (n := 1) (fun _ => 0)) owner
    (∑' i : Σ p : U, UVNativeTupleHistory p.val, ENNReal.ofReal ‖row i.1 i.2‖) ≤
      δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) := by
  intro U K α base reserve line hpatch hline hactivity hbranch src emit spatial row
  have hsym (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : line x y = line y x := by
    dsimp only [line, vacuumTorusSelectedSupportLine]
    rw [add_comm]
  refine (physicalFieldSplit_torusAllocated_mass_le_of_tupleBounds T e owner
    (fun p => ENNReal.ofReal (reserve p) * base p) line hsym hv Gline δ hline hactivity hbranch
    1 (fun p : U => UVNativeTupleHistory p.val) row ?_).trans_eq (mul_one _)
  intro p
  rw [tsum_fintype, mul_one, firstBulkPatternTupleWeight_mul]
  let R := ∏ i, reserve (p.val i)
  have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => Real.exp_nonneg _
  have hreserve (h : UVNativeTupleHistory p.val) : spatial p h ≤ R * h.selectedReserve α := by
    dsimp only [spatial, R]
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum]
    have hd := (h.sourcedDiameterWeight_le e owner p.property hκ hs).trans
      (mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
          (fun i _ => physicalT3_uvPrimitiveDiameterWeight_le_card (p.val i) hκ hs))
        (h.selectedReserve_nonneg α))
    refine (mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)).trans_eq ?_
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.exp_add]
  let b (h : UVNativeTupleHistory p.val) :=
    physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C e (h.assign (n := 1) (fun _ => 0)) owner
  let mass (h : UVNativeTupleHistory p.val) := h.selectedReserve α * (a^(m+1) * ‖b h‖)
  have hterm (h : UVNativeTupleHistory p.val) :
      ENNReal.ofReal ‖row p h‖ ≤
        ENNReal.ofReal R * (ENNReal.ofReal (t^h.degree) * ENNReal.ofReal (mass h)) := by
    have hz : 0 ≤ spatial p h := Real.exp_nonneg _
    have hm : 0 ≤ mass h := mul_nonneg (h.selectedReserve_nonneg α)
      (mul_nonneg (pow_nonneg ha.le _) (norm_nonneg _))
    rw [← ENNReal.ofReal_mul (pow_nonneg ht _), ← ENNReal.ofReal_mul hR]
    apply ENNReal.ofReal_le_ofReal
    rw [show ‖row p h‖ = _ from norm_mul _ _, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht _) (mul_nonneg hz (pow_nonneg ha.le _)))]
    calc
      _ = (t^h.degree * (a^(m+1) * ‖b h‖)) * spatial p h := by dsimp only [b]; ring
      _ ≤ (t^h.degree * (a^(m+1) * ‖b h‖)) * (R * h.selectedReserve α) :=
        mul_le_mul_of_nonneg_left (hreserve h) (by positivity)
      _ = _ := by dsimp only [mass]; ring
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  change _ ≤ (ENNReal.ofReal R * firstTreePatternTupleWeight torusFirstTreesInputSupport base line p.val) /
    ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞)
  rw [mul_div_assoc, mul_div_assoc]
  calc
    _ ≤ ∑ h : UVNativeTupleHistory p.val,
        ENNReal.ofReal R * (ENNReal.ofReal (t^h.degree) * ENNReal.ofReal (mass h)) :=
      Finset.sum_le_sum fun h _ => hterm h
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact physicalT3_uvSourcedTuple_mass_le_of_patchPrices Q hT cut y C e owner p.val chart
        hη ha ha₁ ht hdet (hpatch p) (α := α)

end TiltedIsing.Impl.RG.Packet3
