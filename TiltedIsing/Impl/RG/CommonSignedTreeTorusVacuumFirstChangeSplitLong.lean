-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeUnmarkedCofactor
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Rows
import all TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # Separate spatial reserves for the long torus and plane vacuum sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical InnerProductSpace

/-- Bounded torus shapes give a uniform lower bound on a quarter of the
actual shortest period. -/
theorem vacuumTreeSystole_quarter_ge
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H) :
    (T.scale : ℝ) / (24 * H) ≤ vacuumTreeSystole T / 4 := by
  obtain ⟨p,hp,h⟩ := (vacuumTreeSystole_spec T).1
  have hn : p.val ≠ 0 := fun hz => hp (Subtype.ext hz)
  have hl := torusFirstStep_systole_momentumNorm D hT p.val p.property hn
  change (T.scale : ℝ) / (6 * D.shapeConstant) ≤ momentumNorm (rgIntegerDisplacement p.val) at hl
  rw [← h] at hl
  have hN : (0 : ℝ) ≤ (T.scale : ℝ) := by positivity
  calc
    _ = ((T.scale : ℝ) / (6 * H)) / 4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_left hN (mul_pos (by norm_num) D.shapeConstant_pos)
        (mul_le_mul_of_nonneg_left hH (by norm_num))).trans hl) (by norm_num)

/-- The spatial reserve of the complete tree uses one term per endpoint
and one per selected line. The former uses the total length of its
internal connecting tree, so it is bounded by the sum over its edges. -/
@[expose] noncomputable def VacuumRegularAllocatedHistory.treeReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT) (s : ℝ) : ℝ :=
  (∑ v, Real.sqrt (s * vacuumInputConnectingLength
    ((vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint v))) +
      ∑ l : a.Line, Real.sqrt (s * a.selectedLength hT u l)

/-- The long-tree exponent follows from the path inequality on the
same lengths used in the split. -/
theorem VacuumRegularAllocatedHistory.longTree_sqrt_le
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT)
    {s H : ℝ} (hs : 0 ≤ s) (hH : D.shapeConstant ≤ H)
    (h : vacuumTreeSystole T / 4 ≤ a.treeLength hT u) :
    Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s) ≤ a.treeReserve hT u s := by
  let t : Fin (k+1) ⊕ a.Line → ℝ := Sum.elim
    (fun v => vacuumInputConnectingLength ((vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint v))
    (a.selectedLength hT u)
  have ht (i : Fin (k+1) ⊕ a.Line) : 0 ≤ t i := by
    rcases i with v | l
    · exact vacuumInputConnectingLength_nonneg _
    · exact momentumNorm_nonneg _
  have he : (∑ i, t i) = a.treeLength hT u := Fintype.sum_sum_type _
  have hr : (∑ i, Real.sqrt (s * t i)) = a.treeReserve hT u s := Fintype.sum_sum_type _
  have hb := finiteVolumeWinding_sqrt_length_le Finset.univ s t (fun _ => s)
    hs (fun i _ => ht i) (fun _ _ => le_rfl)
    ((T.scale : ℝ) / (24 * H)) (he ▸ (vacuumTreeSystole_quarter_ge D hT hH).trans h)
  have hH' : 0 < H := D.shapeConstant_pos.trans_le hH
  rw [hr] at hb
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 / (24 * H))]
  convert hb using 2 <;> ring

/-- The actual internal connecting length costs at most twice the
number of edges of its input pattern. Thus the internal part of the
long-tree reserve is available from the endpoint size weight. -/
theorem vacuumInputConnectingLength_le_size (P : TorusFirstTreesPlanarInput) :
    vacuumInputConnectingLength P ≤ 2 * (P.edges.card : ℝ) := by
  let G := vacuumInputConnectingTree P
  have hcard := (vacuumInputConnectingTree_spec P).2.card_edgeFinset
  have hcard' : G.edgeFinset.card ≤ P.support.card := by
    have hc : Fintype.card ↥(P.support : Set HexVertex) = P.support.card :=
      (Fintype.card_congr (Equiv.refl ↥P.support)).trans (Fintype.card_coe P.support)
    exact Nat.le_of_succ_le (hcard.trans hc).le
  have hsupport : P.support.card ≤ 2 * P.edges.card := by
    rcases P with P | e
    · rw [TorusFirstTreesPlanarInput.support, TorusFirstTreesPlanarInput.edges,
        rgPlanarPatternSupportFinset_card, rgPlanarPatternEdges_card]
    · simp only [TorusFirstTreesPlanarInput.support, TorusFirstTreesPlanarInput.edges,
        Finset.card_singleton, mul_one]
      exact (Finset.card_insert_le _ _).trans (by simp)
  have hlen : vacuumInputConnectingLength P ≤ (G.edgeFinset.card : ℝ) := by
    calc
      _ ≤ ∑ _e ∈ G.edgeFinset, (1 : ℝ) := by
        unfold vacuumInputConnectingLength
        apply Finset.sum_le_sum
        intro e he
        induction e using Sym2.inductionOn with
        | hf x y =>
          have hadj : honeycomb.Adj x.val y.val :=
            (vacuumInputConnectingTree_spec P).1 (SimpleGraph.mem_edgeFinset.mp he)
          have hnorm := regularCharts_step_norm_le_one hadj
          change momentumNorm (rgIntegerDisplacement (x.val.1 - y.val.1)) ≤ 1
          simpa [jetShellSite, Complex.norm_def, Complex.normSq_apply, rgIntegerDisplacement,
            momentumNorm, Int.cast_sub, pow_two] using hnorm
      _ = _ := by simp
  exact hlen.trans (by exact_mod_cast hcard'.trans hsupport)

/-- Charge the internal square-root length to an arbitrary positive
size reserve plus a fixed endpoint factor, uniformly below a scale cap. -/
theorem vacuumInputConnectingLength_exp_le_of_sizeReserve
    (P : TorusFirstTreesPlanarInput) {s sMax c η : ℝ}
    (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c) (hη : 0 < η) :
    Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength P)) ≤
      Real.exp (c^2 * sMax / (2*η)) * Real.exp (η * (P.edges.card : ℝ)) := by
  let n : ℝ := P.edges.card
  let x := Real.sqrt (s * vacuumInputConnectingLength P)
  have hx : x^2 = s * vacuumInputConnectingLength P :=
    Real.sq_sqrt (mul_nonneg hs (vacuumInputConnectingLength_nonneg P))
  have hlen : x^2 ≤ 2*s*n := by
    calc
      _ = s * vacuumInputConnectingLength P := hx
      _ ≤ s * (2*n) := mul_le_mul_of_nonneg_left (vacuumInputConnectingLength_le_size P) hs
      _ = _ := by ring
  change Real.exp (c*x) ≤ Real.exp (c^2 * sMax / (2*η)) * Real.exp (η*n)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  by_cases h : s = 0
  · simp only [x, h, zero_mul, Real.sqrt_zero, mul_zero]
    exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (hs.trans hMax)) (by positivity))
      (mul_nonneg hη.le (Nat.cast_nonneg _))
  · have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    have hh : 0 ≤ (η*x - c*s)^2 := sq_nonneg _
    have hb : η^2 * x^2 ≤ η^2 * (2*s*n) := mul_le_mul_of_nonneg_left hlen (sq_nonneg η)
    have hmul : (2*η*s) * (c*x) ≤ (2*η*s) * (c^2*s/(2*η) + η*n) := by
      have he : (2*η*s) * (c^2*s/(2*η) + η*n) = c^2*s^2 + η^2*(2*s*n) := by
        field_simp [hη.ne'] <;> ring
      rw [he]
      nlinarith only [hh,hb]
    refine (le_of_mul_le_mul_left hmul (by positivity)).trans ?_
    gcongr

/-- The complete reserve factors over endpoints and selected lines.
The internal connecting trees spend only the endpoint size reserve,
leaving the spatial line weights on the original selected edges. -/
theorem VacuumRegularAllocatedHistory.treeReserve_exp_le_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT)
    {s sMax c η : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c) (hη : 0 < η) :
    let P := (vacuumRegularLiftReference D T hT e a.1 a.2.1).endpoint
    Real.exp (c * a.treeReserve hT u s) ≤
      (∏ v, Real.exp (c^2 * sMax / (2*η)) * Real.exp (η * ((P v).edges.card : ℝ))) *
        ∏ l : a.Line, Real.exp (c * Real.sqrt (s * a.selectedLength hT u l)) := by
  intro P
  unfold VacuumRegularAllocatedHistory.treeReserve
  rw [mul_add, Real.exp_add]
  simp only [Finset.mul_sum, Real.exp_sum]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro v _
  exact vacuumInputConnectingLength_exp_le_of_sizeReserve (P v) hs hMax hc hη

/-- Apply the ordinary Gram bound to one contraction. The reserved
selected lines can be estimated independently of the residual block,
which keeps the full patch determinant. -/
theorem vacuumTreeRow_mul_patch_le_of_gram
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : ℕ} (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (hist : ContractionHistory q tree.toList.length) (hq : tree.toList.length ≤ q)
    {ne : ℕ} (amp : ℂ) (endpoint : Fin ne → ℂ) (C A : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ i j, A i j ≠ 0 → w i = w j)
    (U W : Fin q → H) (hGram : ∀ i j, (C * A) i j = ⟪U i,W j⟫_ℂ)
    {B : ℝ} (hB : ∀ i, (∑ j, ‖A i j‖^2) ≤ B) :
    ‖outerBBFProduct tree b w hist amp endpoint C‖ * ‖A.det‖ ≤
      ‖amp * (∏ v, endpoint v) * contractionCovarianceProduct C hist‖ *
        (((∏ i, max 1 ‖U i‖) * ∏ j, max 1 ‖W j‖) *
          Real.exp (((1+B)/2) * tree.toList.length)) := by
  unfold outerBBFProduct
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (outerResidualIntegral_mul_patchDet_le tree b w hist hq C A hA U W hGram hB) (norm_nonneg _)

private theorem vacuumLongTree_sum_norm_le {I : Type*} (f : I → ℂ) (R : I → ℝ)
    {b c : ℝ} (hc : 0 ≤ c) (hR : ∀ i, b ≤ R i)
    (hs : Summable (fun i => Real.exp (c * R i) * ‖f i‖)) :
    Summable (fun i => ‖f i‖) ∧
      (∑' i, ‖f i‖) ≤ Real.exp (-c*b) * (∑' i, Real.exp (c * R i) * ‖f i‖) := by
  let d := Real.exp (-c*b)
  have h := hs.mul_left d
  have hle (i : I) : ‖f i‖ ≤ d * (Real.exp (c * R i) * ‖f i‖) := by
    rw [← mul_assoc, show d = Real.exp (-c*b) from rfl, ← Real.exp_add]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left (hR i) hc])
  have hf := h.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact ⟨hf, (hf.tsum_le_tsum hle h).trans_eq tsum_mul_left⟩

section
variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
  {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
  (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
  (O : AdaptedInfraredCutoffData) (r : ℝ)
  {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E) (j : Fin 2)
  {s H c : ℝ}

/-- Absolute mass of the long torus sum at one cutoff, charged to its
own spatially reserved torus mass. -/
theorem physicalVacuumRegularLongTorus_sum_norm_le_of_reserve (hs : 0 ≤ s)
    (hH : D.shapeConstant ≤ H) (hc : 0 ≤ c) :
    let I := {a : VacuumRegularAllocatedHistory D T (k := k+1) e //
      vacuumTreeSystole T / 4 ≤ a.treeLength hT (a.shortestLift hT)}
    let f (a : I) := physicalVacuumRegularTorusTreeRow D β ξ hT G cut S O r e j a.val
    let mass (a : I) := Real.exp (c * a.val.treeReserve hT (a.val.shortestLift hT) s) * ‖f a‖
    (∑' a, ‖f a‖) ≤ Real.exp (-c * (Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s))) *
      ∑' a, mass a := by
  intro I f mass
  exact (vacuumLongTree_sum_norm_le f (fun a => a.val.treeReserve hT (a.val.shortestLift hT) s)
    hc (fun a => a.val.longTree_sqrt_le hT _ hs hH a.property) Summable.of_finite).2

/-- Absolute mass of the long plane sum at one cutoff, charged to its
own spatially reserved planar mass. -/
theorem physicalVacuumRegularLongPlane_sum_norm_le_of_reserve (hs : 0 ≤ s)
    (hH : D.shapeConstant ≤ H) (hc : 0 ≤ c) :
    let I := Σ a : VacuumRegularAllocatedHistory D T (k := k+1) e,
      {u : a.Lifts hT // vacuumTreeSystole T / 4 ≤ a.treeLength hT u}
    let f (i : I) := physicalVacuumRegularPlaneTreeRow D β ξ hT G cut S O e j i.1 i.2.val
    let mass (i : I) := Real.exp (c * i.1.treeReserve hT i.2.val s) * ‖f i‖
    Summable mass → Summable (fun i => ‖f i‖) ∧
      (∑' i, ‖f i‖) ≤ Real.exp (-c * (Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ) * s))) *
        ∑' i, mass i := by
  intro I f mass
  exact vacuumLongTree_sum_norm_le f (fun i => i.1.treeReserve hT i.2.val s)
    hc (fun i => i.1.longTree_sqrt_le hT _ hs hH i.2.property)

end

end TiltedIsing.Impl.RG.Packet3

