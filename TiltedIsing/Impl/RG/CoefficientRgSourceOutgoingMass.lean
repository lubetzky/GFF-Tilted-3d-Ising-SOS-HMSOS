-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingCoordinates
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import all TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerPinnedRows
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerWeight
import Mathlib.Tactic

/-! # Absolute spatial summation for a single outgoing marked channel -/

public section

namespace TiltedIsing.Impl.RG

/-- Sum one selected Wick history with its outgoing field pinned and all
labelled source offsets free. The full outgoing diameter is paid by the
child diameters and the selected tree lines. Every nonroot pivot is
summed, so its dimensionless cost is the integrated shell row `Cint * s`.
The statement works also for the contracted one-input term. -/
theorem jetKernelOneStep_outgoingAllocation_sum_le_of_childMasses
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds g κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : ℤ × ℤ),
      ‖K i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K i α x v‖)
    (N : Fin (r + 1) → ℝ) :
    let P (i : Fin (r + 1)) :=
      {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}
    let O (i : Fin (r + 1)) := {j : Fin m // owner j = i} → ℤ × ℤ
    let W (i : Fin (r + 1)) (v : P i × O i) :=
      let X := Set.range (fun j => rgIntegerDisplacement (v.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (v.2 j))
      ‖K i (fun j => (v.1.val j).1) (fun j => (v.1.val j).2)
        (fun j => (selectedPatchFourierCoord (v.2 j), typ j.val))‖ *
          Real.exp (κ * Real.sqrt (s * Metric.diam X))
    (∀ i, Summable (W i) ∧ ∑' v, W i v ≤ N i) →
    let Z := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (z ((a.words root).get (pivot root))).2 = 0} × (Fin m → ℤ × ℤ)
    let row (v : Z) :=
      let C := jetKernelOneStepCovariance g.value (fun j => v.1.val (Fin.castAdd n j))
      let X := Set.range (fun j => rgIntegerDisplacement (v.1.val (sourceRetainedBlock q n j)).2) ∪
        Set.range (fun j => rgIntegerDisplacement (v.2 j))
      (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
        ‖jetKernelOneStepInputProduct a
          (fun i α x => K i α x (fun j => (selectedPatchFourierCoord (v.2 j.val), typ j.val))) v.1.val *
          renormalizedVertexBBFChannel a C h.1.val h.2.val‖
    Summable row ∧ (∑' v, row v) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s) * ∏ i, N i := by
  classical
  intro P O W hW Z row
  let U := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot ×
    (Fin m → ℤ × ℤ)
  let T := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
  let E : Z ≃ U × T := jetKernelOneStep_outgoingAllocationEquiv a root pivot owner
  let offsets : (Fin m → ℤ × ℤ) ≃ ((i : Fin (r + 1)) → O i) :=
    Equiv.piCongrFiberwise (f := owner) (fun _ => Equiv.refl _)
  let J : U ≃ ((i : Fin (r + 1)) → P i × O i) :=
    { toFun := fun v i => (v.1 i, offsets v.2 i)
      invFun := fun v => (fun i => (v i).1, offsets.symm (fun i => (v i).2))
      left_inv := fun v => Prod.ext rfl (offsets.symm_apply_apply v.2)
      right_inv := fun v => funext fun i =>
        Prod.ext rfl (congrFun (offsets.apply_symm_apply (fun j => (v j).2)) i) }
  let B (v : U) := ∏ i, W i (J v i)
  let M := ∏ i, N i
  have hB₀ (v : U) : 0 ≤ B v :=
    Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hB : Summable B ∧ (∑' v, B v) ≤ M := by
    have hh := jetKernelOneStep_fintype_product_rows W N
      (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      (fun i => (hW i).1) (fun i => (hW i).2)
    let P₀ (v : (i : Fin (r + 1)) → P i × O i) := ∏ i, W i (v i)
    have hP : Summable P₀ := hh.1
    have hPM : ∑' v, P₀ v ≤ M := hh.2
    change Summable (P₀ ∘ J) ∧ ∑' v, P₀ (J v) ≤ M
    rw [J.tsum_eq P₀]
    exact ⟨J.summable_iff.mpr hP, hPM⟩
  let z (v : U) (x : T) := (E.symm (v, x)).1.val
  let C (v : U) (x : T) := jetKernelOneStepCovariance g.value (fun j => z v x (Fin.castAdd n j))
  let D (v : U) (x : T) := ‖contractionCovarianceProduct (C v x) h.2.val‖ *
    jetKernelOneStepHistoryLineWeight a κ s h (z v x)
  let A := (Cgram * s) ^ (q - h.1.val.toList.length)
  let I := ∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s
  have hI : 0 ≤ I := by dsimp only [I]; positivity [G.int_pos, G.scale_pos]
  have hA : 0 ≤ A := by dsimp only [A]; positivity [G.gram_pos, G.scale_pos]
  have hD (v : U) : Summable (D v) ∧ (∑' x, D v x) ≤ I := by
    let pins : Finset {i : Fin (r + 1) // i ≠ root} := ∅
    let T' := {x : Fin (r + 1) → ℤ × ℤ // x root = 0 ∧ ∀ i : pins, x i.val.val = 0}
    let e : T ≃ T' :=
      { toFun := fun x => ⟨x.val, x.property, fun i => (Finset.notMem_empty i.val i.property).elim⟩
        invFun := fun x => ⟨x.val, x.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    obtain ⟨hS, hM⟩ := jetKernelOneStep_pinnedCovarianceProduct_sum_le_of_shellBounds
      g a κ s Cint Cpoint G.scale_pos G.line G.point root pivot h v.1 pins (fun _ => 0)
    change Summable (D v ∘ e.symm) at hS
    change (∑' x : T', D v (e.symm x)) ≤ (∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {u : Fin (r + 1) // u ≠ root} // i ∉ pins}, Cint * s at hM
    refine ⟨e.symm.summable_iff.mp hS, ?_⟩
    rw [← e.symm.tsum_eq]
    dsimp only [I]
    simpa [pins] using hM
  let f (vx : U × T) := row (E.symm vx)
  have hf₀ (vx : U × T) : 0 ≤ f vx := by
    dsimp only [f, row]
    positivity
  have hdom (v : U) (x : T) : f (v, x) ≤ A * B v * D v x := by
    let t (i : Fin (r + 1)) := rgIntegerDisplacement (x.val i)
    let Y (i : Fin (r + 1)) :=
      Set.range (fun j => rgIntegerDisplacement ((v.1 i).val j).2) ∪
        Set.range (fun j : {j : Fin m // owner j = i} => rgIntegerDisplacement (v.2 j.val))
    let Y' (i : Fin (r + 1)) := (fun b => b + t i) '' Y i
    let X := Set.range (fun j => rgIntegerDisplacement (z v x (sourceRetainedBlock q n j)).2) ∪
      Set.range (fun j => rgIntegerDisplacement ((E.symm (v, x)).2 j))
    have hadd (a b : ℤ × ℤ) :
        rgIntegerDisplacement (a + b) = rgIntegerDisplacement a + rgIntegerDisplacement b := by
      ext <;> simp [rgIntegerDisplacement, Int.cast_add]
    have hz (j : Fin (q + q + n)) : z v x j =
        ((jetKernelOneStepRelativeOccurrence a pivot v.1 j).1,
          (jetKernelOneStepRelativeOccurrence a pivot v.1 j).2 + x.val (a.owner j)) :=
      jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot v.1 x j
    have hfld (j : Fin (q + q + n)) : rgIntegerDisplacement (z v x j).2 ∈ Y' (a.owner j) := by
      refine ⟨_, Or.inl ⟨a.wordSlot j, rfl⟩, ?_⟩
      rw [hz, hadd]
      rfl
    have hsub : X ⊆ ⋃ i, Y' i := by
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact Set.mem_iUnion.mpr ⟨_, hfld _⟩
      · refine Set.mem_iUnion.mpr ⟨owner j, _, Or.inr ⟨⟨j, rfl⟩, rfl⟩, ?_⟩
        exact (hadd (v.2 j) (x.val (owner j))).symm
    have hfinite (i : Fin (r + 1)) : (Y' i).Finite :=
      ((Set.finite_range _).union (Set.finite_range _)).image _
    have hdiam := Metric.diam_mono hsub (Set.finite_iUnion hfinite).isBounded
    have hω := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam G.scale_pos.le)) G.kappa_nonneg)).trans
      (jetKernelOneStep_childUnionWeight_le_of_childMarks a h root (fun j => (z v x j).2)
        Y' hfld κ s G.kappa_nonneg G.scale_pos.le)
    have hdiam' (i : Fin (r + 1)) : Metric.diam (Y' i) = Metric.diam (Y i) :=
      (isometry_add_right (t i)).diam_image _
    simp_rw [hdiam'] at hω
    let L := ∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (Y i)))
    let U₀ := ∏ i, ‖K i (fun j => ((v.1 i).val j).1) (fun j => ((v.1 i).val j).2)
      (fun j => (selectedPatchFourierCoord (v.2 j.val), typ j.val))‖
    let S := ∏ k : Fin h.1.val.toList.length,
      jetKernelOneStepLineWeight κ s
        ((z v x (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
          (z v x (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2)
    let P₀ := ‖contractionCovarianceProduct (C v x) h.2.val‖
    let H := ‖renormalizedVertexBBFChannel a (C v x) h.1.val h.2.val‖
    have hprod : B v = U₀ * L := Finset.prod_mul_distrib
    have hU : 0 ≤ U₀ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hg : H ≤ P₀ * A := sourceMerger_bbfChannel_norm_le G a h (z v x)
    change Real.exp (κ * Real.sqrt (s * Metric.diam X)) ≤ L * S at hω
    calc
      f (v, x) = (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) * (U₀ * H) := by
        dsimp only [f, row, X, z, H, C, U₀]
        rw [norm_mul, jetKernelOneStep_outgoingAllocation_inputProduct_norm a root pivot owner typ K hK]
      _ ≤ (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) * (U₀ * (P₀ * A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hU) (by positivity)
      _ = Real.exp (κ * Real.sqrt (s * Metric.diam X)) * ((s ^ 2) ^ r * U₀ * P₀ * A) := by ring
      _ ≤ (L * S) * ((s ^ 2) ^ r * U₀ * P₀ * A) :=
        mul_le_mul_of_nonneg_right hω (by positivity)
      _ = A * B v * D v x := by
        rw [hprod]
        change _ = A * (U₀ * L) * (P₀ * ((s ^ 2) ^ r * S))
        ring
  obtain ⟨hS, hM⟩ := jetKernelOneStep_positive_fiber_sum B M hB₀ hB.1 hB.2
    D I A hI hA (fun v => (hD v).1) (fun v => (hD v).2) f hf₀ hdom
  have hr : row = f ∘ E := funext fun v => congrArg row (E.symm_apply_apply v).symm
  rw [hr]
  exact ⟨E.summable_iff.mpr hS, (E.tsum_eq f).trans_le (hM.trans_eq (by ring))⟩

end TiltedIsing.Impl.RG

end
