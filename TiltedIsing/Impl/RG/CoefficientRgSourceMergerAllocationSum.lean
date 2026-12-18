-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Summing the spatial coordinates of one source allocation -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Sum a dependent family of nonnegative spatial fibres against an
already summable bound for their masses. -/
private theorem sourceMerger_sum_of_fiberSum
    {U : Type*} {Z : U → Type*} (f : (Σ u, Z u) → ℝ)
    (hf₀ : ∀ v, 0 ≤ f v) (B : U → ℝ) (hB : Summable B)
    (hinner : ∀ u, Summable (fun x => f ⟨u, x⟩) ∧ (∑' x, f ⟨u, x⟩) ≤ B u) :
    Summable f ∧ ∑' v, f v ≤ ∑' u, B u := by
  have hout := hB.of_nonneg_of_le (fun u => tsum_nonneg (fun x => hf₀ ⟨u, x⟩))
    (fun u => (hinner u).2)
  have hf := (summable_sigma_of_nonneg hf₀).mpr ⟨fun u => (hinner u).1, hout⟩
  refine ⟨hf, ?_⟩
  rw [hf.tsum_sigma]
  exact hout.tsum_le_tsum (fun u => (hinner u).2) hB

private theorem sourceMerger_reindex_mass
    {U V : Type*} (E : U ≃ V) (P : V → ℝ) (Q : U → ℝ) {M : ℝ}
    (hP : Summable P ∧ ∑' v, P v ≤ M) (hQ : ∀ u, Q u = P (E u)) :
    Summable Q ∧ ∑' u, Q u ≤ M := by
  have hEq : Q = P ∘ E := funext hQ
  rw [hEq]
  exact ⟨E.summable_iff.mpr hP.1, (E.tsum_eq P).trans_le hP.2⟩

/-- The absolute allocation sum with a spatial weight on the outgoing
coordinates, which may include the retained fermion positions. -/
theorem jetKernelOneStep_sourceAllocation_sum_le_of_childMasses_and_outputWeight
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds g κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : ℤ × ℤ),
      ‖K i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K i α x v‖)
    (ω : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) → ℝ)
    (hω₀ : ∀ z, 0 ≤ ω z)
    (hω : ∀ (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (X : Fin (r + 1) → Set (ℝ × ℝ)),
      (∀ i, (X i).Finite) →
      (∀ j, rgIntegerDisplacement (z j).2 ∈ X (a.owner j)) →
      (∀ j, rgIntegerDisplacement (selectedPatchFourierCoord (e j).1) ∈ ⋃ i, X i) →
      ω z ≤ (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
              (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2))
    (N : Fin (r + 1) → ℝ) :
    let P (i : Fin (r + 1)) :=
      {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}
    let O (i : Fin (r + 1)) := {j : Fin m // owner j = i} → ℤ × ℤ
    let W (i : Fin (r + 1)) (y : P i × O i) :=
      let X := Set.range (fun j => rgIntegerDisplacement (y.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (y.2 j))
      ‖K i (fun j => (y.1.val j).1) (fun j => (y.1.val j).2)
        (fun j => (selectedPatchFourierCoord (y.2 j), (e j.val).2))‖ *
          Real.exp (κ * Real.sqrt (s * Metric.diam X))
    (∀ i, Summable (W i) ∧ ∑' y, W i y ≤ N i) →
    let F (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))
      (s ^ 2) ^ r * ω z *
        ‖jetKernelOneStepInputProduct a (fun i α u => K i α u (fun j => e j.val)) z *
          renormalizedVertexBBFChannel a C h.1.val h.2.val‖
    Summable F ∧ (∑' z, F z) ≤
      ((Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)) * ∏ i, N i := by
  intro P O W hW F
  let U := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot ×
    (Fin m → ℤ × ℤ)
  let Z (u : U) := {x : Fin (r + 1) → ℤ × ℤ //
    ∀ j, u.2 j + x (owner j) = selectedPatchFourierCoord (e j).1}
  let E : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) ≃ (Σ u : U, Z u) :=
    (jetKernelOneStep_sourceAllocationEquiv a pivot owner
      (fun j => selectedPatchFourierCoord (e j).1)).trans
      { toFun := fun u => ⟨(u.1, u.2.1), u.2.2⟩
        invFun := fun u => (u.1.1, ⟨u.1.2, u.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let offsets : (Fin m → ℤ × ℤ) ≃ ((i : Fin (r + 1)) → O i) :=
    Equiv.piCongrFiberwise (f := owner) (fun _ => Equiv.refl _)
  let J : U ≃ ((i : Fin (r + 1)) → P i × O i) :=
    { toFun := fun u i => (u.1 i, offsets u.2 i)
      invFun := fun v => (fun i => (v i).1, offsets.symm (fun i => (v i).2))
      left_inv := fun u => Prod.ext rfl (offsets.symm_apply_apply u.2)
      right_inv := fun v => funext fun i =>
        Prod.ext rfl (congrFun (offsets.apply_symm_apply (fun j => (v j).2)) i) }
  let B (u : U) := ∏ i, W i (u.1 i, fun j => u.2 j.val)
  let product (v : (i : Fin (r + 1)) → P i × O i) := ∏ i, W i (v i)
  let f (v : Σ u : U, Z u) := F (E.symm v)
  let C := (Cgram * s) ^ (q - h.1.val.toList.length) *
    ((∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)
  have hCpoint : 0 ≤ Cpoint := by
    let l : JetLeg × (ℤ × ℤ) := ((0, JetMultiIndex.zero), 0)
    have hp := G.point l l
    have h0 : 0 ≤ Cpoint * s := (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans hp
    exact nonneg_of_mul_nonneg_left h0 G.scale_pos
  have hC : 0 ≤ C := by
    dsimp only [C]
    have := G.scale_pos.le
    have := G.int_pos.le
    have := G.gram_pos.le
    positivity
  have hinner (u : U) : Summable (fun x => f ⟨u, x⟩) ∧
      (∑' x, f ⟨u, x⟩) ≤ C * B u := by
    have hrow := jetKernelOneStep_fixedSourceChannel_sum_le_of_shellBounds_and_outputWeight
      G a h root pivot owner e u.2 rootMark hr pins mark hm K hK ω hω₀ hω u.1
    change Summable (fun x => f ⟨u, x⟩) ∧
      (∑' x, f ⟨u, x⟩) ≤ B u * (Cgram * s) ^ (q - h.1.val.toList.length) * _ at hrow
    exact ⟨hrow.1, hrow.2.trans_eq ((mul_assoc _ _ _).trans (mul_comm _ _))⟩
  have hW₀ (i : Fin (r + 1)) (u : P i × O i) : 0 ≤ W i u :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hP : Summable product ∧ ∑' v, product v ≤ ∏ i, N i :=
    jetKernelOneStep_fintype_product_rows W N hW₀
    (fun i => (hW i).1) (fun i => (hW i).2)
  obtain ⟨hB, hBbound⟩ := sourceMerger_reindex_mass J product B hP (fun _ => rfl)
  have hf₀ (v : Σ u : U, Z u) : 0 ≤ f v := by
    dsimp only [f, F]
    exact mul_nonneg (mul_nonneg (by positivity) (hω₀ _)) (norm_nonneg _)
  obtain ⟨hf, hsum⟩ := sourceMerger_sum_of_fiberSum f hf₀ (fun u => C * B u)
    (hB.mul_left C) hinner
  have hmass : ∑' v, f v ≤ C * ∏ i, N i :=
    hsum.trans (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hBbound hC))
  exact sourceMerger_reindex_mass E f F ⟨hf, hmass⟩
    (fun z => congrArg F (E.symm_apply_apply z).symm)

/-- One selected signed shell channel can be summed over all field
positions and child-relative source offsets at a fixed label
allocation. The inputs are the separate weighted child masses.
The output retains the marked-pivot savings and the full physical
source diameter at the merger scale (the proof of Lemma 5.33 [`lem:source-shell-summability`], GMT20 (6.132)). -/
theorem jetKernelOneStep_sourceAllocation_sum_le_of_childMasses
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds g κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val)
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
    let W (i : Fin (r + 1)) (y : P i × O i) :=
      let X := Set.range (fun j => rgIntegerDisplacement (y.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (y.2 j))
      ‖K i (fun j => (y.1.val j).1) (fun j => (y.1.val j).2)
        (fun j => (selectedPatchFourierCoord (y.2 j), (e j.val).2))‖ *
          Real.exp (κ * Real.sqrt (s * Metric.diam X))
    (∀ i, Summable (W i) ∧ ∑' y, W i y ≤ N i) →
    let F (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))
      (s ^ 2) ^ r * Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepInputProduct a (fun i α u => K i α u (fun j => e j.val)) z *
          renormalizedVertexBBFChannel a C h.1.val h.2.val‖
    Summable F ∧ (∑' z, F z) ≤
      ((Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)) * ∏ i, N i := by
  exact jetKernelOneStep_sourceAllocation_sum_le_of_childMasses_and_outputWeight G a h root pivot
    owner e rootMark hr pins mark hm K hK
    (fun _ => Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)))
    (fun _ => Real.exp_nonneg _) (fun z X hX hf hm' =>
      jetKernelOneStep_sourceDiameterWeight_le_of_childMarks a h root
        (fun j => (z j).2) X hX hf e (Nat.ne_of_gt (Nat.zero_lt_of_lt rootMark.isLt))
        hm' κ s G.kappa_nonneg G.scale_pos.le) N

end TiltedIsing.Impl.RG
