-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedChannel
import Mathlib.Tactic

/-! # Factorial-normalized running vacuum allocations on the sampled input -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge

/-- A running marked child carries the derivative-scale factors for all
of its fermion legs. The rooted mass sums the relative positions of the
source labels and fields, without the word factorial (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] def SourceRGRunningMarkedChildDegreeBound [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) (B : ℕ → ℕ → ℝ) (f m : ℕ) : Prop :=
  ∀ (_ : m ≠ 0) (pivot : Fin f) (mask : (Fin f → JetLeg) → Prop)
    (typ : Fin m → Fin 3),
    let s := infraredScale D.shell j
    let row (z : {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)) :=
      let α := fun k => (z.1.val k).1
      let x := fun k => (z.1.val k).2
      let e := fun k => (selectedPatchFourierCoord (z.2 k), typ k)
      let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
        Set.range (fun k => rgIntegerDisplacement (z.2 k))
      ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j mask α x e‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    Summable row ∧ ∑' z, row z ≤ (f.factorial : ℝ) * B f m

/-- The marked child bounds through the Taylor order of the outgoing row. -/
@[expose] def SourceRGRunningMarkedChildMassBoundThrough [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) (B : ℕ → ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ l ≤ m, ∀ f, SourceRGRunningMarkedChildDegreeBound D g H V w j κ B f l

/-- The normalized marked child mass at every positive source order. -/
@[expose] def SourceRGRunningMarkedChildMassBound [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) (B : ℕ → ℕ → ℝ) : Prop :=
  ∀ f m, SourceRGRunningMarkedChildDegreeBound D g H V w j κ B f m

/-- Each label allocated to a child is a label of the outgoing row. -/
theorem sourceRGAllocation_count_le {m r : ℕ} (owner : Fin m → Fin r) (i : Fin r) :
    Fintype.card {l : Fin m // owner l = i} ≤ m := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_le_of_injective (fun l : {l : Fin m // owner l = i} => l.val)
      Subtype.val_injective)

/-- The normalized pinned mass at one allocation order. The order-zero
branch only uses the ordinary sampled degree norm. -/
theorem sourceRGMixedRunningChild_mass_le_of_sampledBudgetAtOrder
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ) (f n m : ℕ)
    (hMarked : SourceRGRunningMarkedChildDegreeBound D g H V w j κ B f m) (hf : f = n + 2) (pivot : Fin f)
    (mask : (Fin f → JetLeg) → Prop) (typ : Fin m → Fin 3) :
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let row (z : {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)) :=
      let X := Set.range (fun k => rgIntegerDisplacement (z.1.val k).2) ∪
        Set.range (fun k => rgIntegerDisplacement (z.2 k))
      ‖(s : ℂ) ^ jetWordOrder (fun k => (z.1.val k).1) *
        sourceRGMixedRunningChild D g H V w j mask (fun k => (z.1.val k).1)
          (fun k => (z.1.val k).2) (fun k => (selectedPatchFourierCoord (z.2 k), typ k))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    Summable row ∧ ∑' z, row z ≤ (f.factorial : ℝ) *
      (if m = 0 then (U.maskedDegreeNorm κ s n (fun α => mask (fun k => α (Fin.cast hf k)))).toReal
       else B f m) := by
  by_cases hm : m = 0
  · subst m
    subst f
    intro s U row
    let P := {z : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0}
    let Ep : (P × (Fin 0 → ℤ × ℤ)) ≃ P := Equiv.prodUnique _ _
    let F (z : P) :=
      ‖(s : ℂ) ^ jetWordOrder (fun k => (z.val k).1) *
        sourceRGMixedRunningChild D g H V w j mask
          (fun k => (z.val k).1) (fun k => (z.val k).2) (Fin.elim0 : Fin 0 → CoefficientRgEdge)‖ *
        Real.exp (κ * Real.sqrt
          (s * Metric.diam (Set.range fun k => rgIntegerDisplacement (z.val k).2)))
    have hF : row = F ∘ Ep := by
      funext z
      simp only [row, F, Function.comp_apply, Ep, Equiv.prodUnique_apply, Set.range_eq_empty,
        Set.union_empty]
      have he : (fun k : Fin 0 => (selectedPatchFourierCoord (z.2 k), typ k)) =
          (Fin.elim0 : Fin 0 → CoefficientRgEdge) := Subsingleton.elim _ _
      rw [he]
    have hS := sourceRGMixedRunningChild_empty_mass_le_of_finiteAt D g H V w j n
      pivot mask hκ hρ hU
    rw [hF]
    refine ⟨Ep.summable_iff.mpr hS.1, (Ep.tsum_eq F).trans_le ?_⟩
    simpa only [F, s, U, if_true, Fin.cast_eq_self] using hS.2
  · simpa only [hm, ite_false] using hMarked hm pivot mask typ

/-- The normalized pinned mass with all marked orders available. -/
theorem sourceRGMixedRunningChild_mass_le_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ) (hMarked : SourceRGRunningMarkedChildMassBound D g H V w j κ B)
    (f n m : ℕ) (hf : f = n + 2) (pivot : Fin f)
    (mask : (Fin f → JetLeg) → Prop) (typ : Fin m → Fin 3) :
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let row (z : {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)) :=
      let X := Set.range (fun k => rgIntegerDisplacement (z.1.val k).2) ∪
        Set.range (fun k => rgIntegerDisplacement (z.2 k))
      ‖(s : ℂ) ^ jetWordOrder (fun k => (z.1.val k).1) *
        sourceRGMixedRunningChild D g H V w j mask (fun k => (z.1.val k).1)
          (fun k => (z.1.val k).2) (fun k => (selectedPatchFourierCoord (z.2 k), typ k))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    Summable row ∧ ∑' z, row z ≤ (f.factorial : ℝ) *
      (if m = 0 then (U.maskedDegreeNorm κ s n (fun α => mask (fun k => α (Fin.cast hf k)))).toReal
       else B f m) :=
  sourceRGMixedRunningChild_mass_le_of_sampledBudgetAtOrder D g H V w j hκ hρ hU
    B f n m (hMarked f m) hf pivot mask typ

/-- The empty allocation is paid by the degree mass of the trimmed
ordinary input plus its prescribed local part. A marked allocation uses
the rooted mass of its actual running Taylor coefficients. The BBF
pinning bound applies after the field factorial cancellation. -/
theorem sourceRGRunningVacuumChannel_sum_le_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {r q m n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (degree : Fin (r + 1) → ℕ) (length : ∀ i, (a.words i).length = degree i + 2)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1))
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      sourceRGMixedRunningChild D g H V w j (mask i) α x (v ∘ labels i)
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningMarkedChildMassBound D g H V w j κ B →
    let N (i : Fin (r + 1)) :=
      if count i = 0 then
        ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ s (degree i)
          (fun α => mask i (fun k => α (Fin.cast (length i) k)))).toReal
      else B (a.words i).length (count i)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value z
      let X := jetKernelOneStepOccurrences z (fun i => (Fin.cast hn i).elim0)
        (fun i => (Fin.cast hn i).elim0)
      (s ^ 2) ^ r * Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepDatumNormalization a *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun k => e k.val)) X *
            renormalizedVertexBBFChannel a C h.1.val h.2.val)‖
    Summable row ∧ (∑' z, row z) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) * ∏ i, N i := by
  subst n
  intro s w K hAnalytic hMarked N row
  let pivot (i : Fin (r + 1)) : Fin (a.words i).length := ⟨0, by have := length i; omega⟩
  let P (i : Fin (r + 1)) :=
    {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
  let Z (i : Fin (r + 1)) := {k : Fin m // owner k = i} → ℤ × ℤ
  let W (i : Fin (r + 1)) (z : P i × Z i) :=
    let α := fun k => (z.1.val k).1
    let x := fun k => (z.1.val k).2
    let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
      Set.range (fun k => rgIntegerDisplacement (z.2 k))
    ‖(s : ℂ) ^ jetWordOrder α * K i α x
      (fun k => (selectedPatchFourierCoord (z.2 k), (e k.val).2))‖ *
      Real.exp (κ * Real.sqrt (s * Metric.diam X))
  have hChild (i : Fin (r + 1)) :
      Summable (W i) ∧ (∑' z, W i z) ≤ ((a.words i).length.factorial : ℝ) * N i := by
    let O := Fin (count i) → ℤ × ℤ
    let E : (P i × Z i) ≃ (P i × O) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (labels i).symm (Equiv.refl _))
    let W₀ (z : P i × O) :=
      let X := Set.range (fun k => rgIntegerDisplacement (z.1.val k).2) ∪
        Set.range (fun k => rgIntegerDisplacement (z.2 k))
      ‖(s : ℂ) ^ jetWordOrder (fun k => (z.1.val k).1) *
        sourceRGMixedRunningChild D g H V w j (mask i) (fun k => (z.1.val k).1)
          (fun k => (z.1.val k).2)
          (fun k => (selectedPatchFourierCoord (z.2 k), (e ((labels i k).val)).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    have hEq (z : P i × Z i) : W i z = W₀ (E z) := by
      have hRange : Set.range (fun k => rgIntegerDisplacement ((E z).2 k)) =
          Set.range (fun k => rgIntegerDisplacement (z.2 k)) := by
        change Set.range ((fun k => rgIntegerDisplacement (z.2 k)) ∘ (labels i).symm.symm) = _
        rw [Equiv.symm_symm]
        exact (labels i).surjective.range_comp _
      have hFirst : (E z).1 = z.1 := rfl
      have hSecond (k : Fin (count i)) : (E z).2 k = z.2 (labels i k) := by
        change z.2 ((labels i).symm.symm k) = _
        rw [Equiv.symm_symm]
      dsimp only [W, W₀, K, Function.comp_def]
      rw [hRange, hFirst]
      simp only [hSecond]
    have hMass : Summable W₀ ∧ (∑' z, W₀ z) ≤ ((a.words i).length.factorial : ℝ) * N i :=
      sourceRGMixedRunningChild_mass_le_of_sampledBudgetAtOrder D g H V w j G.kappa_nonneg hρ hU
        B _ (degree i) (count i) (hMarked _ (count i)) (length i) (pivot i) (mask i)
        (fun k => (e ((labels i k).val)).2)
    rw [show W i = W₀ ∘ E from funext hEq]
    exact ⟨E.summable_iff.mpr hMass.1, (E.tsum_eq W₀).trans_le hMass.2⟩
  have hb := sourceRGRunningVacuumChannel_sum_le_of_childMasses Q Kf L M sites y D g H V j
    G hpoint a mask h root pivot owner e count labels rootMark hr pins mark hm N hAnalytic hChild
  have he (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepOccurrences z (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = z := by
    simpa only [jetKernelOneStepOccurrences, Fin.cast_eq_self, Function.comp_def] using
      Fin.append_right_nil z (fun i : Fin 0 => (i.elim0, i.elim0)) rfl
  dsimp only [row] at hb ⊢
  simp only [Fin.castAdd_zero, he, Fin.cast_eq_self] at hb ⊢
  exact hb

end TiltedIsing.Impl.RG

end
