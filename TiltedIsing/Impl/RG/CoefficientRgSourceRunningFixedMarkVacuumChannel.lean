-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
import Mathlib.Tactic

/-! # The fixed-tuple norm at the running vacuum root -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- A vacuum Wick channel at a prescribed allocation uses the actual
sampled ordinary norm on its empty children. Every nonempty child
is summed on the translate fibre of its allocated source tuple. The
root retains the spatial weight of the complete tuple. -/
theorem sourceRGRunningVacuumChannel_sum_le_of_fixedMarkBudget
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
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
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
    SourceRGRunningFixedMarkBudget D g H V w j κ B →
    let N (i : Fin (r + 1)) :=
      if count i = 0 then
        ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ s (degree i)
          (fun α => mask i (fun k => α (Fin.cast (length i) k)))).toReal
      else B (a.words i).length (count i) (fun k => e (labels i k).val)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value z
      let X := jetKernelOneStepOccurrences z (fun i => (Fin.cast hn i).elim0)
        (fun i => (Fin.cast hn i).elim0)
      (s ^ 2) ^ r * sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) e *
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
    if ∃ t : ℤ × ℤ, ∀ k, z.2 k = selectedPatchFourierCoord (e k.val).1 + t then
      ‖(s : ℂ) ^ jetWordOrder α * K i α x
        (fun k => (selectedPatchFourierCoord (z.2 k), (e k.val).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    else 0
  have hChild (i : Fin (r + 1)) :
      Summable (W i) ∧ (∑' z, W i z) ≤ ((a.words i).length.factorial : ℝ) * N i := by
    let O := Fin (count i) → ℤ × ℤ
    let E : (P i × Z i) ≃ (P i × O) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (labels i).symm (Equiv.refl _))
    let tuple (k : Fin (count i)) := e (labels i k).val
    let eligible : Set (P i × O) := {z | ∃ t : ℤ × ℤ,
      ∀ k, z.2 k = selectedPatchFourierCoord (tuple k).1 + t}
    let W₀ := eligible.indicator
      (sourceRGMixedRunningRootedRow D g H V w j κ (pivot i) (mask i) (fun k => (tuple k).2))
    have hEq (z : P i × Z i) : W i z = W₀ (E z) := by
      have hSecond (k : Fin (count i)) : (E z).2 k = z.2 (labels i k) := by
        change z.2 ((labels i).symm.symm k) = _
        rw [Equiv.symm_symm]
      have hFirst : (E z).1 = z.1 := rfl
      have hRange : Set.range (fun k => rgIntegerDisplacement (z.2 (labels i k))) =
          Set.range (fun k => rgIntegerDisplacement (z.2 k)) :=
        (labels i).surjective.range_comp (fun k => rgIntegerDisplacement (z.2 k))
      have hel : E z ∈ eligible ↔ ∃ t : ℤ × ℤ, ∀ k,
          z.2 k = selectedPatchFourierCoord (e k.val).1 + t := by
        change (∃ t, ∀ k, (E z).2 k = selectedPatchFourierCoord (tuple k).1 + t) ↔ _
        simp only [hSecond, tuple]
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨t, fun k => ?_⟩
          obtain ⟨l, rfl⟩ := (labels i).surjective k
          exact ht l
        · rintro ⟨t, ht⟩
          exact ⟨t, fun k => ht (labels i k)⟩
      simp only [W, W₀, Set.indicator, hel, sourceRGMixedRunningRootedRow, hFirst, hSecond, hRange,
        tuple, s, K, Function.comp_def]
    have hi := sourceRGRunningFixedMarkChildMass_le_of_fixedMarkBudget Q Kf L M sites y
      D g H V j G.kappa_nonneg hρ hU B (degree i) (length i) (pivot i) (mask i) tuple hAnalytic hMarked
    rw [show W i = W₀ ∘ E from funext hEq]
    refine ⟨E.summable_iff.mpr hi.1, (E.tsum_eq W₀).trans_le ?_⟩
    by_cases hcount : count i = 0
    · simpa only [N, hcount, ite_true] using hi.2
    · let mf := sourceRGMixedRunningFixedMarkRow D g H V w j κ (mask i) tuple
      let all := sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := (a.words i).length)
        (fun _ => True) tuple
      have hDom (z) : 0 ≤ mf z ∧ mf z ≤ all z := by
        dsimp only [mf, all, sourceRGMixedRunningFixedMarkRow, sourceRGMixedRunningChild]
        simp only [ite_true]
        split_ifs
        · exact ⟨by positivity, le_rfl⟩
        · simp only [mul_zero, norm_zero, zero_mul]
          exact ⟨le_rfl, by positivity⟩
      have hv := hMarked (a.words i).length (count i) tuple (by rw [length]; omega) hcount
      have hsM := hv.1.of_nonneg_of_le (fun z => (hDom z).1) (fun z => (hDom z).2)
      have hBound := (hsM.tsum_le_tsum (fun z => (hDom z).2) hv.1).trans hv.2
      have hfac : 0 < ((a.words i).length.factorial : ℝ) := by positivity
      have hc := (div_le_iff₀ hfac).mpr (hBound.trans_eq (mul_comm _ _))
      exact (by simpa only [hcount, ite_false] using hi.2 :
        (∑' z, W₀ z) ≤ ((a.words i).length.factorial : ℝ) * ((∑' z, mf z) / _)).trans
        (mul_le_mul_of_nonneg_left (by simpa only [N, hcount, ite_false] using hc) hfac.le)
  have hInv (x : ℤ × ℤ) :
      selectedPatchFourierCoord (selectedPatchFourierCoord x) = x := by
    ext <;> simp [selectedPatchFourierCoord]
  have hVac := sourceRGRunningFieldChannel_sum_le_of_fixedMarkMasses Q Kf L M sites y D g H V j
    G hpoint a mask h root pivot owner e count labels rootMark hr pins mark hm N hAnalytic
    (fun i => by
      dsimp only
      simpa only [W, P, Z, K, s, w, Function.comp_def, hInv] using hChild i)
  have he (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepOccurrences z (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = z := by
    simpa only [jetKernelOneStepOccurrences, Fin.cast_eq_self, Function.comp_def] using
      Fin.append_right_nil z (fun i : Fin 0 => (i.elim0, i.elim0)) rfl
  dsimp only [row] at hVac ⊢
  simp only [Fin.castAdd_zero, he, Nat.factorial_zero, Nat.cast_one, div_one, Set.range_eq_empty,
    Set.empty_union, sourceRGFixedMarkOutgoingWeight, Fin.cast_eq_self, jetWordOrder,
    Finset.sum_of_isEmpty, pow_zero, one_mul] at hVac ⊢
  simp only [Nat.add_zero] at hVac
  simpa only [s, K, w, Function.comp_apply] using hVac

end TiltedIsing.Impl.RG

end
