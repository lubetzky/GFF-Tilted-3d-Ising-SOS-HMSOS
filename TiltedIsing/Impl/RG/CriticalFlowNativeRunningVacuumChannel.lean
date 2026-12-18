-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumAllocations
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningChild
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedChannel
import Mathlib.Tactic

/-! # The complete native vacuum Wick channel -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Filter Lozenge
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- A fixed-tuple degree budget for the actual incoming native field. -/
@[expose] def RunningVacuumFixedMarkBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (κ : ℝ) (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ) : Prop :=
  ∀ f m (e : Fin m → CoefficientRgEdge), 2 ≤ f → m ≠ 0 →
    let row := T.runningSourceFixedRow j κ (n := f) (fun _ => True) e
    Summable row ∧ (∑' z, row z) ≤ (f.factorial : ℝ) * B f m e

/-- A marked child reads the positive Taylor coefficient. For an empty
allocation the constant coefficient is the actual native ordinary input. -/
theorem runningVacuumChild_eq_maskedInput (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {f m : ℕ} (mask : (Fin f → JetLeg) → Prop)
    (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ) (e : Fin m → CoefficientRgEdge)
    (hA : ∀ E n a z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n a z) 0) :
    T.runningVacuumChild j mask α x e =
      if mask α then coefficientRgSourceTupleReadout
        (fun E A => T.runningSourceInput j E A f α x) e else 0 := by
  classical
  unfold runningVacuumChild
  split_ifs with hm hn
  · subst m
    simp only [coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply, T.runningSourceInput_zero]
  · let E := coefficientRgSourceTupleSupport e
    let eE (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let δ (A : CoefficientRgFiniteSource E) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A f α x
    have hδ : AnalyticAt ℂ δ 0 := by
      have h := (hA E f α x).sub
        (analyticAt_const (v := (sourceRGSourceFreeInput T.native T.shells T.prescription
          T.compensated j).value f α x))
      exact h.congr (Eventually.of_forall fun A => by
        simp only [runningSourceInput, sourceRGRawAdd, Pi.sub_apply, add_sub_cancel_left, δ])
    exact (T.runningSourceInput_taylorReadout_eq_fieldDifference
      (Nat.pos_of_ne_zero hn) eE j f α x hδ).symm
  · rfl

/-- A vacuum Wick channel at a prescribed allocation uses the actual
sampled ordinary norm on its empty children. Every nonempty child
is summed on the translate fibre of its allocated source tuple. The
root retains the spatial weight of the complete tuple. -/
theorem runningVacuumChannel_sum_le_of_fixedMarkBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ (infraredScale T.native.shell j))
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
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
    let s := infraredScale T.native.shell j
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      T.runningVacuumChild j (mask i) α x (v ∘ labels i)
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    T.RunningVacuumFixedMarkBudget j κ B →
    let N (i : Fin (r + 1)) :=
      if count i = 0 then
        ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).maskedDegreeNorm κ s (degree i)
          (fun α => mask i (fun k => α (Fin.cast (length i) k)))).toReal
      else B (a.words i).length (count i) (fun k => e (labels i k).val)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value z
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
  intro s K hAnalytic hBudget N row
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
      (fun v => T.runningSourceFixedRow j κ (mask i)
        (fun k => (selectedPatchFourierCoord (v.2 k), (tuple k).2)) v.1.val)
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
      have hCoord (u : ℤ × ℤ) :
          selectedPatchFourierCoord (selectedPatchFourierCoord u) = u := by
        ext <;> simp [selectedPatchFourierCoord]
      simp only [W, W₀, Set.indicator, hel, runningSourceFixedRow, sourceRGFixedMarkOutgoingWeight,
        hFirst, hSecond, hCoord, hRange, tuple, s, K, Function.comp_def]
      simp only [T.runningVacuumChild_eq_maskedInput j _ _ _ _ hAnalytic]
      split_ifs <;> simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos G.scale_pos, norm_zero, mul_zero, zero_mul] <;> ring
    let all := T.runningSourceFixedRow j κ (n := (a.words i).length) (fun _ => True) tuple
    let masked := T.runningSourceFixedRow j κ (mask i) tuple
    have hDom (z) : masked z ≤ all z := by
      simp only [masked, all, runningSourceFixedRow, ite_true]
      split_ifs
      · exact le_rfl
      · simpa only [runningSourceFixedRow, ite_true] using
          T.runningSourceFixedRow_nonneg j κ (fun _ => True) tuple z
    have hLength : 2 ≤ (a.words i).length := by rw [length]; omega
    have hMasked (hi : 0 < count i) : Summable masked :=
      (hBudget _ _ tuple hLength hi.ne').1.of_nonneg_of_le
        (T.runningSourceFixedRow_nonneg j κ (mask i) tuple) hDom
    have hi := T.runningSourceChild_pinnedMass_of_fixedRow σ hσ hMarked j
      G.kappa_nonneg hρ (degree i) (length i) (pivot i) (mask i) tuple
      (fun E => hAnalytic E _) hMasked hU
    change Summable W₀ ∧ _ at hi
    rw [show W i = W₀ ∘ E from funext hEq]
    refine ⟨E.summable_iff.mpr hi.1, (E.tsum_eq W₀).trans_le (hi.2.trans ?_)⟩
    by_cases hz : count i = 0
    · simp only [N, hz, ite_true, s, Function.comp_def, le_refl]
    · simp only [N, hz, ite_false]
      have hp : 0 < ((a.words i).length.factorial : ℝ) := by positivity
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply (div_le_iff₀ hp).mpr
      have hav := hBudget _ _ tuple hLength hz
      exact ((hMasked (Nat.pos_of_ne_zero hz)).tsum_le_tsum hDom hav.1).trans
        (hav.2.trans_eq (mul_comm _ _))
  have hK (i) (α) (x) (u) :
      K i α x u = if mask i α then coefficientRgSourceTupleReadout
        (fun E A => T.runningSourceInput j E A _ α x) (u ∘ labels i) else 0 :=
    T.runningVacuumChild_eq_maskedInput j _ _ _ _ hAnalytic
  have hInv (x : ℤ × ℤ) :
      selectedPatchFourierCoord (selectedPatchFourierCoord x) = x := by
    ext <;> simp [selectedPatchFourierCoord]
  have hVac := T.runningSourceInput_channel_le_of_pinnedMasses j σ hσ hMarked G hpoint a mask h root pivot owner e count labels rootMark hr pins mark hm N hAnalytic
    (fun i => by
      dsimp only
      simpa only [W, P, Z, hK, s, Function.comp_def, hInv] using hChild i)
  have he (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepOccurrences z (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = z := by
    simpa only [jetKernelOneStepOccurrences, Fin.cast_eq_self, Function.comp_def] using
      Fin.append_right_nil z (fun i : Fin 0 => (i.elim0, i.elim0)) rfl
  dsimp only [row] at hVac ⊢
  simp only [Fin.castAdd_zero, he, Nat.factorial_zero, Nat.cast_one, div_one, Set.range_eq_empty,
    Set.empty_union, sourceRGFixedMarkOutgoingWeight, Fin.cast_eq_self, jetWordOrder,
    Finset.sum_of_isEmpty, pow_zero, one_mul] at hVac ⊢
  simp only [Nat.add_zero] at hVac
  simpa only [s, hK, Function.comp_apply] using hVac

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
