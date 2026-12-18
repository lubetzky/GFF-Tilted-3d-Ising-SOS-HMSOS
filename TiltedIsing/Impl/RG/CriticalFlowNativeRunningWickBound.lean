-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningHistories
import Mathlib.Tactic

/-! # Signed native Wick coefficients from the counted spatial rows -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

private noncomputable def unscaledAllocationRow
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {r m : ℕ} {E : Finset CoefficientRgEdge} (D : JetKernelOneStepColorDatum (r + 1)) (o : Fin m → Fin (r + 1))
    (e : Fin m → E) (count : Fin (r + 1) → ℕ)
    (labels : ∀ i, Fin (count i) ≃ {k : Fin m // o k = i})
    (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
    (z : Fin (D.pairs + D.pairs + D.external) → JetLeg × (ℤ × ℤ)) : ℝ :=
  let s := infraredScale T.native.shell j
  let α := fun k => (z (Fin.natAdd (D.pairs + D.pairs) k)).1
  let x := fun k => (z (Fin.natAdd (D.pairs + D.pairs) k)).2
  let B := jetKernelOneStepDatumNormalization D.family *
    renormalizedVertexBBFChannel D.family
      (jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value
        (fun k => z (Fin.castAdd D.external k))) h.1.val h.2.val
  s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
    ((‖B‖ / (D.external.factorial : ℝ)) * ∏ i, ‖coefficientRgSourceTupleReadout
      (fun G A => sourceRGRawMaskedInput D.family D.mask (fun _ => T.runningSourceInput j G A) i
        (fun l => (z ((D.family.words i).get l)).1) (fun l => (z ((D.family.words i).get l)).2))
      (fun l => (e (labels i l).val).val)‖)

private theorem allocationRow_eq_mul_unscaled
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {r m : ℕ} {E : Finset CoefficientRgEdge} (D : JetKernelOneStepColorDatum (r + 1))
    (o : Fin m → Fin (r + 1)) (e : Fin m → E) (count : Fin (r + 1) → ℕ)
    (labels : ∀ i, Fin (count i) ≃ {k : Fin m // o k = i})
    (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
    (z : Fin (D.pairs + D.pairs + D.external) → JetLeg × (ℤ × ℤ)) :
    T.runningSourceAllocationRow j κ D o (Subtype.val ∘ e) count labels h z =
      ((infraredScale T.native.shell j) ^ 2) ^ r * unscaledAllocationRow T j κ D o e count labels h z := by
  classical
  let s := infraredScale T.native.shell j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hChild (i) (a : Fin (D.family.words i).length → JetLeg)
      (x : Fin (D.family.words i).length → ℤ × ℤ) :
      coefficientRgSourceTupleReadout
        (fun G A => sourceRGRawMaskedInput D.family D.mask (fun _ => T.runningSourceInput j G A) i a x)
        (fun l => (e (labels i l).val).val) =
        if D.mask i a then coefficientRgSourceTupleReadout
          (fun G A => T.runningSourceInput j G A _ a x) (fun l => (e (labels i l).val).val) else 0 := by
    unfold sourceRGRawMaskedInput
    split_ifs <;> simp only [coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout,
      iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply, mul_zero]
  have hRetained (k : Fin D.external) :
      sourceRetainedBlock D.pairs D.external k = Fin.natAdd (D.pairs + D.pairs) k := rfl
  simp only [runningSourceAllocationRow, unscaledAllocationRow,
    hRetained, Function.comp_apply, hChild,
    jetKernelOneStepInputProduct, norm_prod, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs, s, div_eq_mul_inv]
  ac_rfl

private theorem tupleReadout_comp_perm_of_analyticAt
    (g : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    (hA : ∀ E, AnalyticAt ℂ (g E) 0) {m : ℕ} (e : Fin m → CoefficientRgEdge)
    (π : Equiv.Perm (Fin m)) :
    coefficientRgSourceTupleReadout g (e ∘ π) = coefficientRgSourceTupleReadout g e := by
  classical
  let support := coefficientRgSourceTupleSupport e
  have hS : support = coefficientRgSourceTupleSupport (e ∘ π) := by
    ext a
    simp only [support, coefficientRgSourceTupleSupport, Finset.mem_image, Finset.mem_univ,
      true_and, Function.comp_apply]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨π.symm k, by simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨π k, rfl⟩
  have hAttach {E : Finset CoefficientRgEdge} {f : Fin m → CoefficientRgEdge}
      (h : E = coefficientRgSourceTupleSupport f) (v : Fin m → E) (hv : Subtype.val ∘ v = f) :
      coefficientRgSourceTupleReadout g f = coefficientRgSourceTaylorReadout (g E) v := by
    subst E
    unfold coefficientRgSourceTupleReadout
    congr 1
    funext i
    exact Subtype.ext (congrFun hv i).symm
  let v (i : Fin m) : support := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rw [hAttach hS (v ∘ π) rfl, hAttach rfl v rfl]
  unfold coefficientRgSourceTaylorReadout
  exact congrArg ((m.factorial : ℂ)⁻¹ * ·)
    ((hA support).contDiffAt.iteratedFDeriv_comp_perm (fun i => Pi.single (v i) (1 : ℂ)) π)

/-- The row depends on the labelled occurrences assigned to each child.
Their enumeration is immaterial, so one choice works across Wick histories
and retained permutations. -/
theorem runningSourceAllocationRow_eq_of_labels
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {r m : ℕ} (D : JetKernelOneStepColorDatum (r + 1)) (owner : Fin m → Fin (r + 1))
    (e : Fin m → CoefficientRgEdge) (count : Fin (r + 1) → ℕ)
    (l l' : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
    (hA : ∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) :
    T.runningSourceAllocationRow j κ D owner e count l h =
      T.runningSourceAllocationRow j κ D owner e count l' h := by
  classical
  have hChild (i : Fin (r + 1)) (α : Fin (D.family.words i).length → JetLeg)
      (z : Fin (D.family.words i).length → ℤ × ℤ) :
      coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A _ α z)
        (fun k => e (l i k).val) =
        coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A _ α z)
          (fun k => e (l' i k).val) := by
    let π := (l i).trans (l' i).symm
    have he : ((fun k => e (l' i k).val) ∘ π) = (fun k => e (l i k).val) := by
      funext k
      simp [π]
    rw [← he]
    exact tupleReadout_comp_perm_of_analyticAt _ (fun E => hA E _ α z) _ π
  funext z
  simp only [runningSourceAllocationRow, hChild]

/-- At each complete color datum the signed native Taylor coefficient is
dominated by the fixed-position allocation rows, with the Taylor
multinomial weights and the shell's engineering factor (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickMass_le_of_allocationRows
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {r m : ℕ} {E : Finset CoefficientRgEdge} (e : Fin m → E)
    (D : JetKernelOneStepColorDatum (r + 1)) (π : Equiv.Perm (Fin D.external))
    (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
    (hA : ∀ G n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j G A n α z) 0) :
    let s := infraredScale T.native.shell j
    let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin m // o k = i}
    ∀ labels : ∀ o i, Fin (count o i) ≃ {k : Fin m // o k = i},
    let row (o : Fin m → Fin (r + 1)) :=
      T.runningSourceAllocationRow j κ D o (Subtype.val ∘ e) (count o) (labels o) h
    (∀ o, Summable (row o)) →
    let mass (u : (Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin D.external → JetLeg × (ℤ × ℤ))) :=
      let a := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * (s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
        ‖coefficientRgSourceTaylorReadout (fun A =>
          sourceRGOutgoingWickTerm (sourceRGPairing T.native T.shells j) D
            (fun _ => T.runningSourceInput j E A) a x (π, u.1, h)) e‖)
    Summable mass ∧ (∑' u, mass u) ≤
      ∑ o, ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) * ∑' z, row o z := by
  classical
  intro s count labels row hRow mass
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  obtain ⟨chosen, hBase⟩ := sourceRGOutgoingWickTerm_mass_le_of_restrictedAllocations
    (sourceRGPairing T.native T.shells j) (T.runningSourceInput j)
    (fun hFE => T.runningSourceInput_extend j hFE) (hA E) hs κ D e h π
  let S := (s ^ 2) ^ r
  have hS : 0 < S := by dsimp only [S]; positivity
  let baseRow (o : Fin m → Fin (r + 1)) :=
    unscaledAllocationRow T j κ D o e (count o) (chosen o) h
  let W (u : (Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)) × (Fin D.external → JetLeg × (ℤ × ℤ))) :=
    let a := fun k => (u.2 k).1
    let x := fun k => (u.2 k).2
    s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
      ‖coefficientRgSourceTaylorReadout (fun A =>
        sourceRGOutgoingWickTerm (sourceRGPairing T.native T.shells j) D
          (fun _ => T.runningSourceInput j E A) a x (π, u.1, h)) e‖
  change (∀ o, Summable (baseRow o)) → Summable W ∧ (∑' u, W u) ≤
    ∑ o, ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) * ∑' z, baseRow o z at hBase
  have hEq (o) (z : Fin (D.pairs + D.pairs + D.external) → JetLeg × (ℤ × ℤ)) :
      row o z = S * baseRow o z := by
    exact (congrFun (T.runningSourceAllocationRow_eq_of_labels j κ D o _ (count o)
      (labels o) (chosen o) h hA) z).trans (allocationRow_eq_mul_unscaled T j κ D o e _ _ h z)
  have hBound := hBase (fun o => by
    have hi := (hRow o).mul_left S⁻¹
    simp_rw [hEq, ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul] at hi
    exact hi)
  refine ⟨hBound.1.mul_left S, ?_⟩
  change (∑' u, S * W u) ≤ _
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hBound.2 hS.le).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  simp_rw [hEq, tsum_mul_left]
  ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

