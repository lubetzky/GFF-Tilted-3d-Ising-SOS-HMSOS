-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
public import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation

/-! # Mixed Taylor children of the running sampled vacuum -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter

/-- In a running shell the empty allocation reads the ordinary sampled
input, including its trim. A nonempty allocation reads the intrinsic
Taylor coefficient of the evolved sourced child (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] noncomputable def sourceRGMixedRunningChild
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {f m : ℕ} (mask : (Fin f → JetLeg) → Prop) (α : Fin f → JetLeg)
    (x : Fin f → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) : ℂ :=
  if mask α then
    if m = 0 then (sourceRGSourceFreeInput D g H V j).value f α x
    else coefficientRgSourceTupleReadout (fun E A =>
      sourceRGSourceFieldDifference D g H V (F := E)
        (coefficientRgFirstStepSourceField w D.shell.p) j A f α x) e
  else 0

private theorem sourceRGRunningAllocatedDerivative_eq_factorial_mul_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge}
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0)
    {I : Type*} [DecidableEq I] (M : Finset I) {m : ℕ} (owner : Fin m → I)
    (hOwner : ∀ i, i ∈ M ↔ ∃ k, owner k = i) (e : Fin m → E) (i : I) :
    ∃ k : ℕ, ∃ labels : Fin k ≃ {l : Fin m // owner l = i},
      ∀ {f : ℕ} (α : Fin f → JetLeg) (x : Fin f → ℤ × ℤ) (mask : (Fin f → JetLeg) → Prop),
        let A (t : CoefficientRgFiniteSource E) :=
          if mask α then
            if i ∈ M then sourceRGSourceFieldDifference D g H V
              (coefficientRgFirstStepSourceField w D.shell.p) j t f α x
            else (sourceRGSourceFreeInput D g H V j).value f α x
          else 0
        sourceDirectionalDerivative (sourceAllocatedDirections owner
          (fun l => Pi.single (e l) (1 : ℂ)) i) A 0 =
          (k.factorial : ℂ) * sourceRGMixedRunningChild D g H V w j mask α x
            (fun l => (e (labels l).val).val) := by
  obtain ⟨k, labels, hList⟩ := sourceAllocatedDirections_exists_enumeration owner i
  refine ⟨k, labels, ?_⟩
  intro f α x mask A
  rw [hList]
  have hk : k = 0 ↔ i ∉ M := by
    constructor
    · intro h hi
      obtain ⟨l, hl⟩ := (hOwner i).mp hi
      have hlt := (labels.symm ⟨l, hl⟩).isLt
      omega
    · intro hi
      by_contra h
      let l := labels ⟨0, Nat.pos_of_ne_zero h⟩
      exact hi ((hOwner i).mpr ⟨l.val, l.property⟩)
  by_cases hmask : mask α
  · by_cases hi : i ∈ M
    · have hK : k ≠ 0 := fun h => (hk.mp h) hi
      let G (F : Finset CoefficientRgEdge) (t : CoefficientRgFiniteSource F) :=
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
          j t f α x
      have hA : A = G E := by funext t; simp [A, G, hmask, hi]
      have hana : AnalyticAt ℂ (G E) 0 := hAnalytic f α x
      rw [hA, sourceDirectionalDerivative_ofFn hana]
      let e' (l : Fin k) := e (labels l).val
      let F := coefficientRgSourceTupleSupport (fun l => (e' l).val)
      have hFE : F ⊆ E := by
        intro edge he
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
        exact (e' l).property
      let e₀ (l : Fin k) : F := ⟨(e' l).val, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
      obtain ⟨r, hr, hBall⟩ := hana.exists_ball_analyticOnNhd
      have hext (B : CoefficientRgFiniteSource F) :
          G F B = G E (coefficientRgSourceExtendTo F E B) := by
        have hδ (t : CoefficientRgFiniteSource F) : coefficientRgFirstStepSourceField w D.shell.p
            (coefficientRgSourceExtendTo F E t) = coefficientRgFirstStepSourceField w D.shell.p t := by
          have h := coefficientRgFirstStepSourcePart_eq_of_extension w t
            (coefficientRgSourceExtendTo F E t) (coefficientRgSourceExtendTo_zeroExtension hFE t)
          funext n β y
          simp only [coefficientRgFirstStepSourceField, ← h]
        exact (congrArg (fun K : SourceRGRawKernel => K f α x)
          (sourceRGSourceFieldDifference_comp D g H V _ _ _ hδ j B)).symm
      have hCoef : coefficientRgSourceTupleReadout G (fun l => (e' l).val) =
          coefficientRgSourceTaylorReadout (G E) e' :=
        coefficientRgSourceTaylorReadout_eq_of_extension (coefficientRgSourceExtendTo F E)
          Metric.isOpen_ball (Metric.mem_ball_self hr) hBall.contDiffOn_of_completeSpace
          (Eventually.of_forall hext) e₀ e' (fun l => coefficientRgSourceExtendTo_single hFE (e₀ l))
      simp only [sourceRGMixedRunningChild, hmask, hK, ite_true, ite_false]
      change _ = (k.factorial : ℂ) * coefficientRgSourceTupleReadout G (fun l => (e' l).val)
      rw [hCoef, coefficientRgSourceTaylorReadout, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_mul]
    · have hz := hk.mpr hi
      subst k
      simp [A, hmask, hi, sourceRGMixedRunningChild, sourceDirectionalDerivative]
  · have hA : A = fun _ => 0 := by funext t; simp [A, hmask]
    rw [hA, sourceDirectionalDerivative_ofFn analyticAt_const]
    simp [sourceRGMixedRunningChild, hmask]

/-- The signed running vacuum row is a sum over allocations of the
labelled source tuple to its mixed children. The ordinary child uses the
sampled input at the same shell. Each marked child has its own Taylor
factorial and the coefficient retains the global factorial
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningVacuumTerm_taylorReadout_eq_mixedChildren_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (M : (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E)
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) :
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .fastBlack
    let S := Finset.univ.filter (fun owner : Fin m → Fin (r + 1) =>
      ∀ i, i ∈ M.val ↔ ∃ l, owner l = i)
    ∃ count : S → Fin (r + 1) → ℕ,
      ∃ labels : ∀ (owner : S) (i : Fin (r + 1)),
        Fin (count owner i) ≃ {l : Fin m // owner.val l = i},
      ∀ z : Fin (q + q) → JetLeg × (ℤ × ℤ),
        let y := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
          (fun i => (Fin.cast d.vacuum i).elim0)
        let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value z
        let B := ∑ S' ∈ wickSpanningTrees (V := Fin (r + 1)),
          ∑ h ∈ compatibleContractionHistories S'.toList d.family.blackVertex d.family.whiteVertex,
            renormalizedVertexBBFChannel d.family C S' h
        coefficientRgSourceTaylorReadout
          (fun A => sourceRGRunningVacuumTerm D g H V
            (coefficientRgFirstStepSourceField w D.shell.p) j A ⟨r, d, M, z⟩) e =
          ((m.factorial : ℂ)⁻¹) * (((r + 1).factorial : ℂ)⁻¹ *
            (jetKernelOneStepDatumNormalization d.family * B)) *
            ∑ owner : S, ∏ i, ((count owner i).factorial : ℂ) *
              sourceRGMixedRunningChild D g H V w j (d.mask i)
                (fun l => (y ((d.family.words i).get l)).1)
                (fun l => (y ((d.family.words i).get l)).2)
                (fun l => (e (labels owner i l).val).val) := by
  intro q S
  choose count labels hDerivative using fun (owner : S) i =>
    sourceRGRunningAllocatedDerivative_eq_factorial_mul_of_analytic D g H V w j hAnalytic M.val
      owner.val (Finset.mem_filter.mp owner.property).2 e i
  refine ⟨count, labels, ?_⟩
  intro z y C B
  rw [sourceRGRunningVacuumTerm_taylorReadout_eq_sourceAllocations D g H V
    (coefficientRgFirstStepSourceField w D.shell.p) (coefficientRgFirstStepSourceField_zero w _ E)
    j ⟨r, d, M, z⟩ e hAnalytic]
  rw [← Finset.sum_coe_sort S]
  apply congrArg (fun z : ℂ =>
    ((m.factorial : ℂ)⁻¹) * (((r + 1).factorial : ℂ)⁻¹ *
      (jetKernelOneStepDatumNormalization d.family * B)) * z)
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ M.val <;>
    simpa only [sourceRGRawMaskedInput, hi, ite_true, ite_false] using
      hDerivative owner i
        (fun l => (y ((d.family.words i).get l)).1)
        (fun l => (y ((d.family.words i).get l)).2) (d.mask i)

end TiltedIsing.Impl.RG

end
