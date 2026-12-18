-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickTaylor
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialAllocatedDerivative
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Tactic

/-! # Signed source allocations on the compensated running field -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Topology

private theorem tupleReadout_eq_of_analytic_restriction
    (G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    {E : Finset CoefficientRgEdge} (hA : AnalyticAt ℂ (G E) 0)
    (hRes : ∀ {F} (hFE : F ⊆ E) A, G E (coefficientRgSourceExtend hFE A) = G F A)
    {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (G E) e := by
  let F := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hFE : F ⊆ E := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (e i).property
  let e₀ (i : Fin m) : F := ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨r, hr, hBall⟩ := hA.exists_ball_analyticOnNhd
  exact coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo F E) Metric.isOpen_ball (Metric.mem_ball_self hr)
    hBall.contDiffOn_of_completeSpace (Eventually.of_forall fun A => (hRes hFE A).symm)
    e₀ e (fun i => coefficientRgSourceExtendTo_single hFE (e₀ i))

/-- The labelled Taylor coefficient of one signed Wick term allocates
each source slot to exactly one child. This applies to a source field
compatible with extension by zero, including the native endpoint after
the UV covariance correction. The child factorial cancels its Taylor
normalization. Distinct slots can carry the same edge (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceRGOutgoingWickTerm_readout_eq_allocations_of_restriction
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (input : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    {E : Finset CoefficientRgEdge}
    (hRes : ∀ {F} (hFE : F ⊆ E) A, input E (coefficientRgSourceExtend hFE A) = input F A)
    (hA : ∀ n a x, AnalyticAt ℂ (fun t => input E t n a x) 0)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (e : Fin m → E) :
    ∃ labels : ∀ (owner : Fin m → Fin (r + 1)) i,
      Fin (Fintype.card {k : Fin m // owner k = i}) ≃ {k : Fin m // owner k = i},
    ∀ (a : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
      (π : Equiv.Perm (Fin d.external)) (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ))
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex),
      let X := jetKernelOneStepOccurrences z (a ∘ π) (x ∘ π)
      let B := jetKernelOneStepDatumNormalization d.family *
        renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value z) h.1.val h.2.val
      coefficientRgSourceTaylorReadout
        (fun t => sourceRGOutgoingWickTerm g d (fun _ => input E t) a x (π, z, h)) e =
        ((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
          ((m.factorial : ℂ)⁻¹ * B * ∑ owner, ∏ i,
            ((Fintype.card {k : Fin m // owner k = i}).factorial : ℂ) *
              coefficientRgSourceTupleReadout
                (fun F t => sourceRGRawMaskedInput d.family d.mask (fun _ => input F t) i
                  (fun l => (X ((d.family.words i).get l)).1) (fun l => (X ((d.family.words i).get l)).2))
                (fun l => (e (labels owner i l).val).val)) := by
  classical
  let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (e i) 1
  have hEnum (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :
      ∃ k, ∃ l : Fin k ≃ {k : Fin m // owner k = i},
        sourceAllocatedDirections owner v i = List.ofFn (fun j => v (l j).val) := by
    obtain ⟨k, l, hl⟩ := sourceAllocatedDirections_exists_enumeration owner i
    exact ⟨k, l, hl v⟩
  choose count labels hLabels using hEnum
  have hCount : count = fun owner i => Fintype.card {k : Fin m // owner k = i} := by
    funext owner i
    simpa only [Fintype.card_fin] using Fintype.card_congr (labels owner i)
  subst count
  refine ⟨labels, ?_⟩
  intro a x π z h X B
  let child (F : Finset CoefficientRgEdge) (i : Fin (r + 1)) (t : CoefficientRgFiniteSource F) :=
    sourceRGRawMaskedInput d.family d.mask (fun _ => input F t) i
      (fun l => (X ((d.family.words i).get l)).1) (fun l => (X ((d.family.words i).get l)).2)
  have hChild (i : Fin (r + 1)) : AnalyticAt ℂ (child E i) 0 := by
    unfold child sourceRGRawMaskedInput
    split_ifs
    · exact hA _ _ _
    · exact analyticAt_const
  let c : ℂ := ((d.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))
  have he : (fun t => sourceRGOutgoingWickTerm g d (fun _ => input E t) a x (π, z, h)) =
      fun t => (c * B) • ∏ i, child E i t := by
    funext t
    let D := jetKernelOneStepDatumNormalization d.family
    let C := renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g.value z) h.1.val h.2.val
    change c * (D * ((∏ i, child E i t) * C)) = (c * (D * C)) * (∏ i, child E i t)
    ac_rfl
  unfold coefficientRgSourceTaylorReadout
  rw [he, iteratedFDeriv_const_smul_apply'
    (Finset.univ.analyticAt_fun_prod (fun i _ => hChild i)).contDiffAt]
  change (m.factorial : ℂ)⁻¹ * ((c * B) * iteratedFDeriv ℂ m (fun t => ∏ i, child E i t) 0 v) = _
  rw [iteratedFDeriv_prod_eq_sourceAllocations _ hChild]
  calc
    _ = c * ((m.factorial : ℂ)⁻¹ * B * ∑ owner, ∏ i,
        sourceDirectionalDerivative (sourceAllocatedDirections owner v i) (child E i) 0) := by ring
    _ = _ := by
      apply congrArg (fun t : ℂ => c * ((m.factorial : ℂ)⁻¹ * B * t))
      apply Finset.sum_congr rfl
      intro owner _
      apply Finset.prod_congr rfl
      intro i _
      rw [hLabels owner i, sourceDirectionalDerivative_ofFn (hChild i)]
      let f (l : Fin (Fintype.card {k : Fin m // owner k = i})) := e (labels owner i l).val
      have hRestrict {F} (hFE : F ⊆ E) (t : CoefficientRgFiniteSource F) :
          child E i (coefficientRgSourceExtend hFE t) = child F i t := by
        simp only [child, hRes hFE t]
      rw [show (fun l => (e (labels owner i l).val).val) = Subtype.val ∘ f from rfl,
        tupleReadout_eq_of_analytic_restriction (fun F => child F i) (hChild i) hRestrict f]
      unfold coefficientRgSourceTaylorReadout
      have hFactorial :
          ((Fintype.card {k : Fin m // owner k = i}).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← mul_assoc, mul_inv_cancel₀ hFactorial, one_mul]

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The actual input to a native sourced shell. Its ordinary part is the
prescribed sampled history and its marked part starts after the UV
covariance correction. -/
@[expose] noncomputable def runningSourceInput (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) : SourceRGRawKernel :=
  sourceRGRawAdd (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value
    (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j A)

/-- Extension by zero preserves the full incoming native field at every
shell, so the allocation formula reads each child on its own support. -/
theorem runningSourceInput_extend (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) {E G : Finset CoefficientRgEdge} (hEG : E ⊆ G) (A : CoefficientRgFiniteSource E) :
    T.runningSourceInput j G (coefficientRgSourceExtend hEG A) = T.runningSourceInput j E A := by
  unfold runningSourceInput
  rw [sourceRGSourceFieldDifference_comp T.native T.shells T.prescription T.compensated
    _ _ (coefficientRgSourceExtend hEG) (T.sourceField_extend hEG) j A]

/-- The empty source allocation is the actual ordinary input on the same
native history. -/
theorem runningSourceInput_zero (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (E : Finset CoefficientRgEdge) :
    T.runningSourceInput j E 0 =
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value := by
  unfold runningSourceInput
  rw [sourceRGSourceFieldDifference_zero _ _ _ _ _ (T.sourceField_zero E) j]
  funext n a x
  exact add_zero _

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
