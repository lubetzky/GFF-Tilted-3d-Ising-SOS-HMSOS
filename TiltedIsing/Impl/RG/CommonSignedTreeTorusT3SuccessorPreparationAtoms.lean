-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparedWords
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion
import Mathlib.Tactic

/-! # Forward finite preparation of inherited and kinetic atoms -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Filter Grassmann Lozenge Weak51
open scoped Topology

variable {T : RGTorusShape} {E : Finset CoefficientRgEdge}

/-- The finite inherited addresses and the actual diagonal kinetic
insertions. The latter are absent at depth zero. -/
abbrev PreparedAtom (n k : ℕ) (I : Type*) :=
  I ⊕ {_i : Fin n // k ≠ 0}

/-- The prepared exterior degree, leaving the inherited index unchanged. -/
@[expose] def preparedAtomDegree {n k : ℕ} {I : Type*} (degree : I → ℕ) :
    PreparedAtom n k I → ℕ
  | .inl i => degree i
  | .inr _ => 2

/-- The forward field substitution in each inherited slot. A kinetic pair
starts in the incoming Fourier coordinates of the kinetic subtraction. -/
@[expose] noncomputable def preparedAtomWord (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) {I : Type*} (degree : I → ℕ)
    (v : (i : I) → Fin (degree i) → GeneratorSpace G.modes) :
    (h : PreparedAtom G.modes k I) → Fin (preparedAtomDegree degree h) → GeneratorSpace G.modes
  | .inl i => fun s => physicalT3PreparationFieldMap G k z
      (G.projection (physicalNativeShellChart A) k (v i s))
  | .inr j => physicalT3PreparationFieldMap G k z ∘
      Fin.cons (blackVector j.val) (fun _ => whiteVector j.val)

/-- The inherited amplitude is unchanged by the field substitution. The
kinetic amplitude is the signed diagonal matrix entry. -/
@[expose] noncomputable def preparedAtomAmplitude (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ)
    {I : Type*} (c : I → ℂ) : PreparedAtom G.modes k I → ℂ
  | .inl i => c i
  | .inr j => kineticSubtraction G A V k j.val j.val

private theorem kineticWord_eq_pair {n : ℕ} (j : Fin n) :
    ExteriorAlgebra.ιMulti ℂ 2 (Fin.cons (blackVector j) (fun _ => whiteVector j)) = pair j j := by
  rw [ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ, pair, psiB, psiW, blackVector, whiteVector]

private theorem connected_fixedByProjection (G : CoefficientRgSampledPhysicalGrid T)
    (P : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes)
    (Y : Algebra G.modes) (hY : ExteriorAlgebra.map P Y = Y) :
    ExteriorAlgebra.map P (connected G Y) = connected G Y := by
  unfold connected
  rw [finiteVolumeConnectedInteraction_map, map_smul, hY]

/-- Forward preparation of an inherited connected sum with the genuine
signed kinetic insertions. This compares the full exterior polynomials
pointwise, before taking any exterior coordinate or Taylor coefficient. -/
theorem preparedInteraction_eq_sum_of_connectedAtoms
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E) {I : Type*} [Fintype I]
    (degree : I → ℕ) (v : (i : I) → Fin (degree i) → GeneratorSpace G.modes)
    (c : I → ℂ)
    (hUV : k = 0 → ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
      (Z X) = Z X)
    (hRows : connected G (moment G A V Z k X) =
      ∑ i, c i • ExteriorAlgebra.ιMulti ℂ (degree i) (v i)) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    preparedInteraction G A V Z k X =
      ∑ h : PreparedAtom G.modes k I, preparedAtomAmplitude G A V k c h •
        ExteriorAlgebra.ιMulti ℂ (preparedAtomDegree degree h) (preparedAtomWord G A k z degree v h)
    := by
  intro z
  let P := G.projection (physicalNativeShellChart A) k
  let F := ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z)
  have hY : ExteriorAlgebra.map P (moment G A V Z k X) = moment G A V Z k X := by
    cases k with
    | zero => exact hUV rfl
    | succ j => exact moment_succ_fixedByProjection G A V Z j X
  have hC := connected_fixedByProjection G P _ hY
  have hInherited :
      (∑ i : I, preparedAtomAmplitude G A V k c (.inl i) •
        ExteriorAlgebra.ιMulti ℂ (preparedAtomDegree degree (.inl i))
          (preparedAtomWord G A k z degree v (.inl i))) =
      F (connected G (moment G A V Z k X)) := by
    conv_rhs => rw [← hC, hRows]
    simp only [F, map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti,
      preparedAtomAmplitude, preparedAtomDegree, preparedAtomWord, Function.comp_def, P]
    rfl
  rw [Fintype.sum_sum_type, hInherited]
  by_cases hk : k = 0
  · have hEmpty : IsEmpty {_i : Fin G.modes // k ≠ 0} := ⟨fun j => j.property hk⟩
    rw [Fintype.sum_empty, add_zero]
    simp [preparedInteraction, hk, F, physicalT3PreparationFieldMap, ExteriorAlgebra.map_id]
  · have hWord (j : Fin G.modes) :
        ExteriorAlgebra.ιMulti ℂ 2 (physicalT3PreparationFieldMap G k z ∘
          Fin.cons (blackVector j) (fun _ => whiteVector j)) = F (pair j j) := by
      calc
        _ = F (ExteriorAlgebra.ιMulti ℂ 2 (Fin.cons (blackVector j) (fun _ => whiteVector j))) :=
          (ExteriorAlgebra.map_apply_ιMulti _ _).symm
        _ = _ := congrArg F (kineticWord_eq_pair j)
    have hKin :
        (∑ j : {_i : Fin G.modes // k ≠ 0}, preparedAtomAmplitude G A V k c (.inr j) •
          ExteriorAlgebra.ιMulti ℂ (preparedAtomDegree degree (.inr j))
            (preparedAtomWord G A k z degree v (.inr j))) =
          F (bilinearForm G.modes (kineticSubtraction G A V k)) := by
      calc
        _ = ∑ j : {_i : Fin G.modes // k ≠ 0}, kineticSubtraction G A V k j.val j.val •
              F (pair j.val j.val) :=
          Finset.sum_congr rfl fun j _ => congrArg (fun t : Algebra G.modes =>
            kineticSubtraction G A V k j.val j.val • t) (hWord j.val)
        _ = _ := by
          rw [← Finset.sum_subtype Finset.univ (fun _ => iff_of_true (Finset.mem_univ _) hk)
            (fun j : Fin G.modes => kineticSubtraction G A V k j j • F (pair j j))]
          simp only [bilinearForm, map_sum, map_smul]
          apply Finset.sum_congr rfl
          intro i _
          symm
          apply Finset.sum_eq_single i
          · intro j _ hj
            simp [kineticSubtraction, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
          · simp
    rw [hKin]
    simp [preparedInteraction, hk, F, physicalT3PreparationFieldMap, fieldMap, z, map_add]

private theorem taylorReadout_const_mul {m : ℕ} (w : Fin m → E)
    (f : CoefficientRgFiniteSource E → ℂ) (a : ℂ) (hf : ContDiffAt ℂ m f 0) :
    coefficientRgSourceTaylorReadout (fun X => a * f X) w =
      coefficientRgSourceTaylorReadout f w * a := by
  unfold coefficientRgSourceTaylorReadout
  change _ * iteratedFDeriv ℂ m (fun X => a • f X) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' hf, smul_apply, smul_eq_mul]
  ring

/-- Shared ordered Taylor readout of a forward finite connected atom
presentation on a neighbourhood of zero. The constant kinetic
amplitudes contribute exactly in the empty source word. -/
theorem preparedInteractionReadout_eq_sum_of_connectedAtoms
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) {I : Type*} [Fintype I]
    (degree : I → ℕ) (v : (i : I) → Fin (degree i) → GeneratorSpace G.modes)
    (c : CoefficientRgFiniteSource E → I → ℂ)
    {m : ℕ} (w : Fin m → E) (J : Finset (Fin (2 * G.modes)))
    (hc : ∀ i, ContDiffAt ℂ m (fun X => c X i) 0)
    (hRows : ∀ᶠ X in 𝓝 0,
      (k = 0 → ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0) (Z X) = Z X) ∧
      connected G (moment G A V Z k X) = ∑ i, c X i • ExteriorAlgebra.ιMulti ℂ (degree i) (v i)) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    physicalT3PreparedInteractionReadout (preparedInteraction G A V Z k) w J =
      ∑ h : PreparedAtom G.modes k I,
        coefficientRgSourceTaylorReadout (fun X => preparedAtomAmplitude G A V k (c X) h) w *
          (monomialBasis G.modes).coord J
            (ExteriorAlgebra.ιMulti ℂ (preparedAtomDegree degree h)
              (preparedAtomWord G A k z degree v h)) := by
  intro z
  let a (h : PreparedAtom G.modes k I) (X : CoefficientRgFiniteSource E) :=
    preparedAtomAmplitude G A V k (c X) h
  let b (h : PreparedAtom G.modes k I) :=
    (monomialBasis G.modes).coord J (ExteriorAlgebra.ιMulti ℂ (preparedAtomDegree degree h)
      (preparedAtomWord G A k z degree v h))
  have ha (h) : ContDiffAt ℂ m (a h) 0 := by
    cases h with
    | inl i => exact hc i
    | inr j => exact contDiffAt_const
  have hEq : (fun X => (monomialBasis G.modes).coord J (preparedInteraction G A V Z k X))
      =ᶠ[𝓝 0] fun X => ∑ h, b h * a h X := by
    filter_upwards [hRows] with X hX
    rw [preparedInteraction_eq_sum_of_connectedAtoms G A V Z k X degree v (c X) hX.1 hX.2,
      map_sum]
    simp only [map_smul, smul_eq_mul, a, b, z, mul_comm]
  unfold physicalT3PreparedInteractionReadout
  have hTaylor : coefficientRgSourceTaylorReadout
      (fun X => (monomialBasis G.modes).coord J (preparedInteraction G A V Z k X)) w =
      coefficientRgSourceTaylorReadout (fun X => ∑ h, b h * a h X) w := by
    unfold coefficientRgSourceTaylorReadout
    rw [(hEq.iteratedFDeriv ℂ m).eq_of_nhds]
  rw [hTaylor]
  have hSum : coefficientRgSourceTaylorReadout (fun X => ∑ h, b h * a h X) w =
      ∑ h, coefficientRgSourceTaylorReadout (fun X => b h * a h X) w := by
    unfold coefficientRgSourceTaylorReadout
    have hDiff (h : PreparedAtom G.modes k I) :
        ContDiffAt ℂ m (fun X => b h * a h X) 0 := (ha h).const_smul (b h)
    rw [iteratedFDeriv_fun_sum_apply (fun h _ => hDiff h)]
    simp only [sum_apply, Finset.mul_sum]
  rw [hSum]
  exact Finset.sum_congr rfl fun h _ => taylorReadout_const_mul w (a h) (b h) (ha h)

/-- An actual kinetic insertion contributes at source order zero and is
constant in all labelled source directions. -/
theorem preparedKineticAtom_taylorReadout {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (j : {_i : Fin G.modes // k ≠ 0})
    {m : ℕ} (w : Fin m → E) :
    coefficientRgSourceTaylorReadout (fun _ => kineticSubtraction G A V k j.val j.val) w =
      if m = 0 then kineticSubtraction G A V k j.val j.val else 0 := by
  cases m with
  | zero => simp [coefficientRgSourceTaylorReadout, iteratedFDeriv_zero_apply]
  | succ m => simp [coefficientRgSourceTaylorReadout,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
