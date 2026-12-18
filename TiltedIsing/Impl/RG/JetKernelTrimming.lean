-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
public import TiltedIsing.Impl.RG.JetKernelTrimCoefficients
import Mathlib.Tactic

/-!
# Sampling Taylor trimming on full jet kernels

§5.4.1 [`sec:infrared-scales`]. The map retains already irrelevant
sectors and adds the ordered Taylor coefficients, restores covariance,
and antisymmetrizes. The quartic telescope is used on every label word;
its diagonal term vanishes on repeated labels by exterior projection.
The low-form identity and quantitative estimate are separate analytic
claims; the algebraic carrier construction does not assert them.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The relative coefficient family of the genuine Taylor remainders.
Only the second-derivative quadratic and first-derivative quartic
output sectors occur. -/
@[expose] noncomputable def JetKernel.trimRelativeCoefficients
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ) :
    (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ
  | 1, a, x => if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
      K.quadraticTrimCoefficient D k a (x.val 1) else 0
  | 3, a, x => if jetIrrelevantWord a ∧ jetWordOrder a = 1 then
      K.quarticTrimCoefficient D k a x.val else 0
  | _, _, _ => 0

/-- The restored Taylor-remainder kernel is irrelevant by support. -/
theorem JetKernel.trimRemainder_isIrrelevant {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (D : InfraredShellData) (k : ℕ) :
    (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).IsIrrelevant := by
  apply JetKernel.ofRelative_isIrrelevant
  intro n a x ha
  rcases n with _ | _ | _ | _ | n <;>
    simp only [trimRelativeCoefficients]
  all_goals simp only [ha, false_and, ite_false]

/-- The trimming map on full unpinned jet kernels. Reduction is part
of this map, so its image belongs to the reduced irrelevant carrier. -/
@[expose] noncomputable def JetKernel.trim {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (D : InfraredShellData) (k : ℕ) : JetKernel p :=
  K.retainIrrelevant.add (JetKernel.ofRelative p (K.trimRelativeCoefficients D k))

/-- Sums of irrelevant full kernels are irrelevant. -/
theorem JetKernel.IsIrrelevant.add {p : Fin 2 → ℝ × ℝ}
    {K L : JetKernel p} (hK : K.IsIrrelevant) (hL : L.IsIrrelevant) :
    (K.add L).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a h x
    simp only [JetKernel.add, hK.1 a h x, hL.1 a h x, add_zero]
  · intro a h x
    simp only [JetKernel.add, hK.2.1 a h x, hL.2.1 a h x, add_zero]
  · intro a h x
    simp only [JetKernel.add, hK.2.2 a h x, hL.2.2 a h x, add_zero]

/-- The image clause: every trimmed full kernel is
irrelevant, before an absolute norm is taken. -/
theorem JetKernel.trim_isIrrelevant {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (D : InfraredShellData) (k : ℕ) :
    (K.trim D k).IsIrrelevant :=
  K.retainIrrelevant_isIrrelevant.add (K.trimRemainder_isIrrelevant D k)

/-- Every Taylor coefficient of an irrelevant input is zero. -/
theorem JetKernel.IsIrrelevant.trimRelativeCoefficients_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsIrrelevant)
    (D : InfraredShellData) (k n : ℕ) (a : Fin (n + 1) → JetLeg)
    (x : RGAnchoredPositionTuple n) : K.trimRelativeCoefficients D k n a x = 0 := by
  rcases n with _ | _ | _ | _ | n <;> simp only [trimRelativeCoefficients]
  all_goals simp [hK.quadraticTrimCoefficient_eq_zero, hK.quarticTrimCoefficient_eq_zero]

/-- Restoring the identically zero relative family gives the zero full
kernel, including all permutation and character factors. -/
theorem JetKernel.ofRelative_eq_zero (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (hf : ∀ n a x, f n a x = 0) : JetKernel.ofRelative p f = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  change jetAntisymmetrize (jetRestoreRelative p f) n a x = 0
  unfold jetAntisymmetrize
  have hz (π : Equiv.Perm (Fin n)) : jetRestoreRelative p f n (a ∘ π) (x ∘ π) = 0 := by
    cases n with
    | zero => rfl
    | succ n => simp [jetRestoreRelative, hf]
  simp [hz]

/-- The exact carry clause: R is the identity on
irrelevant kernels. No sampling constant occurs. -/
theorem JetKernel.IsIrrelevant.trim_eq {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) (D : InfraredShellData) (k : ℕ) :
    K.trim D k = K := by
  unfold JetKernel.trim
  rw [hK.retainIrrelevant_eq, JetKernel.ofRelative_eq_zero p _
    (hK.trimRelativeCoefficients_eq_zero D k)]
  apply JetKernel.ext_value
  funext n a x
  exact add_zero _

/-- Trimming is idempotent as a full kernel map, since its image is
irrelevant and the carry branch is exactly the identity. -/
theorem JetKernel.trim_idempotent {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (D : InfraredShellData) (k : ℕ) :
    (K.trim D k).trim D k = K.trim D k :=
  (K.trim_isIrrelevant D k).trim_eq D k

end TiltedIsing.Impl.RG
