-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarFibre
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import Mathlib.Tactic

/-! # Orientation of the signed periodized running word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private def sampledPlanarLiftPerm (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ}
    (x : Fin n → Q[Γ]) (σ : Equiv.Perm (Fin n)) :
    {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i} ≃
      {z : Fin n → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = (x ∘ σ) i} where
  toFun z := ⟨z.val ∘ σ, fun i => z.property (σ i)⟩
  invFun z := ⟨z.val ∘ σ.symm, fun i => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using z.property (σ.symm i)⟩
  left_inv z := Subtype.ext (funext fun i => by simp)
  right_inv z := Subtype.ext (funext fun i => by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Permuting the outgoing word transports every absolute lift and its
phase along the same permutation. The fixed source amplitude is unchanged. -/
theorem hmsosSampledFiniteMixed_planarWord_perm_of_exteriorField
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    (hExt : SourceRGRawExteriorField (sourceRGSourceFieldDifference D shells H V₀
      (coefficientRgFirstStepSourceField kernel D.shell.p) j a))
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (f : {n : ℕ // 2 ≤ n}) (α : Fin f.val → JetLeg) (x : Fin f.val → Q[Γ])
    (σ : Equiv.Perm (Fin f.val)) :
    hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j a Γ
        (hmsosSampledFiniteMixed_liftPhase τ) ⟨f, fun i => (α (σ i), x (σ i))⟩ =
      (σ.sign : ℂ) * hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j a Γ
        (hmsosSampledFiniteMixed_liftPhase τ) ⟨f, fun i => (α i, x i)⟩ := by
  rw [hmsosSampledFiniteMixed_planarWord_eq_positionLifts,
    hmsosSampledFiniteMixed_planarWord_eq_positionLifts]
  dsimp only [hmsosSampledShell_absolutePeriodization]
  let χ (u : JetLeg) := if u.1.val % 2 = 0 then
    (τ (infraredLabelFlavor u.1))⁻¹ else τ (infraredLabelFlavor u.1)
  let δ := sourceRGSourceFieldDifference D shells H V₀
    (coefficientRgFirstStepSourceField kernel D.shell.p) j a
  let e := sampledPlanarLiftPerm Γ x σ
  let g (z : {z : Fin f.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = (x ∘ σ) i}) :=
    δ f.val (α ∘ σ) z.val * ∏ i, χ (α (σ i)) (z.val i)
  let h (z : {z : Fin f.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}) :=
    δ f.val α z.val * ∏ i, χ (α i) (z.val i)
  change (f.val.factorial : ℂ)⁻¹ * (∑' z, g z) =
    (σ.sign : ℂ) * ((f.val.factorial : ℂ)⁻¹ * ∑' z, h z)
  rw [← e.tsum_eq g]
  have hPhase (z : {z : Fin f.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}) :
      g (e z) = (σ.sign : ℂ) * h z := by
    change δ f.val (α ∘ σ) (z.val ∘ σ) * (∏ i, χ (α (σ i)) (z.val (σ i))) =
      (σ.sign : ℂ) * (δ f.val α z.val * ∏ i, χ (α i) (z.val i))
    rw [(show δ f.val (α ∘ σ) (z.val ∘ σ) = (σ.sign : ℂ) * δ f.val α z.val
      from hExt.1 f.val α z.val σ), Equiv.prod_comp σ (fun i => χ (α i) (z.val i)), mul_assoc]
  simp_rw [hPhase, tsum_mul_left]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The planar running word is fixed by the measured exterior projection.
The initial charge test holds for the physical moving kernel and
the exact signed recursion propagates the exterior sign. -/
theorem hmsosSampledFiniteMixed_planarWord_alternating_of_balancedKernel
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (hKernel : ∀ S, ¬ InitialEndpointBalancedSupport S → ∀ m, kernel S m = 0)
    (j : ℕ) {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (d : ℕ) :
    let P (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j a Γ
        (hmsosSampledFiniteMixed_liftPhase τ) (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    hmsosSampledShell_alternatingAbsoluteRow Γ P = P := by
  intro P
  have hExt := sourceRGSourceFieldDifference_exteriorField_of_initial D shells H V₀
    (coefficientRgFirstStepSourceField kernel D.shell.p)
    (fun a => coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports kernel D.shell.p a hKernel)
    j a
  funext q
  rcases q with ⟨k, x⟩
  let f := 2 * (k.val + 1)
  have hperm (σ : Equiv.Perm (Fin f)) :
      P ⟨k, x ∘ σ⟩ = (σ.sign : ℂ) * P ⟨k, x⟩ :=
    hmsosSampledFiniteMixed_planarWord_perm_of_exteriorField D shells H V₀ kernel j a hExt Γ τ
      ⟨f, by dsimp only [f]; omega⟩ (fun i => (x i).1) (fun i => (x i).2) σ
  have hsign (σ : Equiv.Perm (Fin f)) : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or σ.sign with he | he <;> simp [he]
  change (f.factorial : ℂ)⁻¹ * (∑ σ : Equiv.Perm (Fin f), (σ.sign : ℂ) * P ⟨k, x ∘ σ⟩) =
    P ⟨k, x⟩
  simp only [hperm, ← mul_assoc, hsign, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero f)), one_mul]

end TiltedIsing.Impl.Transfer

end
