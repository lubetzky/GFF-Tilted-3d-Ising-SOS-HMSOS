-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedFrameReserve
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import Mathlib.Tactic

/-! # Convergence of the planar endpoint orders in the mixed comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Wick budget on a given planar word yields absolute
summability of its exact incoming connected orders, including the
connected factorial for higher arities (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarRawOrder_norm_summable_of_ordinaryWickBudget
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {E : Finset CoefficientRgEdge}
    (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {ζ : ℂ} (hζ : ζ ≠ 0) (R : NNReal)
    (h : SourceRGOrdinaryWickWordBudget g input ρ s ζ R)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    Summable (fun r => ‖hmsosSampledShell_planarRawOrder g (input 0) r n α x‖) := by
  classical
  let labels {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : JetLeg :=
    if h : d.external = n then α (Fin.cast h i) else (0, JetMultiIndex.zero)
  let sites {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin d.external) : ℤ × ℤ :=
    if h : d.external = n then x (Fin.cast h i) else 0
  let mass {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :=
    sourceRGOutgoingWickBasisMass g d input (labels d) (sites d) ρ s ζ R 0
  let C := ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (n / 2)‖ *
    (s ^ jetWordOrder α / (n.factorial : ℝ))
  have hC : 0 < C := by
    have hN : 0 < ‖ζ⁻¹ ^ (n / 2)‖ := norm_pos_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ))
    dsimp only [C]
    positivity
  let row (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) := ((r + 2).factorial : ℂ)⁻¹ *
    sourceRGRawColorContraction g (r + 2) d (fun _ => input 0) n α x
  have hMass (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) :
      ‖row r d‖ ≤ C⁻¹ * mass d := by
    by_cases hd : d.external = n
    · subst n
      let f (u : SourceRGOutgoingWickIndex d) :=
        sourceRGOutgoingWickTerm g d (fun _ => input 0) α x u
      have hf : Summable (fun u => ‖f u‖) := h.1 d α x
      have hsigned := sourceRGRawColorContraction_hasSum_of_wickRows g d (fun _ => input 0) α x hf
      have he : mass d = C * ‖((r + 2).factorial : ℂ)⁻¹‖ * (∑' u, ‖f u‖) := by
        let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
        let P := Equiv.Perm (Fin d.external)
        let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
        let e : (H × P × Z) ≃ SourceRGOutgoingWickIndex d :=
          { toFun := fun u => (u.2.1, u.2.2, u.1)
            invFun := fun u => (u.2.2, u.1, u.2.1)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have he' : (∑ h : H, ∑ π : P, ∑' z : Z, ‖f (π, z, h)‖) = ∑' u, ‖f u‖ := by
          rw [← e.tsum_eq (fun u => ‖f u‖)]
          have hm := e.summable_iff.mpr hf
          change _ = ∑' u, ((fun u => ‖f u‖) ∘ e) u
          rw [hm.tsum_prod, tsum_fintype]
          apply Finset.sum_congr rfl
          intro v _
          rw [(hm.prod_factor v).tsum_prod, tsum_fintype]
          rfl
        have hlabels : labels d = α := by
          funext i
          change (if h : d.external = d.external then α (Fin.cast h i) else _) = α i
          rw [dite_eq_left rfl]
          rfl
        have hsites : sites d = x := by
          funext i
          change (if h : d.external = d.external then x (Fin.cast h i) else _) = x i
          rw [dite_eq_left rfl]
          rfl
        change sourceRGOutgoingWickBasisMass g d input (labels d) (sites d) ρ s ζ R 0 = _
        rw [hlabels, hsites]
        unfold sourceRGOutgoingWickBasisMass
        simp only [coefficientRgSourceTaylorReadout_zero_order, Fintype.sum_unique, pow_zero, mul_one]
        change (_ * (∑ h : H, ∑ π : P, ∑' z : Z, ‖f (π, z, h)‖)) = _
        rw [he']
        dsimp only [C]
        ring
      dsimp only [row]
      rw [he, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← hsigned.tsum_eq]
      exact norm_tsum_le_tsum_norm hf
    · have hz' : sourceRGRawColorContraction g (r + 2) d (fun _ => input 0) n α x = 0 := by
        unfold sourceRGRawColorContraction sourceRGRawSector
        exact dite_eq_right (Ne.symm hd)
      have hz : row r d = 0 := by
        dsimp only [row]
        rw [hz', mul_zero]
      rw [hz, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hC.le) (by unfold mass sourceRGOutgoingWickBasisMass; positivity)
  have hAll : Summable (fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) => ‖row u.1 u.2‖) :=
    ((h.2 n α x).2.mul_left C⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => hMass u.1 u.2)
  have horders := (summable_sigma_of_nonneg (fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
    norm_nonneg (row u.1 u.2))).mp hAll
  apply (summable_nat_add_iff 1).mp
  exact horders.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r =>
    norm_tsum_le_tsum_norm (horders.1 r))

set_option backward.isDefEq.respectTransparency false in
/-- Once the lifted increment is absolutely summable jointly, only the
ordinary endpoint needs a separate convergence estimate. At each lift
the nonzero field normalization and twist phase recover the unscaled
difference of the two raw orders (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_planarOrderSummability_of_ordinary_and_joint
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ ν z, ‖τ ν z‖ = 1)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    (d j : ℕ) (hζ : H.normalization j ≠ 0) :
    let O := (sourceRGSourceFreeInput D shells H V₀ j).value
    (∀ n (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      Summable (fun r => hmsosSampledShell_planarRawOrder (sourceRGPairing D shells j) O r n α x)) →
    (∀ q : HmsosSampledShellAbsoluteWord Γ d,
      let F := hmsosSampledShell_projectRunningWord Γ ⁻¹' {hmsosSampledFiniteMixed_toQuotientWord Γ q}
      Summable (fun u : F × ℕ => ‖hmsosSampledFiniteMixed_planarOrderLift D shells H V₀ kernel
        τ a j u.2 u.1.val‖)) →
    HmsosSampledFiniteMixedPlanarOrderSummabilityAt D shells H V₀ kernel Γ τ a d j := by
  intro O hOrd hJoint q F f
  have hjoint := hJoint q
  change Summable (fun u : F × ℕ => ‖hmsosSampledFiniteMixed_planarOrderLift D shells H V₀ kernel
    τ a j u.2 u.1.val‖) at hjoint
  refine ⟨fun z => ?_, hjoint⟩
  let δ := sourceRGSourceFieldDifference D shells H V₀
    (coefficientRgFirstStepSourceField kernel D.shell.p) j a
  have ho : Summable (fun r => f r O z) := hOrd z.val.1.val _ _
  have hp : hmsosSampledFiniteMixed_liftPhase τ z.val ≠ 0 := by
    intro hp
    simpa only [hp, norm_zero, zero_ne_one] using hmsosSampledFiniteMixed_liftPhase_norm τ hτ z.val
  let C := hmsosSampledFiniteMixed_liftPhase τ z.val * (z.val.1.val.factorial : ℂ)⁻¹ *
    (H.normalization j)⁻¹ ^ (z.val.1.val / 2)
  have hC : C ≠ 0 := by
    have hn : (z.val.1.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    exact mul_ne_zero (mul_ne_zero hp (inv_ne_zero hn)) (pow_ne_zero _ (inv_ne_zero hζ))
  have hf : Summable (fun r => C * (f r (sourceRGRawAdd O δ) z - f r O z)) :=
    (hjoint.prod_factor z).of_norm
  have hdiff := (summable_mul_left_iff hC).mp hf
  refine ⟨?_, ho⟩
  simpa only [sub_add_cancel] using hdiff.add ho

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Wick budget at the same sampled input and the joint
summability of its lifted marked difference supply the planar Fubini
premise of the stopped comparison. The zero-source row is read at
zero amplitude in the actual sampled input. -/
theorem hmsosSampledFiniteMixed_planarOrderSummability_of_ordinaryWickBudget_and_joint
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ ν z, ‖τ ν z‖ = 1)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    (d j : ℕ) (hζ : H.normalization j ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (R : NNReal) :
    let O := (sourceRGSourceFreeInput D shells H V₀ j).value
    let δ := sourceRGSourceFieldDifference D shells H V₀
      (coefficientRgFirstStepSourceField kernel D.shell.p) (F := E) j
    SourceRGOrdinaryWickWordBudget (sourceRGPairing D shells j)
      (fun t => sourceRGRawAdd O (δ t)) ρ (infraredScale D.shell j) (H.normalization j) R →
    (∀ q : HmsosSampledShellAbsoluteWord Γ d,
      let F := hmsosSampledShell_projectRunningWord Γ ⁻¹' {hmsosSampledFiniteMixed_toQuotientWord Γ q}
      Summable (fun u : F × ℕ => ‖hmsosSampledFiniteMixed_planarOrderLift D shells H V₀ kernel
        τ a j u.2 u.1.val‖)) →
    HmsosSampledFiniteMixedPlanarOrderSummabilityAt D shells H V₀ kernel Γ τ a d j := by
  intro O δ hWick hJoint
  refine hmsosSampledFiniteMixed_planarOrderSummability_of_ordinary_and_joint D shells H V₀ kernel
    Γ τ hτ a d j hζ (fun n α x => ?_) hJoint
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hz : δ 0 = fun _ _ _ => 0 := sourceRGSourceFieldDifference_zero D shells H V₀ _
    (coefficientRgFirstStepSourceField_zero kernel D.shell.p E) j
  have hInput : sourceRGRawAdd O (δ 0) = O := by
    rw [hz]
    funext n α x
    exact add_zero _
  simpa only [hInput] using
    (hmsosSampledShell_planarRawOrder_norm_summable_of_ordinaryWickBudget
      (sourceRGPairing D shells j) (fun t => sourceRGRawAdd O (δ t)) hρ hs hζ R hWick n α x).of_norm

end TiltedIsing.Impl.Transfer

end
