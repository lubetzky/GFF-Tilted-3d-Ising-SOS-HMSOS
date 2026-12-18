-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCollapsedDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilGroupedDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots

import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Differential grouped by the production shell's actual data -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter
open scoped ENNReal BigOperators Topology

/-- Ordinary shell addresses grouped by the carry or the canonical
contraction datum, keeping the full ordered child tuple in each fibre. -/
abbrev PreparedShellGroup := Unit ⊕ (JetKernelOneStepCanonicalSelfIndex ⊕
  ((r : ℕ) × JetKernelOneStepColorDatum (r + 2)))

/-- The child addresses at a fixed production datum. -/
@[expose] def PreparedShellGroup.Children (I : Type) : PreparedShellGroup → Type
  | .inl _ => I
  | .inr (.inl _) => Fin 1 → I
  | .inr (.inr a) => Fin (a.1 + 2) → I

/-- The carry and contracted data partition the actual shell addresses.
A unary datum has one child and every branch keeps its ordered tuple. -/
def preparedShellGroupEquiv (I : Type) :
    ((a : PreparedShellGroup) × a.Children I) ≃ ContractIx I where
  toFun
    | ⟨.inl _, i⟩ => .inl i
    | ⟨.inr (.inl a), i⟩ => .inr (.inl (a, i 0))
    | ⟨.inr (.inr ⟨r, a⟩), i⟩ => .inr (.inr ⟨r, a, i⟩)
  invFun
    | .inl i => ⟨.inl (), i⟩
    | .inr (.inl (a, i)) => ⟨.inr (.inl a), fun _ => i⟩
    | .inr (.inr ⟨r, a, i⟩) => ⟨.inr (.inr ⟨r, a⟩), i⟩
  left_inv w := by
    rcases w with ⟨_ | (a | ⟨r, a⟩), i⟩
    · rfl
    · have hi : (fun _ : Fin 1 => i 0) = i := funext fun j =>
        congrArg i (Fin.eq_zero j).symm
      exact congrArg (fun u : Fin 1 → I => (⟨.inr (.inl a), u⟩ :
        (a : PreparedShellGroup) × a.Children I)) hi
    · rfl
  right_inv w := by rcases w with i | (⟨a, i⟩ | ⟨r, a, i⟩) <;> rfl

/-- The signed covariance and child differentials of a single grouped
datum. The carry is the uncontracted incoming differential. -/
@[expose] noncomputable def groupedShellDifferentialCoefficient
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {g : JetKernelOneStepPairingData p} {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ) (dg : JetKernelOneStepPairingData p)
    (U W : JetKernelFiniteInputSpace p Q) (c : ℂ)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    PreparedShellGroup → ℂ :=
  let coefficient {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1)) :=
    c * signedCovarianceDatumCoefficient a g dg Q.s cΓ (fun _ => U.val) (n + 2) α x +
      (∑ i : Fin (r + 1), S.vertexNormalized Q a 1
        (Function.update (fun _ => U) i W)).value (n + 2) α x
  fun a => match a with
  | .inl _ => W.val.value (n + 2) α x
  | .inr (.inl a) => coefficient a.datum
  | .inr (.inr ⟨_, a⟩) => coefficient a

/-- At a prescribed incoming shell, resumming the ordinary child tuple
pencil and differentiating gives the carry, signed covariance variation,
and ordered child replacements at the actual canonical data. A single
ordinary ball mass justifies grouping both the action and its derivative. -/
theorem hasSum_groupedShellDifferentialCoefficient_of_ball_mass
    {p : Fin 2 → ℝ × ℝ} {I E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q P : JetKernelTreeNormParameters) {g dg : JetKernelOneStepPairingData p}
    {c₁ cΓ d : ℝ} (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (θ : E → ℂ) (dθ : E →L[ℂ] ℂ) (hθ : HasFDerivAt θ dθ 0) (hθ₀ : θ 0 = 0)
    (K : I → E → JetKernel p)
    (U : E → JetKernelFiniteInputSpace p Q) (dU : E →L[ℂ] JetKernelFiniteInputSpace p Q)
    (hdU : HasFDerivAt U dU 0)
    (F : ContractIx I → E → JetKernelTreeFullSpace p P)
    (dB : E →L[ℂ] JetKernelTreeFullSpace p P)
    (hdB : HasFDerivAt (fun x => ∑' a, F a x) dB 0)
    (hCarry : ∀ i x, (F (.inl i) x).val = K i x)
    (hSelf : ∀ a i x, (F (.inr (.inl (a, i))) x).val =
      jetPropagatorMarkNormalizedDatum a.datum g dg (fun _ => K i x) 1 (θ x))
    (hBranch : ∀ r a i x, (F (.inr (.inr ⟨r, a, i⟩)) x).val =
      jetPropagatorMarkNormalizedDatum a g dg (fun j => K (i j) x) 1 (θ x))
    (R M : ℝ) (hR : 0 < R) (hf : ∀ a, DifferentiableOn ℂ (F a) (ball 0 R))
    (hm : ∀ x ∈ ball (0 : E) R, ‖θ x‖ ≤ d⁻¹ ∧
      (∑' t, (K t x).normAt Q.κ Q.ρ Q.s) < ⊤ ∧
      (U x).val = JetKernel.tsum (fun t => K t x))
    (hMass : ∀ (s : Finset (ContractIx I)) x, x ∈ ball 0 R → ∑ a ∈ s, ‖F a x‖ ≤ M)
    (v : E) (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    HasSum (groupedShellDifferentialCoefficient Q S dg (U 0) (dU v) (dθ v) n α x)
      ((dB v).val.value (n + 2) α x) := by
  let e := preparedShellGroupEquiv I
  let A (a : PreparedShellGroup) (i : a.Children I) (x : E) := F (e ⟨a, i⟩) x
  have hAm (s : Finset ((a : PreparedShellGroup) × a.Children I)) (y : E) (hy : y ∈ ball 0 R) :
      ∑ a ∈ s, ‖A a.1 a.2 y‖ ≤ M := by
    have h := hMass (s.map e.toEmbedding) y hy
    rw [Finset.sum_map] at h
    exact h
  obtain ⟨D, L, hD, hL, hDL⟩ := hasFDerivAt_grouped_tsum_of_finset_ball_mass
    A R M hR (fun a i => hf (e ⟨a, i⟩)) hAm
  have he (y : E) : (∑' a : (a : PreparedShellGroup) × a.Children I, A a.1 a.2 y) =
      ∑' a, F a y := e.tsum_eq (fun a => F a y)
  simp only [he] at hD
  have hEq := hD.unique hdB
  let ev := jetKernelTreeFullCoefficientCLM (p := p) P n α x
  have hSum (a : PreparedShellGroup) (y : E) (hy : y ∈ ball 0 R) :
      Summable (fun i => ‖A a i y‖) := by
    have ht : Summable (fun w : (a : PreparedShellGroup) × a.Children I => ‖A w.1 w.2 y‖) :=
      summable_of_sum_le (fun _ => norm_nonneg _) (fun s => hAm s y hy)
    exact ht.sigma_factor a
  have hCoeff (a : PreparedShellGroup) : ev (L a v) =
      groupedShellDifferentialCoefficient Q S dg (U 0) (dU v) (dθ v) n α x a := by
    rcases a with _ | (a | a)
    · let full : JetKernelFiniteInputSpace p Q →L[ℂ] JetKernelTreeFullSpace p Q :=
        ({ toFun := fun K => ⟨K.val, K.property⟩
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : JetKernelFiniteInputSpace p Q →ₗ[ℂ]
             JetKernelTreeFullSpace p Q).mkContinuous 1 (fun K =>
               show ‖K‖ ≤ 1 * ‖K‖ by rw [one_mul])
      let evU := (jetKernelTreeFullCoefficientCLM (p := p) Q n α x).comp full
      have hval : (fun y => ev (∑' i, A (.inl ()) i y)) =ᶠ[𝓝 (0 : E)] fun y => evU (U y) := by
        filter_upwards [ball_mem_nhds (0 : E) hR] with y hy
        have hv := jetKernelTreeFullSpace_tsum_val P (fun i => A (.inl ()) i y)
          (hSum (.inl ()) y hy)
        have hcarry : (fun i : PreparedShellGroup.Children I (.inl ()) =>
            (A (.inl ()) i y).val) = (fun i => K i y) := funext fun i => hCarry i y
        rw [hcarry] at hv
        change (∑' i, A (.inl ()) i y).val.value (n + 2) α x = (U y).val.value (n + 2) α x
        rw [hv, (hm y hy).2.2]
        rfl
      have hleft := ev.hasFDerivAt.comp 0 (hL (.inl ()))
      have hright := (evU.hasFDerivAt.comp 0 hdU).congr_of_eventuallyEq hval
      exact congrArg (fun f : E →L[ℂ] ℂ => f v) (hleft.unique hright)
    · exact collapsedPencilDatum_derivativeCoefficient Q P S T hd a.datum θ dθ hθ hθ₀ K U dU hdU
        (A (.inr (.inl a))) (L (.inr (.inl a))) (fun i y => by
          have hi : i = fun _ : Fin 1 => i 0 := funext fun j => congrArg i (Fin.eq_zero j)
          have he' : (fun j => K (i j) y) = fun _ => K (i 0) y := by rw [hi]
          rw [he']
          exact hSelf a (i 0) y) (hL (.inr (.inl a))) (by
          filter_upwards [ball_mem_nhds (0 : E) hR] with y hy
          exact ⟨(hm y hy).1, (hm y hy).2.1, (hm y hy).2.2, hSum (.inr (.inl a)) y hy⟩)
        v n α x
    · exact collapsedPencilDatum_derivativeCoefficient Q P S T hd a.2 θ dθ hθ hθ₀ K U dU hdU
        (A (.inr (.inr a))) (L (.inr (.inr a))) (fun i y => hBranch a.1 a.2 i y)
        (hL (.inr (.inr a))) (by
          filter_upwards [ball_mem_nhds (0 : E) hR] with y hy
          exact ⟨(hm y hy).1, (hm y hy).2.1, (hm y hy).2.2, hSum (.inr (.inr a)) y hy⟩)
        v n α x
  rw [hEq] at hDL
  change HasSum _ (ev (dB v))
  simpa only [hCoeff] using ev.hasSum (hDL v).1

end TiltedIsing.Impl.RG.Packet3
