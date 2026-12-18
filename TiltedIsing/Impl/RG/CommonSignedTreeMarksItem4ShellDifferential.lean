-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4GroupedDifferential

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksGroupedShellDifferential
import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilGroupedDifferential
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MovingNormalize
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Grouped differentiation through a positive shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter
open scoped ENNReal Topology

/-- Group the derivative on the actual outgoing chart. Each carry, unary
datum and branching datum contributes the normalized old-unit
differential plus its own field-divisor term. The ordinary mass on the
ball justifies both successive signed regroupings. -/
theorem item4_hasSum_groupedNormalizedShellCoefficient_of_ball_mass
    {p : Fin 2 → ℝ × ℝ} {I : Type} (Q P : JetKernelTreeNormParameters)
    {g dg : JetKernelOneStepPairingData p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (ζ θ : ℂ → ℂ) {dζ dθ : ℂ} (hζ : HasDerivAt ζ dζ 0) (hζ₀ : ζ 0 ≠ 0)
    (hθ : HasDerivAt θ dθ 0) (hθ₀ : θ 0 = 0)
    (K : I → ℂ → JetKernel p)
    (U : ℂ → JetKernelFiniteInputSpace p Q) (dU : JetKernelFiniteInputSpace p Q)
    (hdU : HasDerivAt U dU 0)
    (F : ContractIx I → ℂ → JetKernelTreeFullSpace p P)
    (R M : ℝ) (hR : 0 < R) (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hCarry : ∀ i y, y ∈ ball 0 R → (F (.inl i) y).val = (K i y).normalize (ζ y))
    (hSelf : ∀ a i y, y ∈ ball 0 R → (F (.inr (.inl (a, i))) y).val =
      (jetPropagatorMarkNormalizedDatum a.datum g dg (fun _ => K i y) 1 (θ y)).normalize (ζ y))
    (hBranch : ∀ r a i y, y ∈ ball 0 R → (F (.inr (.inr ⟨r, a, i⟩)) y).val =
      (jetPropagatorMarkNormalizedDatum a g dg (fun j => K (i j) y) 1 (θ y)).normalize (ζ y))
    (hm : ∀ y ∈ ball (0 : ℂ) R, ‖θ y‖ ≤ d⁻¹ ∧ ζ y ≠ 0 ∧
      (∑' i, (K i y).normAt Q.κ Q.ρ Q.s) < ⊤ ∧
      (U y).val = JetKernel.tsum (fun i => K i y))
    (hMass : ∀ (s : Finset (ContractIx I)) y, y ∈ ball 0 R → ∑ a ∈ s, ‖F a y‖ ≤ M)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    let m := (n + 2) / 2
    let e := preparedShellGroupEquiv I
    let B (a : PreparedShellGroup) := ∑' i, F (e ⟨a, i⟩) 0
    HasSum
      (fun a => (ζ 0)⁻¹ ^ m * groupedShellDifferentialCoefficient Q S dg (U 0) dU dθ n α x a +
        (-(m : ℂ) * dζ / ζ 0) * (B a).val.value (n + 2) α x)
      ((deriv (fun y => ∑' i, F i y) 0).val.value (n + 2) α x) := by
  intro m e B
  let G (a : PreparedShellGroup) (i : a.Children I) (y : ℂ) := F (e ⟨a, i⟩) y
  have hG (s : Finset ((a : PreparedShellGroup) × a.Children I)) (y : ℂ) (hy : y ∈ ball 0 R) :
      ∑ a ∈ s, ‖G a.1 a.2 y‖ ≤ M := by
    have h := hMass (s.map e.toEmbedding) y hy
    rw [Finset.sum_map] at h
    exact h
  obtain ⟨D, L, hD, hL, hDL⟩ := hasFDerivAt_grouped_tsum_of_finset_ball_mass
    G R M hR (fun a i => hF (e ⟨a, i⟩)) hG
  have he (y : ℂ) : (∑' a : (a : PreparedShellGroup) × a.Children I, G a.1 a.2 y) =
      ∑' a, F a y := e.tsum_eq (fun a => F a y)
  simp only [he] at hD
  let ev := jetKernelTreeFullCoefficientCLM (p := p) P n α x
  let evU := (jetKernelTreeFullCoefficientCLM (p := p) Q n α x).comp (item4FullChartOfInput Q)
  have hSum (a : PreparedShellGroup) (y : ℂ) (hy : y ∈ ball 0 R) :
      Summable (fun i => ‖G a i y‖) := by
    have ht : Summable (fun w : (a : PreparedShellGroup) × a.Children I => ‖G w.1 w.2 y‖) :=
      summable_of_sum_le (fun _ => norm_nonneg _) (fun s => hG s y hy)
    exact ht.sigma_factor a
  have hOld (a : PreparedShellGroup) :
      HasDerivAt (fun y => ζ y ^ m * ev (∑' i, G a i y))
        (groupedShellDifferentialCoefficient Q S dg (U 0) dU dθ n α x a) 0 := by
    rcases a with _ | (a | a)
    · have hval : (fun y => ζ y ^ m * ev (∑' i, G (.inl ()) i y)) =ᶠ[𝓝 (0 : ℂ)]
          fun y => evU (U y) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hR] with y hy
        have hval := jetKernelTreeFullSpace_tsum_val P _ (hSum (.inl ()) y hy)
        have hcarry : (fun i : PreparedShellGroup.Children I (.inl ()) =>
            (G (.inl ()) i y).val) = (fun i => (K i y).normalize (ζ y)) :=
          funext fun i => hCarry i y hy
        have hval' := hval.trans (congrArg JetKernel.tsum hcarry)
        change _ = JetKernel.tsum (fun i : I => (K i y).normalize (ζ y)) at hval'
        rw [← JetKernel.normalize_tsum, ← (hm y hy).2.2.2] at hval'
        change ζ y ^ m * (∑' i, G (.inl ()) i y).val.value (n + 2) α x =
          (U y).val.value (n + 2) α x
        rw [hval']
        change ζ y ^ m * ((ζ y)⁻¹ ^ m * (U y).val.value (n + 2) α x) = _
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hm y hy).2.1, one_pow, one_mul]
      exact (evU.hasFDerivAt.comp_hasDerivAt 0 hdU).congr_of_eventuallyEq hval
    · apply item4_hasDerivAt_oldUnitDatum_of_normalizedMass Q P S T hd a.datum ζ θ hθ hθ₀ K U dU hdU
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with y hy
      obtain ⟨hyθ, hyζ, hyK, hyU⟩ := hm y hy
      refine ⟨hyθ, hyK, hyU, hSum (.inr (.inl a)) y hy, hyζ, ?_⟩
      intro i
      have hi : (fun j => K (i j) y) = fun _ => K (i 0) y :=
        funext fun j => congrArg (fun k => K (i k) y) (Fin.eq_zero j)
      rw [hi]
      exact hSelf a (i 0) y hy
    · apply item4_hasDerivAt_oldUnitDatum_of_normalizedMass Q P S T hd a.2 ζ θ hθ hθ₀ K U dU hdU
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with y hy
      obtain ⟨hyθ, hyζ, hyK, hyU⟩ := hm y hy
      exact ⟨hyθ, hyK, hyU, hSum (.inr (.inr a)) y hy, hyζ, fun i => hBranch a.1 a.2 i y hy⟩
  have hEq (a : PreparedShellGroup) :
      ev (L a 1) =
        (ζ 0)⁻¹ ^ m * groupedShellDifferentialCoefficient Q S dg (U 0) dU dθ n α x a +
          (-(m : ℂ) * dζ / ζ 0) * (B a).val.value (n + 2) α x := by
    have ha := (ev.hasFDerivAt.comp 0 (hL a)).hasDerivAt
    exact ha.unique (item4_hasDerivAt_coefficient_of_unscaled m hζ hζ₀ (hOld a))
  have hTotal := hD.hasDerivAt.deriv
  rw [hTotal]
  change HasSum _ (ev (D 1))
  simpa only [hEq] using ev.hasSum (hDL 1).1

end TiltedIsing.Impl.RG.Packet3
