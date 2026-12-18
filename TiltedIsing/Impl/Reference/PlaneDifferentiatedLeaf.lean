-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelTermDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! # The linear readout of differentiated quadratic plane leaves -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem planeDerivFactor_scale (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (μ : ReferenceSamplingPlane) (t : ℝ) (dl : List (Fin 2)) :
    planeDerivFactor P hs (t • μ) dl =
      (t : ℂ)^dl.length * planeDerivFactor P hs μ dl := by
  induction dl with
  | nil => simp [planeDerivFactor]
  | cons a dl ih =>
    simp only [planeDerivFactor, List.map_cons, List.prod_cons] at ih ⊢
    rw [planeLinePairing_smul_left, ih, List.length_cons, pow_succ]
    ring

/-- The first derivative of a differentiated quadratic leaf uses its total
mass for exactly one retained derivative. Leaves of higher derivative
order have zero slope. -/
theorem hasDerivAt_planeDifferentiatedQuadraticLeaf (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (dirs : Fin 2 → List (Fin 2)) (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane)
    (horder : 0 < ordinaryJetOrder dirs) :
    HasDerivAt
      (fun t : ℝ => planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0)
        (v := 0) P hs U dirs (fun i => t • μ i))
      (if ordinaryJetOrder dirs = 1 then
        (∏ i, planeDerivFactor P hs (μ (.inl i)) (dirs i)) * U Set.univ else 0) 0 := by
  let n := ordinaryJetOrder dirs
  let c := ∏ i, planeDerivFactor P hs (μ (.inl i)) (dirs i)
  let R (t : ℝ) := planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0)
    (v := 0) P hs U (fun i => t • μ i)
  have hμcont : Continuous (fun t : ℝ => fun i => t • μ i) :=
    continuous_pi fun i => continuous_id.smul continuous_const
  have hR : Continuous R :=
    (continuous_planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0)
      (v := 0) P hs U).comp hμcont
  have hn₀ : 0 < n := horder
  have hn : n = n - 1 + 1 := by omega
  have hsymbol (t : ℝ) :
      planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0)
          P hs U dirs (fun i => t • μ i) = (t : ℂ)^n * c * R t := by
    unfold planeLeafSymbolTerm
    simp_rw [planeDerivFactor_scale, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  simp_rw [hsymbol]
  change HasDerivAt (fun t : ℝ => (t : ℂ)^n * c * R t)
    (if n = 1 then c * U Set.univ else 0) 0
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hZero : R 0 = U Set.univ := by simpa [R] using planeLeafReadout_zero_eq_mass P hs U
  have hLimit : (0 : ℂ)^(n-1) * c * R 0 = (if n = 1 then c * U Set.univ else 0) := by
    by_cases h : n = 1
    · simp [h, hZero]
    · simp [h, zero_pow (show n-1 ≠ 0 by omega)]
  rw [← hLimit]
  apply (((Complex.continuous_ofReal.pow (n-1)).mul continuous_const).mul hR
    |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [zero_add, Complex.ofReal_zero, zero_pow hn₀.ne', zero_mul, sub_zero,
    Complex.real_smul, Complex.ofReal_inv]
  have hp : (t : ℂ)^n = (t : ℂ)^(n-1) * (t : ℂ) := by
    conv_lhs => rw [hn, pow_succ]
  change (t : ℂ)^(n-1) * c * R t = (t : ℂ)⁻¹ * ((t : ℂ)^n * c * R t)
  rw [hp]
  field_simp

/-- The signed local polynomial of a quadratic label with retained
derivatives is the derivative of its full symbol on the momentum ray. -/
theorem hasDerivAt_planeLabelTerm_of_positiveOrder
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (col : I → Fin 2 → Bool × Bool) (dirs : I → Fin 2 → List (Fin 2))
    (U : I → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (l : I) [IsFiniteMeasure (U l).variation] (horder : 0 < ordinaryJetOrder (dirs l))
    (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    HasDerivAt
      (fun t : ℝ => planeLabelTerm D (fun _ : I => 2) col dirs U 2 l β (fun i => t • p i))
      (planeLabelLoc D (fun _ : I => 2) col dirs U 2 l β p) 0 := by
  classical
  unfold planeLabelLoc
  simp only [Fin.cast_eq_self]
  let S (π : Equiv.Perm (Fin 2)) (t : ℝ) :=
    (Equiv.Perm.sign π : ℂ) * planeColourLeaf (r := 0) (f := fun _ => 2) (v := 0)
      D (col l) (U l) (dirs l) (fun i => β (π i)) (fun i => t • p (π i))
  have hderiv (π : Equiv.Perm (Fin 2)) :
      HasDerivAt (S π)
        ((Equiv.Perm.sign π : ℂ) *
          if ∀ i, planeColourOfLabel D (β (π i)) = col l i then
            planeTrimLocal (packet7C3Parameters D) (planeHalf_pos D) (dirs l) (U l)
              (planeRetainedMomenta (fun i => β (π i)) (fun i => p (π i)))
          else 0) 0 := by
    by_cases hmatch : ∀ i, planeColourOfLabel D (β (π i)) = col l i
    · let μ := planeRetainedMomenta (fun i => β (π i)) (fun i => p (π i))
      have h := (hasDerivAt_planeDifferentiatedQuadraticLeaf (packet7C3Parameters D)
        (planeHalf_pos D) (U l) (dirs l) μ horder).const_mul (Equiv.Perm.sign π : ℂ)
      simp only [hmatch]
      have hlocal : planeTrimLocal (packet7C3Parameters D) (planeHalf_pos D) (dirs l) (U l) μ =
          if ordinaryJetOrder (dirs l) = 1 then
            (∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
              (μ (.inl i)) (dirs l i)) * U l Set.univ else 0 := by
        simp [planeTrimLocal, horder.ne']
      rw [show planeRetainedMomenta (fun i => β (π i)) (fun i => p (π i)) = μ by rfl, hlocal]
      apply h.congr_of_eventuallyEq
      filter_upwards with t
      simp only [S, planeColourLeaf, hmatch, forall_const, ite_true, planeLatticeLeaf]
      congr 2
      funext i
      rcases i with i | i
      · simp only [μ, planeRetainedMomenta, Sum.elim_inl]
        rw [smul_comm, referenceWickCenterMomentum_smul]
      · exact Fin.elim0 i
    · simpa only [S, planeColourLeaf, hmatch, ite_false, mul_zero] using
        hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun π _ => hderiv π)
  apply hs.congr_of_eventuallyEq
  filter_upwards with t
  simp [S, planeLabelTerm]

end TiltedIsing.Impl.Reference.Packet7R1
