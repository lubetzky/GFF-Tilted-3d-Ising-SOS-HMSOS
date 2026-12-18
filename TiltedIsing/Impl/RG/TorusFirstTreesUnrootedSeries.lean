-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesSpatialSeriesBounds
import Mathlib.Tactic

/-! # Absolute convergence and nonconstant torus coefficient norms -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Absolute Taylor mass with one pinned output leg, before summing the
connected contributions to each coefficient. -/
@[expose] noncomputable def torusFirstTreesActualKernelTaylorMass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a ρ : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)),
      let footprint := rgTorusEdgeFamilySupport m.support ∪ U.image out
      if root ∈ U.image out then ENNReal.ofReal (torusFirstTreesSourceCoefficient i.2 m *
        ρ^(m.sum (fun _ k => k)) *
        ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖ *
        Real.exp (a * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst footprint))
      else 0) / ((i.1+1).factorial : ℝ≥0∞)

/-- Pinning an output is a restriction of the full source-marked sum.
At zero source the monomials of positive Taylor degree vanish. -/
theorem torusFirstTrees_kernelTaylorMass_le_marked
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a ρ : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    torusFirstTreesActualKernelTaylorMass cut y c a ρ out base root ≤
      torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root := by
  unfold torusFirstTreesActualKernelTaylorMass torusFirstTreesActualMarkedTaylorMass
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.div_le_div_right
  apply ENNReal.tsum_le_tsum
  intro m
  apply Finset.sum_le_sum
  intro U _
  dsimp only
  by_cases h : root ∈ U.image out
  · simp only [h, ite_true, show root ∈ rgTorusEdgeFamilySupport m.support ∪ U.image out
      from Finset.mem_union_right _ h]
    exact le_rfl
  · simp only [h, ite_false]
    exact bot_le

/-- Summation over every Taylor degree and exterior coefficient on the
finite torus is absolutely convergent whenever the scalar and pinned output
masses are finite. The exterior terms retain their Taylor and order factors. -/
theorem torusFirstTrees_actualTaylorMass_ne_top_of_rooted
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a ρ : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hconstant : torusFirstTreesActualConstantTaylorMass cut y c ρ out base ≠ ⊤)
    (hrooted : ∀ root, torusFirstTreesActualKernelTaylorMass cut y c a ρ out base root ≠ ⊤) :
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
        (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
          ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖)) /
        ((i.1+1).factorial : ℝ≥0∞)) ≠ ⊤ := by
  let V := QuotientHexVertex (rgPeriodLattice T.basis)
  letI : Finite V := T.quotient_finite
  letI : Fintype V := Fintype.ofFinite _
  let w (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F))
      (m : RGTorusEdgeOrbit T →₀ ℕ) (U : Finset (Fin (2*d))) :=
    torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
      ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖
  let k i m (U : Finset (Fin (2*d))) (root : V) :=
    if root ∈ U.image out then ENNReal.ofReal (w i m U *
      Real.exp (a * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst
        (rgTorusEdgeFamilySupport m.support ∪ U.image out))) else 0
  have hcost (U : Finset V) :
      0 ≤ torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst U := by
    apply Real.sInf_nonneg
    rintro _ ⟨S, _, rfl⟩
    apply Finset.sum_nonneg
    intro e _
    induction e using Sym2.inductionOn
    exact Real.sqrt_nonneg _
  have hterm i m (U : Finset (Fin (2*d))) : ENNReal.ofReal (w i m U) ≤
      (if U = ∅ then ENNReal.ofReal (w i m ∅) else 0) + ∑ x : V, k i m U x := by
    by_cases h : U = ∅
    · subst U
      simp
    · rw [if_neg h, zero_add]
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
      refine le_trans ?_ (Finset.single_le_sum (f := k i m U) (fun _ _ => bot_le) (Finset.mem_univ (out j)))
      rw [show k i m U (out j) = _ by exact if_pos (Finset.mem_image_of_mem _ hj)]
      apply ENNReal.ofReal_le_ofReal
      have hw : 0 ≤ w i m U := mul_nonneg (mul_nonneg
        (torusFirstTrees_sourceCoefficient_nonneg _ _) (pow_nonneg hρ _)) (norm_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg ha (hcost _))) hw
  have hfinite : (∑ x : V, torusFirstTreesActualKernelTaylorMass cut y c a ρ out base x) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun x _ => hrooted x
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hconstant, hfinite⟩))
  show (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    (∑' m, ∑ U, ENNReal.ofReal (w i m U)) / ((i.1+1).factorial : ℝ≥0∞)) ≤
      torusFirstTreesActualConstantTaylorMass cut y c ρ out base +
      ∑ x : V, torusFirstTreesActualKernelTaylorMass cut y c a ρ out base x
  calc
    _ ≤ ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
        (∑' m, ∑ U, ((if U = ∅ then ENNReal.ofReal (w i m ∅) else 0) + ∑ x : V, k i m U x)) /
          ((i.1+1).factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.div_le_div_right
      exact ENNReal.tsum_le_tsum fun m => Finset.sum_le_sum fun U _ => hterm i m U
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ENNReal.tsum_add, ENNReal.add_div]
      unfold torusFirstTreesActualConstantTaylorMass torusFirstTreesActualKernelTaylorMass
      congr 1
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin (2*d))))),
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), div_eq_mul_inv, Finset.sum_mul]
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

end TiltedIsing.Impl.RG
