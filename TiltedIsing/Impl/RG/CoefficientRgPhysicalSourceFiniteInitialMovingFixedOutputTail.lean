-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingDerivativeTails

/-! # Absolute derivative tails at fixed moving ultraviolet output -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal

/-- At any fixed output containing the pinned site, a family of discarded
tuples inherits the full-footprint derivative bound. The factorial
remains the one of the original connected series (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingFixedOutputDerivativeTail_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW s η ρ R Q : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (E : RGTorusEdgeOrbit T)
    (U : Finset (Fin (2*d))) (hU : out.symm root ∈ U)
    (bad : Set (FirstTreeInputTupleIndex (TorusFirstTreesInput T F))) :
    let Γ := rgPeriodLattice T.basis
    let ell := torusFirstTreesQuotientTreeLength Γ Prod.fst
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let marked (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
      deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
        (fun f => if f = E then t else 0) U) 0
    (∀ i ∈ bad, R ≤ ∑ v, ((support (i.2 v)).card : ℝ) ∨
      Q ≤ ell ((Finset.univ.biUnion fun v => support (i.2 v)) ∪ U.image out)) →
    (∑' i : bad, ENNReal.ofReal ‖(ρ : ℂ) * marked i.val / ((i.val.1+1).factorial : ℂ)‖) ≤
      (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-s*Q))) *
        torusFirstTreesMovingFullFootprintRootedMass w y fast slow rB rW s η ρ out base root := by
  intro Γ ell support marked hbad
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T F)
  let test (i : I) (V : Finset (Fin (2*d))) :=
    if out.symm root ∈ V ∧
      (R ≤ ∑ v, ((support (i.2 v)).card : ℝ) ∨
        Q ≤ ell ((Finset.univ.biUnion fun v => support (i.2 v)) ∪ V.image out)) then
      ENNReal.ofReal (ρ * ‖deriv (fun t : ℂ =>
        torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
          (fun f => if f = E then t else 0) V) 0‖)
    else 0
  let majorant (i : I) := (∑ V : Finset (Fin (2*d)), test i V) / ((i.1+1).factorial : ℝ≥0∞)
  have hb := torusFirstTrees_movingDerivativeTail_le_of_reservedMass w y fast slow rB rW
    0 s η ρ R Q le_rfl (by simpa using hs) hη hρ out base root E
  have hb' : (∑' i, majorant i) ≤
      (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-s*Q))) *
        torusFirstTreesMovingFullFootprintRootedMass w y fast slow rB rW s η ρ out base root := by
    simpa only [majorant, test, zero_mul, mul_zero, Real.exp_zero, mul_one, sub_zero] using hb
  refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun i : bad => i.val) Subtype.val_injective majorant).trans hb')
  apply ENNReal.tsum_le_tsum
  intro i
  have hi : test i.val U = ENNReal.ofReal (ρ * ‖marked i.val‖) := by
    have hc := And.intro hU (hbad i.val i.property)
    simp only [test, ite_eq_left hc, marked]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ,
    Complex.norm_natCast, ENNReal.ofReal_div_of_pos
      (by exact_mod_cast Nat.factorial_pos (i.val.1+1)), ENNReal.ofReal_natCast, ← hi]
  apply ENNReal.div_le_div_right
  exact Finset.single_le_sum (f := test i.val) (fun _ _ => bot_le) (Finset.mem_univ U)

end TiltedIsing.Impl.RG
