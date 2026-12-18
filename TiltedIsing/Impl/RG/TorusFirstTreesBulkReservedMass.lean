-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualMarkedSeries
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkTails
import Mathlib.Tactic

/-! # Reserves for the actual spatial expansion on the torus -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- Charge both the internal traversal and the extra size reserve to
the same exponential node budget. -/
theorem torusFirstTrees_rootMass_sizeReserve_le {T : RGTorusShape}
    (activity : RGTorusPattern T → ℝ≥0∞) (s η v : ℝ)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hv : 0 ≤ v)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' P, if x ∈ rgTorusPatternSupport P then
      (ENNReal.ofReal (Real.exp (η*(rgTorusPatternSupport P).card)) *
        (activity P * ENNReal.ofReal (Real.exp (2*s*(3*(rgTorusPatternSupport P).card))))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
      else 0) ≤
    ∑' P, if x ∈ rgTorusPatternSupport P then
      activity P * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal (v + 6*s + η)) (rgTorusPatternSupport P)
      else 0 := by
  apply ENNReal.tsum_le_tsum
  intro P
  by_cases hx : x ∈ rgTorusPatternSupport P
  · rw [if_pos hx, if_pos hx, firstTreeExpWeight_ofReal v hv,
      firstTreeExpWeight_ofReal (v + 6*s + η) (by positivity)]
    let n : ℝ := (rgTorusPatternSupport P).card
    let b := activity P
    let S := ENNReal.ofReal (Real.exp (2*s*(3*n)))
    let I := ENNReal.ofReal (Real.exp (η*n))
    let Vw := ENNReal.ofReal (Real.exp (v*n))
    have hprod : I * S * Vw = ENNReal.ofReal (Real.exp ((v + 6*s + η)*n)) := by
      dsimp only [I, S, Vw]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    change I * (b * S) * Vw ≤ b * ENNReal.ofReal (Real.exp ((v + 6*s + η)*n))
    rw [← hprod]
    exact le_of_eq (by ac_rfl)
  · simp [hx]

/-- The nonconstant actual coefficient mass with a positive size reserve
and a spatial weight on the complete set of input and output vertices.
The source value is the saturated real radius, so all Taylor coefficients
are paid with their own multiplicities (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] noncomputable def torusFirstTreesFullFootprintRootedMass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c s η ρ : ℝ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    (ENNReal.ofReal (Real.exp (η * ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ))) *
      ∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
        let S := (Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out
        ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
            (fun _ => (ρ : ℂ)) U‖ *
          Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst S))
      else 0) / ((i.1+1).factorial : ℝ≥0∞)

/-- A positive support-tree bound with a reserved input-size exponent
pays the actual coefficient sum with reserves on order, input size,
and the full spatial footprint. Pinning an output keeps the same
finite external-leg row factor as in the node bound. -/
theorem torusFirstTrees_fullFootprintRootedMass_le_of_tupleBound
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c s η ε ρ : ℝ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (activity : TorusFirstTreesInput T F → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x)
    (δ H : ℝ≥0∞) (hδ : δ ≠ ⊤) (hH : H ≠ ⊤)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let Γ := rgPeriodLattice T.basis
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let reserve P := ENNReal.ofReal (Real.exp (η * (support P).card)) * activity P
    let profile (x : QuotientHexVertex Γ) :=
      Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 root.1)
    (∑' x, ENNReal.ofReal (profile x)) ≤ H →
    (∀ x, firstTreePatternSeries support reserve k x ≤ δ) →
    (∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F),
      (∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
        let S := (Finset.univ.biUnion fun j => support (p j)) ∪ U.image out
        ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base
            (fun _ => (ρ : ℂ)) U‖ * Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst S))
        else 0) ≤ firstTreePatternTupleWeight support activity k p *
          ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support (p v), profile x)) →
    torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root ≤ δ * (2*H) ∧
      torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root ≠ ⊤ := by
  intro Γ support reserve profile hprofile hrooted htuple
  let leg (x : QuotientHexVertex Γ) := 2 * ENNReal.ofReal (profile x)
  have hleg : (∑' x, leg x) ≤ 2*H := by
    rw [show (∑' x, leg x) = ∑' x, 2 * ENNReal.ofReal (profile x) from rfl, ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hprofile bot_le
  let mass (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
    ENNReal.ofReal (Real.exp (η * ∑ v, ((support (i.2 v)).card : ℝ))) *
      ∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
        let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
        ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
            (fun _ => (ρ : ℂ)) U‖ * Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst S))
      else 0
  refine torusFirstTrees_absoluteMarkedMassSeries_le_of_tupleBound reserve k hk leg δ (2*H) hδ
    (ENNReal.mul_ne_top (by norm_num) hH) hleg hrooted mass ?_
  intro r p
  have h := htuple r p
  have hP : ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support (p v), profile x) =
      ∑ v, ∑ x ∈ support (p v), leg x := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le), Finset.mul_sum]
  rw [hP] at h
  rw [torusFirstTrees_tupleSize_reweight support activity k η p, mul_assoc]
  exact mul_le_mul_of_nonneg_left h bot_le

end TiltedIsing.Impl.RG
