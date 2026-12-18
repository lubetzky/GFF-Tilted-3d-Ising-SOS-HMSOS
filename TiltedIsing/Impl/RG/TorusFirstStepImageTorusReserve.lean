-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkReservedMass
public import TiltedIsing.Impl.RG.PropFermionInput
import Mathlib.Tactic

/-! # The exceptional torus tuples pay the reserved size exponent (MI-3, torus side)

The reserved rooted mass `torusFirstTreesFullFootprintRootedMass` of the
actual torus tuples carries the factor `e^{η Σ_v |supp(p_v)|}` in front of
each tuple (the reserves in the rooted-tree estimate of the
proof of `thm:torus-first-step`, and the reserved size exponent of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). A tuple containing a
torus pattern of size at least `m` therefore contributes at most
`e^{-2ηm}` times its reserved contribution. With the common linear threshold
of `torusFirstStep_exceptionalInitial_commonSizeThreshold`, every torus tuple
containing a pattern without a common planar lift has an input of size at
least `a · n`, so the whole exceptional family is bounded by
`e^{-2η a n}` times the reserved rooted mass.
-/

public section
open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- Spending the reserve: the part of the reserved rooted mass supported on
tuples of total input support at least `m` is bounded, without the reserve,
by `e^{-η m}` times the reserved rooted mass. -/
theorem torusFirstTrees_fullFootprintRootedMass_large_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c s η ρ : ℝ) (hη : 0 ≤ η)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℝ)
    (large : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) → Prop)
    (hlarge : ∀ i, large i → m ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ)) :
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      if large i then
        (∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
          let S := (Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
              (fun _ => (ρ : ℂ)) U‖ *
            Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst S))
        else 0) / ((i.1+1).factorial : ℝ≥0∞)
      else 0) ≤
      ENNReal.ofReal (Real.exp (-(η * m))) *
        torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
  unfold torusFirstTreesFullFootprintRootedMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  split_ifs with hi
  · set Y := (∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
          let S := (Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
              (fun _ => (ρ : ℂ)) U‖ *
            Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst S))
        else 0)
    have hge : 1 ≤ ENNReal.ofReal (Real.exp (-(η * m))) *
        ENNReal.ofReal (Real.exp (η * ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp
      nlinarith [hlarge i hi]
    calc Y / ((i.1+1).factorial : ℝ≥0∞) = 1 * (Y / ((i.1+1).factorial : ℝ≥0∞)) := (one_mul _).symm
      _ ≤ (ENNReal.ofReal (Real.exp (-(η * m))) *
          ENNReal.ofReal (Real.exp (η * ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ)))) *
            (Y / ((i.1+1).factorial : ℝ≥0∞)) := mul_le_mul_of_nonneg_right hge (zero_le)
      _ = _ := by rw [mul_assoc, mul_div_assoc]
  · exact zero_le

/-- A tuple containing a torus pattern of size at least `m` has total input
support at least `2 m`. -/
theorem torusFirstTrees_inputSupport_sum_ge_of_pattern
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) (m : ℝ)
    (h : ∃ v P, i.2 v = Sum.inl P ∧ m ≤ (rgTorusPatternSize P : ℝ)) :
    2 * m ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) := by
  obtain ⟨v, P, hv, hm⟩ := h
  have hcard : ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) = 2 * rgTorusPatternSize P := by
    rw [hv]
    change ((rgTorusPatternSupport P).card : ℝ) = _
    rw [rgTorusPatternSupport_card]
    push_cast
    ring
  calc 2 * m ≤ ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) := by rw [hcard]; linarith
    _ ≤ _ := Finset.single_le_sum (f := fun v => ((torusFirstTreesInputSupport (i.2 v)).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ v)

/-- **MI-3, torus side.** The torus tuples containing a pattern of size at
least the common threshold `a · n` (in particular every tuple with a pattern
without a common planar lift, by
`torusFirstStep_exceptionalInitial_commonSizeThreshold`) carry at most
`e^{-2 η a n}` times the reserved rooted mass. -/
theorem torusFirstTrees_fullFootprintRootedMass_exceptional_le
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c s η ρ : ℝ) (hη : 0 ≤ η)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (a : ℝ) :
    let exceptional (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
      ∃ v P, i.2 v = Sum.inl P ∧ a * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ)
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      if exceptional i then
        (∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
          let S := (Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
              (fun _ => (ρ : ℂ)) U‖ *
            Real.exp (s * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst S))
        else 0) / ((i.1+1).factorial : ℝ≥0∞)
      else 0) ≤
      ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) *
        torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
  intro exceptional
  have h := torusFirstTrees_fullFootprintRootedMass_large_le cut y c s η ρ hη out base root
    (2 * (a * (T.scale : ℝ))) exceptional
    (fun i hi => torusFirstTrees_inputSupport_sum_ge_of_pattern i _ hi)
  convert h using 4
  ring

end TiltedIsing.Impl.RG
