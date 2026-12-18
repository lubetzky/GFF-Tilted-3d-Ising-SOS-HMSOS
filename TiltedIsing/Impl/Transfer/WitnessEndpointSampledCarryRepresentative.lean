-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCreatedMass
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSingletonCarry
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRootClusterActual
import Mathlib.Tactic

/-! # Same-word carry in the sampled retained series -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Replacing the no-contraction singleton by its
same-word representative leaves the evaluated sampled step unchanged.
The newly created coefficients and the replacement representative both
preserve balance for every finite quotient and every pairing. -/
theorem witnessEndpoint_sampledRetainedSeries_eq_carryRepresentative
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (hc : ∀ i, c i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
    (hm : ∀ i, mark i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) :
    let I := FiniteVolumeBBFSiteWordIndex Γ d
    let node (i : I) :=
      ((finiteVolumeBBFSiteWord i).map (fun l => ExteriorAlgebra.ι ℂ (v l))).prod
    let out (r : ℕ) (i : I) :=
      witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i
    let created (i : I) :=
      witnessEndpointSampledSingletonContraction Γ C idx idx c mark t i + ∑' r : ℕ, out (r + 1) i
    let next (i : I) := t ^ (i.1.val + 2) * mark i + created i
    (∀ i, (∑' r : ℕ, out r i) =
      witnessEndpointSampledRetainedCoefficients Γ (0 : Matrix (Fin m) (Fin m) ℂ)
        idx idx (r := 0) c mark t i + created i) →
    (∑ i, (∑' r : ℕ, out r i) • node i) = ∑ i, next i • node i ∧
      (∀ i, created i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) ∧
      (∀ i, next i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0) := by
  intro I node out created next hsplit
  have heven (a : I → ℂ) (ha : ∀ i, a i ≠ 0 → witnessEndpointSiteWordColourCharge Γ i = 0)
      (i : I) (hi : ¬ Even (i.1.val + 2)) : a i = 0 := by
    by_contra hne
    have hb := (witnessEndpoint_siteWordColourCharge_eq_zero_iff Γ i).mp (ha i hne)
    obtain ⟨k, hk⟩ := infraredBalancedLabels_even i.2.1 hb
    exact hi ⟨k, by omega⟩
  have hcarry := witnessEndpoint_sampledSingletonCarry_eval_eq Γ idx idx v c mark
    (heven c hc) (heven mark hm) t
  have hnew (i : I) (hi : witnessEndpointSiteWordColourCharge Γ i ≠ 0) : created i = 0 := by
    have hout : (∑' r : ℕ, out r i) = 0 := by
      simp only [out, witnessEndpoint_sampledRetainedCoefficients_eq_zero_of_colourCharge
        Γ C idx idx c mark hc hm t i hi, tsum_zero]
    rw [hsplit i, witnessEndpoint_sampledRetainedCoefficients_eq_zero_of_colourCharge
      Γ 0 idx idx c mark hc hm t i hi, zero_add] at hout
    exact hout
  refine ⟨?_, fun i hi => by_contra fun h => hi (hnew i h), ?_⟩
  · simp only [hsplit, add_smul, Finset.sum_add_distrib, next]
    exact congrArg (· + ∑ i, created i • node i) hcarry
  · intro i hi
    by_contra h
    have hz : mark i = 0 := by_contra fun hmark => h (hm i hmark)
    exact hi (by simp only [next, hz, hnew i h, mul_zero, add_zero])

end TiltedIsing.Impl.Transfer
