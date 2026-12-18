-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorBilinear
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout
import Mathlib.Tactic

/-! # Taylor subtraction on the active sampled exterior algebra -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledDerivativeLeg_prod
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (i a : Fin 2) :
    (∏ l, jetLegMultiplier (α l)
      (Function.update (fun _ : Fin 2 => JetMultiIndex.zero) i (JetMultiIndex.unit a) l) (q l)) =
      jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) := by
  rw [Finset.prod_eq_single i]
  · rw [Function.update_self]
  · intro l _ hl
    rw [Function.update_of_ne hl, jetLegMultiplier_zero]
  · simp

/-- The proof of Lemma 5.47 [`lem:one-insertion-rg`]. The Taylor rows represent the difference between
an arbitrary bilinear and its localized marked jet as an exact polynomial
in the active sampled fields. The field table may have the prescribed
field rescaling, and may vanish on any subset of the low region.
Both products use the same ordered field labels. -/
theorem witnessEndpoint_sampledTaylorBilinearRows_activeReadout
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (α : Fin 2 → Fin 4) (anchor : Q[Γ]) {d : ℕ}
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d)
    (z : (Fin 2 → Q[Γ]) → Fin 2 → ℤ × ℤ) (hz : ∀ p i, (z p i : Q[Γ]) = p i)
    (m : (Fin 2 → Q[Γ]) → ℂ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let q (a : Fin 4) (χ : AddChar Q[Γ] ℂ) :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ)
    (∀ a χ, ψ a χ ≠ 0 → (⟨(q a χ).1, (q a χ).2⟩ : ℂ) ∈ jetAdaptedLowRegion D k) →
    let word (ν : Fin 2 → JetMultiIndex) (p : Fin 2 → Q[Γ]) :=
      ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
        finiteVolumeBBFSiteField Γ τ ψ (α i) (ν i) (anchor + p i))
    let G p := ∏ l, witnessEndpointSampledLiftGauge τ (α l) (z p l)
    let ν₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
    (∑ p, m p • word ν₀ p) - (∑ p, m p * (G p)⁻¹) • word ν₀ 0 =
      ∑ i : Fin 2, ∑ a : Fin 2, ∑ p,
        witnessEndpointSampledTaylorBilinearRows D.shell k Γ τ α z m i a p •
          word (Function.update ν₀ i (JetMultiIndex.unit a)) p := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  intro q hsupport word G ν₀
  let X (χ : Fin 2 → AddChar Q[Γ] ℂ) :=
    ExteriorAlgebra.ιMulti ℂ 2 (fun i => ψ (α i) (χ i))
  let F (χ : Fin 2 → AddChar Q[Γ] ℂ) (i : Fin 2) (p : Q[Γ]) :=
    finiteVolumeBBFCharge (α i) (χ i) (anchor + p)
  let multiplier (χ : Fin 2 → AddChar Q[Γ] ℂ) (ν : Fin 2 → JetMultiIndex) :=
    ∏ i, jetLegMultiplier (α i) (ν i) (q (α i) (χ i))
  have hword (ν : Fin 2 → JetMultiIndex) (p : Fin 2 → Q[Γ]) :
      word ν p = ∑ χ : Fin 2 → AddChar Q[Γ] ℂ,
        (multiplier χ ν * ∏ l, F χ l (p l)) • X χ := by
    let f := (ExteriorAlgebra.ιMulti ℂ 2 (M := GeneratorSpace d)).toMultilinearMap
    change f (fun i => ∑ χ : AddChar Q[Γ] ℂ,
      (jetLegMultiplier (α i) (ν i) (q (α i) χ) *
        finiteVolumeBBFCharge (α i) χ (anchor + p i)) • ψ (α i) χ) = _
    rw [f.map_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [f.map_smul_univ, Finset.prod_mul_distrib]
    rfl
  have hcoeff (c : (Fin 2 → Q[Γ]) → ℂ) (ν : Fin 2 → JetMultiIndex) :
      (∑ p, c p • word ν p) = ∑ χ : Fin 2 → AddChar Q[Γ] ℂ,
        (∑ p, c p * (multiplier χ ν * ∏ l, F χ l (p l))) • X χ := by
    simp_rw [hword, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_smul.symm
  have hzero (χ : Fin 2 → AddChar Q[Γ] ℂ) : multiplier χ ν₀ = 1 := by
    simp [multiplier, ν₀]
  have hunit (χ : Fin 2 → AddChar Q[Γ] ℂ) (i a : Fin 2) :
      multiplier χ (Function.update ν₀ i (JetMultiIndex.unit a)) =
        jetLegMultiplier (α i) (JetMultiIndex.unit a) (q (α i) (χ i)) :=
    sampledDerivativeLeg_prod α (fun l => q (α l) (χ l)) i a
  have hswap (v : Fin 2 → Fin 2 → (Fin 2 → AddChar Q[Γ] ℂ) → Algebra d) :
      (∑ i, ∑ a, ∑ χ, v i a χ) = ∑ χ, ∑ i, ∑ a, v i a χ := by
    calc
      _ = ∑ i, ∑ χ, ∑ a, v i a χ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hπ : JetSamplingKernel.plateau D.shell k ≤ Real.pi := by
    change jetEnlargedSamplingRadius D k ≤ Real.pi
    have h := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k
    linarith [h.1, h.2]
  calc
    _ = ∑ χ : Fin 2 → AddChar Q[Γ] ℂ,
        ((∑ p, m p * (∏ l, F χ l (p l))) - (∑ p, m p * (G p)⁻¹) * (∏ l, F χ l 0)) • X χ := by
      rw [hcoeff, hword, Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp only [hzero, one_mul, smul_smul, Pi.zero_apply, sub_smul]
    _ = _ := by
      simp_rw [hcoeff, hunit]
      rw [hswap]
      apply Finset.sum_congr rfl
      intro χ _
      simp_rw [← Finset.sum_smul]
      by_cases hχ : ∀ i, ψ (α i) (χ i) ≠ 0
      · have hlow (i : Fin 2) :
            ‖(⟨(q (α i) (χ i)).1, (q (α i) (χ i)).2⟩ : ℂ)‖ ≤
              JetSamplingKernel.plateau D.shell k := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            jetF54SamplingKernel_includes D k (hsupport _ _ (hχ i))
        exact congrArg (· • X χ)
          (witnessEndpoint_sampledTaylorBilinearRows_eval D k Γ τ hτ α anchor z hz m χ hlow hπ)
      · push Not at hχ
        obtain ⟨i, hi⟩ := hχ
        have hx : X χ = 0 := by
          exact (ExteriorAlgebra.ιMulti ℂ 2 (M := GeneratorSpace d)).toMultilinearMap.map_coord_zero i hi
        simp only [hx, smul_zero]

end TiltedIsing.Impl.Transfer
