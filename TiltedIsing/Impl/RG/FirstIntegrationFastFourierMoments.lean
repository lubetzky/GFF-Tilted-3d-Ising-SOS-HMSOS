-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastBoundary
public import TiltedIsing.Impl.RG.FirstIntegrationLatticeDecay
import Mathlib.Tactic

/-! # Actual fast-kernel Fourier moments and decay

§5.3 [`sec:first-integration`]. The two periodic integrations by parts use the actual
directional derivatives and boundary jets proved in the preceding modules.
-/

public section
open Classical MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Normalization cancels the square area in the moment estimate. -/
theorem firstIntegrationNormalizedInverse_moment_of_tower
    (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f momentumSquare)
    (u : ℕ → ℝ → ℝ → ℂ) (hu : ∀ t z, u 0 t z = f (t,z))
    (hd : ∀ r z, z ∈ Set.Icc (-Real.pi) Real.pi →
      ∀ t, t ∈ Set.Icc (-Real.pi) Real.pi → HasDerivAt (fun t => u r t z) (u (r+1) t z) t)
    (hp : ∀ r z, z ∈ Set.Icc (-Real.pi) Real.pi → u r Real.pi z = u r (-Real.pi) z)
    (A B : ℝ) (hj : ∀ r z, z ∈ Set.Icc (-Real.pi) Real.pi →
      ∀ t, t ∈ Set.Icc (-Real.pi) Real.pi → ‖u r t z‖ ≤ A*B^r*(Nat.factorial r : ℝ)^2)
    (x : ℤ × ℤ) (r : ℕ) :
    |(x.1 : ℝ)|^r*‖normalizedFourierInverse f x‖ ≤ A*B^r*(Nat.factorial r : ℝ)^2 := by
  have hb := firstIntegrationSquareIntegral_moment u hd hp A B hj x.1 x.2 r
  have he : u 0 = fun t z => f (t,z) := funext (fun t => funext (hu t))
  rw [he] at hb
  rw [firstIntegration_normalizedInverse_square f hf,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((2*Real.pi)^2 : ℝ)⁻¹)]
  calc
    _ = ((2*Real.pi)^2 : ℝ)⁻¹ *
        (|(x.1 : ℝ)|^r*‖firstIntegrationSquareIntegral (fun t z => f (t,z)) x.1 x.2‖) := by ring
    _ ≤ ((2*Real.pi)^2 : ℝ)⁻¹*((2*Real.pi)^2*A*B^r*(Nat.factorial r : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

/-- Coordinate interchange for the actual normalized inverse integral. -/
theorem firstIntegration_normalizedInverse_swap (f : ℝ × ℝ → ℂ) (x : ℤ × ℤ) :
    normalizedFourierInverse (fun q => f q.swap) (x.2,x.1) = normalizedFourierInverse f x := by
  let F : ℝ × ℝ → ℂ := fun q => if q ∈ momentumSquare then f q*
    Complex.exp (Complex.I*((q.1*(x.1 : ℝ)+q.2*(x.2 : ℝ) : ℝ) : ℂ)) else 0
  have he (q : ℝ × ℝ) :
      (if q ∈ momentumSquare then f q.swap*Complex.exp
        (Complex.I*((q.1*(x.2 : ℝ)+q.2*(x.1 : ℝ) : ℝ) : ℂ)) else 0) = F q.swap := by
    have hs : q.swap ∈ momentumSquare ↔ q ∈ momentumSquare := and_comm
    simp only [F,hs,Prod.fst_swap,Prod.snd_swap]
    split_ifs
    · congr 3
      ring
    · rfl
  unfold normalizedFourierInverse
  simp only [Prod.fst,Prod.snd]
  simp_rw [he]
  rw [integral_prod_swap]

/-- Both coordinate moments of the actual fast kernel are Gevrey-2.
The smallness condition is an explicit sufficient choice keeping the
cutoff balls away from the torus boundary. -/
theorem firstIntegrationFastKernel_coordinate_moments (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (∀ x : ℤ × ℤ, ∀ r : ℕ, |(x.1 : ℝ)|^r*‖firstIntegrationFastKernel D x‖ ≤
        A*B^r*(Nat.factorial r : ℝ)^2) ∧
      (∀ x : ℤ × ℤ, ∀ r : ℕ, |(x.2 : ℝ)|^r*‖firstIntegrationFastKernel D x‖ ≤
        A*B^r*(Nat.factorial r : ℝ)^2) := by
  obtain ⟨A,B,hA,hB,hjet⟩ := firstIntegrationFastMultiplier_uniform_jets D
  have hcont : ContinuousOn (firstIntegrationFastMultiplier D) momentumSquare :=
    fun k hk => (firstIntegrationFastMultiplier_contDiffAt D k hk).continuousAt.continuousWithinAt
  refine ⟨A,B,hA,hB,?_,?_⟩
  · intro x r
    apply firstIntegrationNormalizedInverse_moment_of_tower _ hcont
      (fun n t z => infraredDirectionalJet (1,0) n (firstIntegrationFastMultiplier D) (t,z))
      (fun _ _ => rfl) _ (fun n z _ => firstIntegrationFast_boundary_jetX D hd z n) A B _ x r
    · intro n z hz t ht
      have hF := (infraredDirectionalJet_contDiffAt (1,0) n
        (firstIntegrationFastMultiplier_contDiffAt D (t,z) ⟨ht,hz⟩)).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    · intro n z hz t ht
      simpa only [infraredDirectionalJet_eq_partialX,shellMultiPartial,
        shellPartialYIterate,Nat.add_zero] using hjet (t,z) ⟨ht,hz⟩ n 0
  · intro x r
    have hswap : ContinuousOn (fun q => firstIntegrationFastMultiplier D q.swap) momentumSquare := by
      intro q hq
      exact ((firstIntegrationFastMultiplier_contDiffAt D q.swap ⟨hq.2,hq.1⟩).continuousAt.comp
        continuous_swap.continuousAt).continuousWithinAt
    rw [show firstIntegrationFastKernel D x =
      normalizedFourierInverse (fun q => firstIntegrationFastMultiplier D q.swap) (x.2,x.1) from
        (firstIntegration_normalizedInverse_swap _ x).symm]
    apply firstIntegrationNormalizedInverse_moment_of_tower _ hswap
      (fun n t z => infraredDirectionalJet (0,1) n (firstIntegrationFastMultiplier D) (z,t))
      (fun _ _ => rfl) _ (fun n z _ => firstIntegrationFast_boundary_jetY D hd z n) A B _ (x.2,x.1) r
    · intro n z hz t ht
      have hF := (infraredDirectionalJet_contDiffAt (0,1) n
        (firstIntegrationFastMultiplier_contDiffAt D (z,t) ⟨hz,ht⟩)).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    · intro n z hz t ht
      simpa only [infraredDirectionalJet_eq_partialY,shellMultiPartial,
        shellPartialXIterate,Nat.zero_add] using hjet (z,t) ⟨hz,ht⟩ 0 n

/-- Stretched-exponential decay of the actual fast kernel on ℤ²,
proved from its reciprocal jets and periodic Fourier integral. -/
theorem firstIntegrationFastKernel_decay (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℤ × ℤ,
      ‖firstIntegrationFastKernel D x‖ ≤ C*Real.exp (-c*Real.sqrt (momentumNorm (x.1,x.2))) := by
  obtain ⟨A,B,hA,hB,hx,hy⟩ := firstIntegrationFastKernel_coordinate_moments D hd
  exact firstIntegration_lattice_decay_of_moments _ A B hA hB hx hy

end TiltedIsing.Impl.RG
