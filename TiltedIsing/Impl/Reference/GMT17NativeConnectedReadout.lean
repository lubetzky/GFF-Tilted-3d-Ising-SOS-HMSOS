-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeConnectedSeries
import TiltedIsing.Impl.Reference.GMT17NativeFourierJet
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Rooted native readouts of connected coefficients

The quartic and sine jet of a normalized step can be taken termwise
on its convergent connected expansion. The kinetic map inserts the
first displacement moment of the actual antisymmetric kernel.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock Filter Topology

private noncomputable def kernelLinear (n : ℕ) {k : ℕ} (w : Fin k → Leg) :
    Alg (pairCount n) →ₗ[ℂ] ℂ :=
  ((k.factorial : ℂ)⁻¹ * ∏ i, seamSign n (w i).1 / fermiPhase (w i).2 (w i).1) •
    ∑ S : Finset (Fin (4 * pairCount n)), if hS : S.card = k then
      (orderingMatrix n w S hS).det • (basis (pairCount n)).coord S else 0

private theorem kernelLinear_apply (n : ℕ) {k : ℕ} (w : Fin k → Leg)
    (V : Alg (pairCount n)) : kernelLinear n w V = phaseStrippedKernel n V w := by
  classical
  simp only [kernelLinear, phaseStrippedKernel, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp [mul_comm]

private theorem kernelLinear_one (n : ℕ) {k : ℕ} (hk : k ≠ 0) (w : Fin k → Leg) :
    kernelLinear n w 1 = 0 := by
  classical
  rw [kernelLinear_apply, ← basis_empty]
  unfold phaseStrippedKernel
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro S _
  split_ifs with hS
  · have hne : S ≠ ∅ := fun he => hk (hS.symm.trans (by simp [he]))
    simp [Module.Basis.coord_apply, hne]
  · rfl

/-- Rooted zero-momentum ordered quartic of (6.33), as a linear readout. -/
noncomputable def ellLinear (n : ℕ) : Alg (pairCount n) →ₗ[ℂ] ℂ :=
  ∑ x₂ ∈ relativePositions n, ∑ x₃ ∈ relativePositions n, ∑ x₄ ∈ relativePositions n,
    (liftWeight n x₂ * liftWeight n x₃ * liftWeight n x₄) •
      ∑ σ : Equiv.Perm (Fin 4),
        let w := localizedQuarticWord x₂ x₃ x₄ σ
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, fermiPhase (w i).2 (w i).1) • kernelLinear n w

theorem ellLinear_apply (n : ℕ) (V : Alg (pairCount n)) : ellLinear n V = ell n V := by
  simp only [ellLinear, ell, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    kernelLinear_apply, quarticPermutationTerm]
  congr 1
  funext x₂
  congr 1
  funext x₃
  congr 1
  funext x₄
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- Rooted component-one slope with the sign of (6.21), as a linear readout. -/
noncomputable def ratioLinear (n : ℕ) : Alg (pairCount n) →ₗ[ℂ] ℂ :=
  -Complex.I • ∑ r ∈ relativePositions n,
    (liftWeight n r * ((r.1 : ℂ) * Complex.I * positionCharacter (fermiPoint 0) r)) •
      kernelLinear n (![(0, (0 : Fin 4)), (-r, (0 : Fin 4))] : Fin 2 → Leg)

theorem ratioLinear_apply (n : ℕ) (V : Alg (pairCount n)) :
    ratioLinear n V = ratio n V := by
  rw [ratio, kineticA_eq_moment]
  simp only [ratioLinear, rootedQuadratic, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    kernelLinear_apply]

theorem ellLinear_one (n : ℕ) : ellLinear n 1 = 0 := by
  simp [ellLinear, LinearMap.sum_apply, LinearMap.smul_apply, kernelLinear_one n (by decide : 4 ≠ 0)]

theorem ratioLinear_one (n : ℕ) : ratioLinear n 1 = 0 := by
  simp [ratioLinear, LinearMap.sum_apply, LinearMap.smul_apply, kernelLinear_one n (by decide : 2 ≠ 0)]

private theorem readout_nativeLogSum (n j : ℕ) (V : Alg (pairCount n))
    (P : Alg (pairCount n) →ₗ[ℂ] ℂ)
    (hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
      (nativeLogCoefficient n j V k)‖) :
    P (nativeLogSum n j V) = ∑' k, P (nativeLogCoefficient n j V k) := by
  classical
  let b := basis (pairCount n)
  let c := nativeLogCoefficient n j V
  have hexpand (k : ℕ) : P (c k) = ∑ U, b.coord U (c k) • P (b U) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    exact (b.sum_repr (c k)).symm
  have hs : ∀ U, Summable fun k => b.coord U (c k) • P (b U) :=
    fun U => (hsum U).of_norm.smul_const _
  simp only [nativeLogSum, map_sum, map_smul]
  change (∑ U, (∑' k, b.coord U (c k)) • P (b U)) = ∑' k, P (c k)
  simp_rw [hexpand]
  rw [Summable.tsum_finsetSum (fun U (_ : U ∈ Finset.univ) => hs U)]
  exact Finset.sum_congr rfl fun U _ => ((hsum U).of_norm.tsum_smul_const _).symm

/-- The actual generated pair is obtained by taking both rooted readouts
inside the resummed connected series. -/
theorem connectedStep_readouts_of_summable (n j : ℕ) (V : Alg (pairCount n))
    (hV : scalarPart V = 0)
    (hsum : ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
      (nativeLogCoefficient n j V k)‖) :
    (ell n (connectedStep n j V), ratio n (connectedStep n j V)) =
      ((∑' k, ell n (nativeLogCoefficient n j V k)),
        (∑' k, ratio n (nativeLogCoefficient n j V k))) := by
  rw [← ellLinear_apply, ← ratioLinear_apply, (shellIntegral_connected_of_summable n j V hV hsum).2]
  have hkill (P : Alg (pairCount n) →ₗ[ℂ] ℂ) (hP : P 1 = 0) (s : ℂ) :
      P (algebraMap ℂ (Alg (pairCount n)) s) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hP, smul_zero]
  simp only [map_sub, hkill _ (ellLinear_one n), hkill _ (ratioLinear_one n), sub_zero]
  simp only [readout_nativeLogSum n j V _ hsum, ellLinear_apply, ratioLinear_apply]

/-- The period limit of the normalized quartic follows from convergence
of the generated pair to a point on the compact ratio subdisc. -/
theorem tendsto_finiteQuartic_of_readouts (v : ℝ) (j : ℕ) {l z : ℂ} (hz : ‖z‖ < 1)
    (hl : Tendsto (fun n => ell n (finitePotential n v j)) atTop (𝓝 l))
    (hr : Tendsto (fun n => ratio n (finitePotential n v j)) atTop (𝓝 z)) :
    Tendsto (fun n => finiteQuartic n v j) atTop (𝓝 (l / (1 + z) ^ 2)) := by
  have hd : (1 + z) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro heq
    have h : z = -1 := eq_neg_of_add_eq_zero_right heq
    simp [h] at hz
  exact hl.div ((tendsto_const_nhds.add hr).pow 2) hd

/-- Summation commutes with the period limit of a generated pair
under a common summable bound on its rooted order coefficients.
At the same periods, resummation gives nonvanishing of the vacuum. -/
theorem generatedPair_succ_of_order_limits (v : ℝ) (j : ℕ)
    (p : ℕ → ℂ × ℂ) (M : ℕ → ℝ) (hM : Summable M)
    (hseries : ∀ᶠ n in atTop, scalarPart (finitePotential n v j) = 0 ∧
      ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U
        (nativeLogCoefficient n j (finitePotential n v j) k)‖) :
    let c (n k : ℕ) :=
      let W := nativeLogCoefficient n j (finitePotential n v j) k
      (ell n W, ratio n W)
    (∀ k, Tendsto (fun n => c n k) atTop (𝓝 (p k))) →
    (∀ᶠ n in atTop, ∀ k, ‖c n k‖ ≤ M k) →
    (∀ᶠ n in atTop, scalarPart (shellIntegral n j (finitePotential n v j)) ≠ 0) ∧
    Tendsto (fun n => (ell n (finitePotential n v (j + 1)),
      ratio n (finitePotential n v (j + 1)))) atTop
      (𝓝 ((∑' k, (p k).1), (∑' k, (p k).2))) := by
  intro c hc hbound
  have hfinite := hseries.mono fun n ⟨h₀, hsum⟩ =>
    shellIntegral_connected_of_summable n j (finitePotential n v j) h₀ hsum
  refine ⟨hfinite.mono (fun n h => by rw [h.1]; exact Complex.exp_ne_zero _), ?_⟩
  have hleft := tendsto_tsum_of_dominated_convergence hM
    (fun k => (continuous_fst.tendsto (p k)).comp (hc k)) (hbound.mono fun n hn k => (le_max_left ..).trans (hn k))
  have hright := tendsto_tsum_of_dominated_convergence hM
    (fun k => (continuous_snd.tendsto (p k)).comp (hc k)) (hbound.mono fun n hn k => (le_max_right ..).trans (hn k))
  apply (hleft.prodMk_nhds hright).congr'
  filter_upwards [hseries] with n hn
  exact (connectedStep_readouts_of_summable n j _ hn.1 hn.2).symm

end TiltedIsing.Impl.Reference.GMT17Native
