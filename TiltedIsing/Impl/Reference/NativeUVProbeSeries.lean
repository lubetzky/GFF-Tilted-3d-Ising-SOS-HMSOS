-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVProbeWord
import all TiltedIsing.Impl.Reference.NativeUVProbeBound
import all TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Signed summation of the uncalibrated UV probe -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The full raw probe sums just the two-leg pinned coefficients. All other
Grassmann degrees vanish from the test before the signed summation. -/
theorem nativeUVRawProbe_eq_twoLegSeries_of_coordinates
    (D : AdaptedInfraredCutoffData) (L T : ℝ) [Fact (0 < T)]
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (w : ℤˣ) (a z q : ℂ)
    (U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ f hf β r, IsFiniteMeasure (U f hf β (r+1)).variation]
    (H : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let J (l : NativeUVMarkedIndex) :=
      nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (nativeUVMarkedMeasure z q U l)
    (∀ u, HasSum (fun l => (basis _).coord u (J l)) ((basis _).coord u H)) →
    nativeSourceProbe c L (0, 0) w w H =
      ∑' r : ℕ, ((L : ℂ) / (T : ℂ))^2 * a⁻¹^2 * (z^(r+1) * q) *
        ∑ β, ∫ᵛ y, nativeUVLowestModeTest T w β y
          ∂[ContinuousLinearMap.mul ℝ ℂ; U 2 (by decide) β (r+1)] := by
  classical
  intro c J hcoord
  let p := nativeSourceProbe c L (0, 0) w w
  let C (l : NativeUVMarkedIndex) := p (J l)
  let f : {f : ℕ // 2 ≤ f ∧ Even f} := ⟨2, by decide⟩
  have hsum : HasSum C (p H) := rawProbe_hasSum_of_coordinates c L w hn J H hcoord
  have hs : Summable C := hsum.summable
  have hoff (j : {f : ℕ // 2 ≤ f ∧ Even f}) (hj : j ≠ f) (x : ℕ × (Fin j.val → Bool × Bool)) :
      C ⟨j,x⟩ = 0 := by
    have hp : nativeOutgoingProbe D 0 w L 0 = p := by
      rw [nativeOutgoingProbe, nativeDivisor_zero_coupling, inv_one, one_smul]
    rw [show C ⟨j,x⟩ = nativeOutgoingProbe D 0 w L 0 (J ⟨j,x⟩) from
      congrArg (fun F : Alg (irDim c L) →ₗ[ℂ] ℂ => F (J ⟨j,x⟩)) hp.symm]
    exact nativeOutgoingProbe_pairedJetWord_eq_zero_of_ne_two D 0 w L T 0 a _
      _ _ (fun he => hj (Subtype.ext he))
  rw [← hsum.tsum_eq, hs.tsum_sigma, tsum_eq_single f]
  · rw [(hs.sigma_factor f).tsum_prod' (fun _ => (hasSum_fintype _).summable)]
    simp only [tsum_fintype]
    apply tsum_congr
    intro r
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    let V := U 2 (by decide) β (r+1)
    let t := z^(r+1) * q
    have finite : IsFiniteMeasure (t • V).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    change p (nativeSuccessorPairedJetWord c L T a β (fun _ => []) (t • V)) = _
    rw [nativeUVLowestModeProbe_word_eq c L T hn a w β (t • V),
      pair_smul_coefficient V _ (measurable_nativeUVLowestModeTest T w β) 2
        (norm_nativeUVLowestModeTest_le T w β) t]
    simp only [t, V, mul_assoc]
  · intro j hj
    simp only [hoff j hj, tsum_zero]

/-- A weighted variation bound at a larger coupling gives a summable
geometric envelope for the signed lowest-mode series. -/
theorem nativeUVLowestModeSeries_tendsto_of_variation {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (T : ι → ℝ) (hT : Tendsto T l atTop) (w : ℤˣ)
    (U : ι → ℕ → (Fin 2 → Bool × Bool) →
      VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ L r β, IsFiniteMeasure (U L r β).variation]
    [∀ r β, IsFiniteMeasure (V r β).variation]
    (hvar : ∀ r β, Tendsto (fun L => VectorMeasure.etvDist (U L r β) (V r β)) l (𝓝 0))
    (z : ℂ) (R B : ℝ) (hR : 0 < R) (hz : ‖z‖ < R)
    (hdom : ∀ᶠ L in l, ∀ r β, R^(r+1) * (U L r β).variation.real univ ≤ B) :
    Tendsto (fun L => ∑' r : ℕ, z^(r+1) *
      ∑ β, ∫ᵛ y, nativeUVLowestModeTest (T L) w β y ∂[ContinuousLinearMap.mul ℝ ℂ; U L r β]) l
      (𝓝 (∑' r : ℕ, z^(r+1) *
        ∑ β, ∫ᵛ y, nativeUVLowestModeTest 0 w β y ∂[ContinuousLinearMap.mul ℝ ℂ; V r β])) := by
  let b (r : ℕ) := (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * (2*B) * (‖z‖/R)^(r+1)
  have hb : Summable b :=
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hR.le)
      ((div_lt_one hR).mpr hz)).mul_left _).comp_injective Nat.succ_injective
  refine tendsto_tsum_of_dominated_convergence hb (fun r => ?_) ?_
  · exact (tendsto_finsetSum Finset.univ fun β _ =>
      nativeUVLowestModePairing_tendsto_of_variation T hT w β (fun L => U L r β)
        (V r β) (hvar r β)).const_mul _
  · filter_upwards [hdom] with L hL r
    rw [norm_mul, norm_pow]
    have hi (β : Fin 2 → Bool × Bool) :
        ‖∫ᵛ y, nativeUVLowestModeTest (T L) w β y
          ∂[ContinuousLinearMap.mul ℝ ℂ; U L r β]‖ ≤ 2 * (B / R^(r+1)) := by
      refine (VectorMeasure.norm_integral_le_of_norm_le_const
        (B := ContinuousLinearMap.mul ℝ ℂ)
        (Eventually.of_forall (norm_nativeUVLowestModeTest_le (T L) w β))).trans ?_
      have hm : (U L r β).variation.real univ ≤ B / R^(r+1) := by
        apply (le_div_iff₀ (pow_pos hR _)).mpr
        rw [mul_comm]
        exact hL r β
      calc
        _ ≤ 2 * 1 * (U L r β).variation.real univ := by
          gcongr
          exact ContinuousLinearMap.opNorm_mul_le ℝ ℂ
        _ ≤ _ := by rw [mul_one]; gcongr
    calc
      _ ≤ ‖z‖^(r+1) * (∑ β : Fin 2 → Bool × Bool, 2 * (B / R^(r+1))) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun β _ => hi β))
      _ = b r := by
        simp only [b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow]
        ring

end TiltedIsing.Impl.Reference.Packet7R1
