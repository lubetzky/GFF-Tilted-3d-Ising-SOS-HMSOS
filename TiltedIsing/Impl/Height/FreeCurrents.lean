-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic

/-!
# Free density cycles

All-order algebraic cancellation infrastructure for the proof of Lemma 5.55 [`lem:reference-density-gaussian`], §5.7.3 [`sec:height-gaussianity`].
The local-integrability estimate and ultraviolet cutoff limit are separate analytic claims.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace TiltedIsing.Impl.Height

/-- One connected free density cycle at adapted complex positions, §5.7.3 [`sec:height-gaussianity`].
At collisions the reciprocal is totalized; this definition alone does not specify the
distributional extension of any individual cycle. -/
noncomputable def freeDensityCycle {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) : ℂ :=
  ∏ i, (z i - z (σ i))⁻¹

/-- The product for a cycle obtained by inserting a new vertex `u` in the directed edge
`i → σ i`. This is the cycle weight in §5.7.3 [`sec:height-gaussianity`] after deleting a marked vertex. -/
noncomputable def freeDensityCycleInsertion {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) (u : ℂ) (i : Fin m) : ℂ := by
  classical
  exact (z i - u)⁻¹ * (u - z (σ i))⁻¹ *
    ∏ j ∈ Finset.univ.erase i, (z j - z (σ j))⁻¹

/-- A representative of the connected free density-cycle sum, §5.7.3 [`sec:height-gaussianity`].
For pairwise distinct positions, each cycle is indexed uniquely by deleting the marked
vertex at `0`, retaining the cycle on the other vertices, and recording the edge in which
`0` is reinserted. Values on collision diagonals are chosen to be zero. Identifying this
representative with the termwise locally-integrable extension of the source cycles requires
the separate local-integrability and ultraviolet-limit estimates. -/
noncomputable def freeDensityCycleSum {m : ℕ} (z : Fin m → ℂ) : ℂ := by
  classical
  by_cases hm : 3 ≤ m
  · let c : Fin (m - 1 + 1) → Fin m := Fin.cast (by omega)
    let q : Fin (m - 1) → ℂ := fun i => z (c i.succ)
    let anchor : Fin (m - 1 + 1) := ⟨0, by omega⟩
    let u : ℂ := z (c anchor)
    exact if hz : Function.Injective z then
      ∑ σ : Equiv.Perm (Fin (m - 1)),
        if σ.IsCycle ∧ σ.support = Finset.univ then
          ∑ i, freeDensityCycleInsertion q σ u i
        else 0
    else 0
  · exact 0

/-- Inserting `u` in the edge `i → σ i` factors as a difference of the two endpoint
resolvents. -/
theorem freeDensityCycleInsertion_eq {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) (u : ℂ) (hu : ∀ i, z i ≠ u)
    (hedge : ∀ i, z i ≠ z (σ i)) (i : Fin m) :
    freeDensityCycleInsertion z σ u i =
      freeDensityCycle z σ * ((z i - u)⁻¹ - (z (σ i) - u)⁻¹) := by
  classical
  have hprod : freeDensityCycle z σ = (z i - z (σ i))⁻¹ *
      ∏ j ∈ Finset.univ.erase i, (z j - z (σ j))⁻¹ := by
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hpartial : (z i - u)⁻¹ * (u - z (σ i))⁻¹ =
      (z i - z (σ i))⁻¹ * ((z i - u)⁻¹ - (z (σ i) - u)⁻¹) := by
    have hi : z i - u ≠ 0 := sub_ne_zero.mpr (hu i)
    have hj : z (σ i) - u ≠ 0 := sub_ne_zero.mpr (hu (σ i))
    have he : z i - z (σ i) ≠ 0 := sub_ne_zero.mpr (hedge i)
    have hj' : u - z (σ i) ≠ 0 := sub_ne_zero.mpr (hu (σ i)).symm
    field_simp
    ring
  rw [freeDensityCycleInsertion, hprod, hpartial]
  ring

/-- Reversing all arrows of a cycle contributes one minus sign per vertex. -/
theorem freeDensityCycle_inverse {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) :
    freeDensityCycle z σ⁻¹ = (-1 : ℂ)^m * freeDensityCycle z σ := by
  classical
  unfold freeDensityCycle
  rw [← Equiv.prod_comp σ (fun i => (z i - z (σ⁻¹ i))⁻¹)]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hterm (i : Fin m) : (z (σ i) - z i)⁻¹ = -(z i - z (σ i))⁻¹ := by
    rw [← neg_sub (z i) (z (σ i)), inv_neg]
  simp_rw [hterm]
  simp [Finset.prod_neg]

/-- For a fixed cycle, summing over all edges in which a new vertex can be inserted gives
zero by partial fractions (§5.7.3 [`sec:height-gaussianity`]). -/
theorem freeDensityCycleInsertion_sum {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) (u : ℂ) (hu : ∀ i, z i ≠ u)
    (hedge : ∀ i, z i ≠ z (σ i)) :
    (∑ i, freeDensityCycleInsertion z σ u i) = 0 := by
  classical
  simp_rw [freeDensityCycleInsertion_eq z σ u hu hedge]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Equiv.sum_comp σ (fun i => (z i - u)⁻¹), sub_self, mul_zero]

/-- The full connected cycle sum vanishes for every order `m ≥ 3`, including its chosen
values on collision diagonals. The insertion indexing is the finite-cycle decomposition used
in §5.7.3 [`sec:height-gaussianity`]. -/
theorem freeDensityCycleSum_eq_zero {m : ℕ} (hm : 3 ≤ m) (z : Fin m → ℂ) :
    freeDensityCycleSum z = 0 := by
  classical
  simp only [freeDensityCycleSum, dite_eq_left hm]
  split_ifs with hz
  · let c : Fin (m - 1 + 1) → Fin m := Fin.cast (by omega)
    let q : Fin (m - 1) → ℂ := fun i => z (c i.succ)
    let anchor : Fin (m - 1 + 1) := ⟨0, by omega⟩
    let u : ℂ := z (c anchor)
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hσ : σ.IsCycle ∧ σ.support = Finset.univ
    · simp only [ite_eq_left hσ]
      have hedge : ∀ i : Fin (m - 1), q i ≠ q (σ i) := by
        intro i hi
        have hidx : i ≠ σ i := by
          intro heq
          have hmem : i ∈ σ.support := by
            rw [hσ.2]
            simp
          have hnot : i ∉ σ.support := by
            rw [Equiv.Perm.mem_support]
            intro hne
            exact hne heq.symm
          exact hnot hmem
        apply hidx
        apply Fin.succ_injective _
        exact (Fin.cast_injective (by omega)) (hz (by simpa [q] using hi))
      have hu' : ∀ i : Fin (m - 1), q i ≠ u := by
        intro i hi
        have hcast : c i.succ = c anchor := hz (by simpa [q, u] using hi)
        have hne : i.succ ≠ anchor := by
          intro heq
          have hv := congrArg Fin.val heq
          simp [anchor] at hv
        exact hne ((Fin.cast_injective (by omega)) hcast)
      exact freeDensityCycleInsertion_sum q σ u hu' hedge
    · simp [hσ]
  · rfl

/-- The odd-order reversal cancellation is a corollary of the stronger all-order identity.
The termwise distributional statement is proved in `FreeCurrentsPhysical`. -/
theorem freeDensityCycleSum_odd {m : ℕ} (_hm : Odd m) (z : Fin m → ℂ) :
    freeDensityCycleSum z = 0 := by
  by_cases hlarge : 3 ≤ m
  · exact freeDensityCycleSum_eq_zero hlarge z
  · simp [freeDensityCycleSum, hlarge]

/-- The distribution represented by the connected free density-cycle sum on the adapted
complex position carrier, using the representative above. The source step is at §5.7.3 [`sec:height-gaussianity`]. Its identification with the cutoff-removed termwise distribution is supplied
by the separate local-integrability and ultraviolet-limit estimates. -/
noncomputable def freeDensityCycleDistribution {m : ℕ}
    (φ : (Fin m → ℂ) → ℂ) : ℂ :=
  ∫ z, φ z * freeDensityCycleSum z ∂(Measure.pi fun _ : Fin m => (volume : Measure ℂ))

/-- At every source order at least three, the adapted connected free density-cycle
distribution vanishes.  The integral is paired against an arbitrary test function, so in
particular it vanishes on Schwartz tests, including tests which meet collision diagonals. -/
theorem freeDensityCycleDistribution_eq_zero {m : ℕ} (hm : 3 ≤ m)
    (φ : (Fin m → ℂ) → ℂ) :
    freeDensityCycleDistribution φ = 0 := by
  unfold freeDensityCycleDistribution
  simp_rw [freeDensityCycleSum_eq_zero hm]
  simp

/-- The chosen representative of the full connected cycle sum is integrable on the adapted
position space at every order `m ≥ 3`. -/
theorem freeDensityCycleSum_integrable {m : ℕ} (hm : 3 ≤ m) :
    Integrable (fun z : Fin m → ℂ => freeDensityCycleSum z)
      (Measure.pi fun _ : Fin m => (volume : Measure ℂ)) := by
  have hzero : (fun z : Fin m → ℂ => freeDensityCycleSum z) = fun _ => (0 : ℂ) := by
    funext z
    exact freeDensityCycleSum_eq_zero hm z
  rw [hzero]
  simp

/-- The distributional cancellation clause of the proof of Lemma 5.55 [`lem:reference-density-gaussian`], with source order
quantified before its test function as in the source. -/
theorem freeCurrentsDistributionalCancellation :
    ∀ m : ℕ, 3 ≤ m → ∀ φ : (Fin m → ℂ) → ℂ,
      freeDensityCycleDistribution φ = 0 := by
  intro m hm φ
  exact freeDensityCycleDistribution_eq_zero hm φ

/-- The two adapted chiral dispersions in complex momentum coordinates.  The two choices are
`p` and its complex conjugate, so their quotient is the bounded multiplier described at
§5.7.3 [`sec:height-gaussianity`]. -/
def freeCurrentDispersion (ω : Bool) (p : ℂ) : ℂ :=
  if ω then p else star p

/-- The dimensionless chiral ratio `D_{-ω}/D_ω`, with totalized value
zero at the origin. Its identification with the actual position-space bubble, including
the normalization constant π, is proved in `FreeCurrentsSource`. -/
noncomputable def freeCurrentBubbleMultiplier (ω : Bool) (p : ℂ) : ℂ :=
  freeCurrentDispersion (!ω) p / freeCurrentDispersion ω p

/-- The chiral bubble multiplier is bounded by one in the source normalization. -/
theorem freeCurrentBubbleMultiplier_norm_le_one (ω : Bool) (p : ℂ) :
    ‖freeCurrentBubbleMultiplier ω p‖ ≤ 1 := by
  by_cases hp : p = 0
  · subst p
    simp [freeCurrentBubbleMultiplier, freeCurrentDispersion]
  · cases ω <;> simp [freeCurrentBubbleMultiplier, freeCurrentDispersion, hp,
      RCLike.star_def]

/-- Away from zero momentum the denominator in the bubble ratio is nonzero, and the
multiplier is exactly `D_{-ω}/D_ω`. -/
theorem freeCurrentBubbleMultiplier_eq_ratio_of_ne_zero (ω : Bool) (p : ℂ)
    (hp : p ≠ 0) :
    freeCurrentDispersion ω p ≠ 0 ∧
      freeCurrentBubbleMultiplier ω p = freeCurrentDispersion (!ω) p /
        freeCurrentDispersion ω p := by
  constructor
  · cases ω <;> simp [freeCurrentDispersion, hp, RCLike.star_def]
  · rfl

/-- The totalized chiral bubble multiplier is measurable, including at zero momentum. -/
theorem freeCurrentBubbleMultiplier_measurable (ω : Bool) :
    Measurable (fun p : ℂ => freeCurrentBubbleMultiplier ω p) := by
  have hdisp (ε : Bool) : Measurable (fun p : ℂ => freeCurrentDispersion ε p) := by
    cases ε <;> simp [freeCurrentDispersion] <;> fun_prop
  exact (hdisp (!ω)).div (hdisp ω)

/-- A source direction is a pair of Schwartz Fourier profiles, one for each chirality. -/
abbrev FreeCurrentSchwartzSource := Bool → SchwartzMap ℂ ℂ

/-- The Schwartz decay of a source profile makes the bounded bubble pairing absolutely
integrable in momentum space. -/
theorem freeCurrentBubbleIntegrand_integrable (ω : Bool) (f : SchwartzMap ℂ ℂ) :
    Integrable (fun p => f p * f p * freeCurrentBubbleMultiplier ω p) volume := by
  let S : ℝ := SchwartzMap.seminorm ℂ 0 0 f
  have hbase : Integrable (fun p : ℂ => ‖f p‖) volume := by
    simpa using SchwartzMap.integrable_pow_mul volume f 0
  have hmeas : AEStronglyMeasurable
      (fun p : ℂ => f p * f p * freeCurrentBubbleMultiplier ω p) volume := by
    have hfmeas : Measurable (fun p : ℂ => f p) :=
      (SchwartzMap.continuous f).measurable
    exact ((hfmeas.mul hfmeas).mul (freeCurrentBubbleMultiplier_measurable ω)).aestronglyMeasurable
  apply hbase.const_mul S |>.mono' hmeas
  filter_upwards with p
  have hf : ‖f p‖ ≤ S := SchwartzMap.norm_le_seminorm ℂ f p
  have hC := freeCurrentBubbleMultiplier_norm_le_one ω p
  calc
    ‖f p * f p * freeCurrentBubbleMultiplier ω p‖ = ‖f p‖ * ‖f p‖ *
    ‖freeCurrentBubbleMultiplier ω p‖ := by simp
    _ ≤ S * ‖f p‖ * ‖freeCurrentBubbleMultiplier ω p‖ := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      · exact norm_nonneg _
    _ ≤ S * ‖f p‖ * 1 := by
      exact mul_le_mul_of_nonneg_left hC (by positivity)
    _ = S * ‖f p‖ := by ring

/-- The free propagator is diagonal in chirality, §5.7.3 [`sec:height-gaussianity`]. The scalar kernels
are parameters here so the cancellation applies both before and after cutoff removal. -/
noncomputable def freeChiralPropagator {V : Type*} (g : Bool → V → ℂ)
    (ω ω' : Bool) (x : V) : ℂ := if ω = ω' then g ω x else 0

/-- A connected cycle with the actual chirality labels at its two ends. -/
noncomputable def freeChiralCycle {V : Type*} [Sub V] {m : ℕ}
    (g : Bool → V → ℂ) (χ : Fin m → Bool) (x : Fin m → V)
    (σ : Equiv.Perm (Fin m)) : ℂ :=
  ∏ i, freeChiralPropagator g (χ i) (χ (σ i)) (x i - x (σ i))

/-- A full connected cycle with nonconstant chirality contains an off-diagonal
propagator, so its product vanishes, independently of the scalar kernel. -/
theorem freeChiralCycle_eq_zero_of_mixed {V : Type*} [Sub V] {m : ℕ}
    (g : Bool → V → ℂ) (χ : Fin m → Bool) (x : Fin m → V)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hs : σ.support = Finset.univ)
    (hχ : ∃ i j, χ i ≠ χ j) : freeChiralCycle g χ x σ = 0 := by
  classical
  have hedge : ∃ i, χ i ≠ χ (σ i) := by
    by_contra! h
    obtain ⟨i, j, hij⟩ := hχ
    have hn (a : Fin m) : σ a ≠ a := by
      have ha : a ∈ σ.support := hs ▸ Finset.mem_univ a
      simpa only [Equiv.Perm.mem_support] using ha
    obtain ⟨n, hn⟩ := hσ.exists_pow_eq (hn i) (hn j)
    have hp (n : ℕ) : χ ((σ ^ n) i) = χ i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← h, ih]
    exact hij ((hp n).symm.trans (congrArg χ hn))
  obtain ⟨i, hi⟩ := hedge
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [freeChiralPropagator, hi]

/-- The mixed connected coefficient is the integral of the full-cycle sum of
diagonal free propagators, rather than a conditional assignment of zero. -/
noncomputable def freeMixedChiralityCoefficient {m : ℕ} (χ : Fin m → Bool)
    (φ : (Fin m → ℂ) → ℂ) : ℂ := by
  classical
  exact ∫ x, (∑ σ : Equiv.Perm (Fin m),
    if σ.IsCycle ∧ σ.support = Finset.univ then
      freeChiralCycle (fun ω z => (freeCurrentDispersion ω z)⁻¹) χ x σ else 0) * φ x

/-- Mixed connected coefficients vanish because every connected cycle contains a
zero propagator. This argument also applies to any cutoff kernels. -/
theorem freeMixedChiralityCoefficient_eq_zero {m : ℕ} (χ : Fin m → Bool)
    (hχ : ∃ i j, χ i ≠ χ j) (φ : (Fin m → ℂ) → ℂ) :
    freeMixedChiralityCoefficient χ φ = 0 := by
  classical
  have hz (x : Fin m → ℂ) : (∑ σ : Equiv.Perm (Fin m),
      if σ.IsCycle ∧ σ.support = Finset.univ then
        freeChiralCycle (fun ω z => (freeCurrentDispersion ω z)⁻¹) χ x σ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    split_ifs with hσ
    · exact freeChiralCycle_eq_zero_of_mixed _ χ x σ hσ.1 hσ.2 hχ
    · rfl
  simp only [freeMixedChiralityCoefficient, hz, zero_mul, integral_zero]

end TiltedIsing.Impl.Height
