-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalKernels
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Translation averaging of the physical Fourier kernels

§5.4.1 [`sec:infrared-scales`]. This module derives the conservation selector from
translation averaging of the actual lattice Fourier kernel. In particular
one cannot attach a conservation assertion directly to its anchored
relative-coordinate Fourier transform.
-/

public section
open scoped BigOperators Topology
open Filter
namespace TiltedIsing.Impl.RG

/-- Fourier character on the full tuple of lattice positions. -/
@[expose] noncomputable def infraredLatticeFourierPhase {n : ℕ}
    (k : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, sourceMomentumDot (k i)
    (rgIntegerDisplacement (x i))) : ℂ))

/-- Full Fourier characters retain the total physical momentum. -/
theorem infraredLatticeFourierPhase_translate {n : ℕ}
    (k : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ) :
    infraredLatticeFourierPhase k (fun i => x i + a) =
      infraredLatticeFourierPhase k x * Complex.exp (Complex.I *
        (sourceMomentumDot (∑ i, k i) (rgIntegerDisplacement a) : ℂ)) := by
  have hd (v : ℝ × ℝ) (z : ℤ × ℤ) :
      sourceMomentumDot v (rgIntegerDisplacement (z + a)) =
        sourceMomentumDot v (rgIntegerDisplacement z) +
          sourceMomentumDot v (rgIntegerDisplacement a) := by
    simp [sourceMomentumDot, rgIntegerDisplacement, mul_add]
    ring
  have hs : sourceMomentumDot (∑ i, k i) (rgIntegerDisplacement a) =
      ∑ i, sourceMomentumDot (k i) (rgIntegerDisplacement a) := by
    simp [sourceMomentumDot, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul,
      Finset.sum_add_distrib]
  simp only [infraredLatticeFourierPhase, hd, Finset.sum_add_distrib, hs,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  push_cast
  rfl

/-- The actual Fourier coefficient at a specified center translation,
prior to summing or averaging the center (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.centerFourier
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ)
    (a : ℤ × ℤ) : ℂ :=
  ∑' x : RGAnchoredPositionTuple k,
    W.lattice.coefficient (k + 1) α (fun i => x.1 i + a) *
      infraredLatticeFourierPhase (infraredPhysicalMomenta W.fermiPoint α q)
        (fun i => x.1 i + a)

/-- The center-coordinate dependence is a character multiplying the
absolutely convergent reduced coefficient. This derives the conservation
mechanism from W, rather than imposing flavor conservation on W. -/
theorem RenormalizedQuasiparticleInteraction.centerFourier_eq
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) (a : ℤ × ℤ) :
    W.centerFourier k α q a =
      rgOrderedKernelFourier W.lattice k α (infraredPhysicalMomenta W.fermiPoint α q) *
        Complex.exp (Complex.I * (sourceMomentumDot
          (∑ i, infraredPhysicalMomenta W.fermiPoint α q i) (rgIntegerDisplacement a) : ℂ)) := by
  simp only [centerFourier, W.lattice.translation_invariant,
    infraredLatticeFourierPhase_translate, ← mul_assoc, tsum_mul_right]
  rfl

/-- Normalized finite translation average of one character. The use of
N+1 avoids a spurious empty-volume convention. -/
@[expose] noncomputable def infraredCharacterAverage (z : ℂ) (N : ℕ) : ℂ :=
  ((N + 1 : ℕ) : ℂ)⁻¹ * ∑ i ∈ Finset.range (N + 1), z ^ i

/-- Translation averages of unitary characters are bounded by one. -/
theorem infraredCharacterAverage_norm_le (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    ‖infraredCharacterAverage z N‖ ≤ 1 := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  calc
    ‖infraredCharacterAverage z N‖ ≤ ((N : ℝ) + 1)⁻¹ *
        ∑ i ∈ Finset.range (N + 1), ‖z ^ i‖ := by
      rw [infraredCharacterAverage, norm_mul, norm_inv, Complex.norm_natCast]
      push_cast
      exact mul_le_mul_of_nonneg_left (norm_sum_le (Finset.range (N + 1)) (fun i => z ^ i)) (inv_nonneg.mpr hn.le)
    _ = 1 := by simp [norm_pow, hz, hn.ne', inv_mul_cancel₀]

/-- A nontrivial unitary character has an explicit vanishing translation
average; no arithmetic condition on its angle is needed. -/
theorem infraredCharacterAverage_norm_bound (z : ℂ) (hz : ‖z‖ = 1)
    (hne : z ≠ 1) (N : ℕ) :
    ‖infraredCharacterAverage z N‖ ≤ ((N : ℝ) + 1)⁻¹ * (2 / ‖z - 1‖) := by
  rw [infraredCharacterAverage, geom_sum_eq hne, norm_mul, norm_inv,
    Complex.norm_natCast, Nat.cast_add, Nat.cast_one, norm_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

/-- Nontrivial character averages tend to zero. -/
theorem infraredCharacterAverage_tendsto_zero (z : ℂ) (hz : ‖z‖ = 1)
    (hne : z ≠ 1) :
    Tendsto (infraredCharacterAverage z) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun N => infraredCharacterAverage_norm_bound z hz hne N)
  have hi : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [zero_mul] using hi.mul_const (2 / ‖z - 1‖)

/-- The two lattice basis characters of the total physical momentum. -/
@[expose] noncomputable def infraredBasisCharacter (k : ℝ × ℝ) (i : Fin 2) : ℂ :=
  Complex.exp (Complex.I * ((if i = 0 then k.1 else k.2 : ℝ) : ℂ))

/-- Failure of reciprocal-lattice conservation is detected by at least
one lattice basis translation. -/
theorem infraredBasisCharacter_nontrivial {k : ℝ × ℝ}
    (hk : ¬ InfraredReciprocalMomentum k) :
    ∃ i : Fin 2, infraredBasisCharacter k i ≠ 1 := by
  by_contra h
  push_neg at h
  have hx := h 0
  have hy := h 1
  simp only [infraredBasisCharacter, Fin.isValue, ↓reduceIte, Fin.reduceEq] at hx hy
  have hex := Complex.exp_eq_one_iff.mp hx
  have hey := Complex.exp_eq_one_iff.mp hy
  obtain ⟨m, hm⟩ := hex
  obtain ⟨n, hn⟩ := hey
  apply hk
  refine ⟨m, n, ?_⟩
  have hm' := congrArg Complex.im hm
  have hn' := congrArg Complex.im hn
  norm_num [Complex.mul_im, Complex.mul_re] at hm' hn'
  ext <;> dsimp <;> nlinarith [hm', hn']

/-- The square center average factors into its two basis characters. -/
@[expose] noncomputable def infraredSquareCenterAverage (k : ℝ × ℝ)
    (b : ℂ) (N : ℕ) : ℂ :=
  b * infraredCharacterAverage (infraredBasisCharacter k 0) N *
    infraredCharacterAverage (infraredBasisCharacter k 1) N

/-- The actual reduced Fourier coefficient has zero translation-invariant
part whenever total physical momentum is not reciprocal. This estimate
holds for every coefficient b, with no restriction on its flavor labels. -/
theorem infraredSquareCenterAverage_tendsto_zero (k : ℝ × ℝ)
    (hk : ¬ InfraredReciprocalMomentum k) (b : ℂ) :
    Tendsto (infraredSquareCenterAverage k b) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := infraredBasisCharacter_nontrivial hk
  have hn (j : Fin 2) : ‖infraredBasisCharacter k j‖ = 1 := by
    simp [infraredBasisCharacter, Complex.norm_exp]
  have hbound (N : ℕ) : ‖infraredSquareCenterAverage k b N‖ ≤
      ‖b‖ * (((N : ℝ) + 1)⁻¹ * (2 / ‖infraredBasisCharacter k i - 1‖)) := by
    rw [infraredSquareCenterAverage, norm_mul, norm_mul]
    fin_cases i
    · calc
        _ ≤ ‖b‖ * ‖infraredCharacterAverage (infraredBasisCharacter k 0) N‖ * 1 :=
          mul_le_mul_of_nonneg_left (infraredCharacterAverage_norm_le _ (hn 1) N)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (infraredCharacterAverage_norm_bound _ (hn 0) hi N) (norm_nonneg _)
    · calc
        _ ≤ ‖b‖ * 1 * ‖infraredCharacterAverage (infraredBasisCharacter k 1) N‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (infraredCharacterAverage_norm_le _ (hn 0) N) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (infraredCharacterAverage_norm_bound _ (hn 1) hi N) (norm_nonneg _)
  apply squeeze_zero_norm hbound
  have ht := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).mul_const (2 / ‖infraredBasisCharacter k i - 1‖)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, zero_mul, mul_zero] using ht.const_mul ‖b‖

/-- The character average is exactly the square average of the actual
center-dependent Fourier kernel, with no conservation premise. -/
theorem RenormalizedQuasiparticleInteraction.squareCenterAverage_eq
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) (N : ℕ) :
    (((N + 1 : ℕ) : ℂ)⁻¹) ^ 2 *
      (∑ u ∈ Finset.range (N + 1), ∑ v ∈ Finset.range (N + 1),
        W.centerFourier k α q ((u : ℤ), (v : ℤ))) =
      infraredSquareCenterAverage
        (∑ i, infraredPhysicalMomenta W.fermiPoint α q i)
        (rgOrderedKernelFourier W.lattice k α (infraredPhysicalMomenta W.fermiPoint α q)) N := by
  have hp (t : ℝ × ℝ) (u v : ℕ) :
      Complex.exp (Complex.I * (sourceMomentumDot t
        (rgIntegerDisplacement ((u : ℤ), (v : ℤ))) : ℂ)) =
        infraredBasisCharacter t 0 ^ u * infraredBasisCharacter t 1 ^ v := by
    simp only [infraredBasisCharacter, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      ← Complex.exp_nat_mul, ← Complex.exp_add, sourceMomentumDot, rgIntegerDisplacement]
    congr 1
    push_cast
    ring
  simp_rw [W.centerFourier_eq, hp]
  simp only [infraredSquareCenterAverage, infraredCharacterAverage, pow_two,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Both basis characters are one on reciprocal-lattice momentum. -/
theorem infraredBasisCharacter_eq_one {k : ℝ × ℝ}
    (hk : InfraredReciprocalMomentum k) (i : Fin 2) :
    infraredBasisCharacter k i = 1 := by
  obtain ⟨m, n, rfl⟩ := hk
  fin_cases i
  · apply Complex.exp_eq_one_iff.mpr
    refine ⟨m, ?_⟩
    simp only [infraredBasisCharacter, Fin.isValue, ↓reduceIte]
    push_cast
    ring
  · apply Complex.exp_eq_one_iff.mpr
    refine ⟨n, ?_⟩
    simp only [infraredBasisCharacter, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    push_cast
    ring

/-- Translation averaging projects onto the invariant character component.
This is the per-volume Fourier coefficient; its reduced coefficient on
the conserving carrier is unchanged. -/
@[expose] noncomputable def infraredTranslationProjection (k : ℝ × ℝ) (b : ℂ) : ℂ :=
  by
    classical
    exact if InfraredReciprocalMomentum k then b else 0

/-- The conservation selector is derived by averaging, including at
reciprocal momenta. -/
theorem infraredSquareCenterAverage_tendsto (k : ℝ × ℝ) (b : ℂ) :
    Tendsto (infraredSquareCenterAverage k b) atTop
      (𝓝 (infraredTranslationProjection k b)) := by
  classical
  by_cases hk : InfraredReciprocalMomentum k
  · have he (N : ℕ) : infraredCharacterAverage 1 N = 1 := by
      simp [infraredCharacterAverage, Nat.cast_add, Nat.cast_one,
        show (N : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero N]
    have hf : infraredSquareCenterAverage k b = fun _ => b := by
      funext N
      simp [infraredSquareCenterAverage, infraredBasisCharacter_eq_one hk, he]
    rw [hf]
    simpa only [infraredTranslationProjection, if_pos hk] using
      (tendsto_const_nhds (x := b) (f := (atTop : Filter ℕ)))
  · simpa only [infraredTranslationProjection, if_neg hk] using
      infraredSquareCenterAverage_tendsto_zero k hk b

/-- Physical Fourier coefficients of W, with the total-momentum constraint
retained. This is the translation average of the full Fourier kernel,
not a flavor restriction imposed on its anchored coefficient. -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.physicalFourier
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) : ℂ :=
  infraredTranslationProjection (∑ i, infraredPhysicalMomenta W.fermiPoint α q i)
    (rgOrderedKernelFourier W.lattice k α (infraredPhysicalMomenta W.fermiPoint α q))

/-- Translation averaging constructs the physical coefficient from W. -/
theorem RenormalizedQuasiparticleInteraction.physicalFourier_tendsto
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) :
    Tendsto (infraredSquareCenterAverage
      (∑ i, infraredPhysicalMomenta W.fermiPoint α q i)
      (rgOrderedKernelFourier W.lattice k α (infraredPhysicalMomenta W.fermiPoint α q)))
      atTop (𝓝 (W.physicalFourier k α q)) :=
  infraredSquareCenterAverage_tendsto _ _

/-- On the physical carrier the reduced coefficient agrees exactly with
the translation-averaged coefficient. -/
theorem RenormalizedQuasiparticleInteraction.physicalFourier_eq
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : RenormalizedPhysicalMomenta W α) :
    W.physicalFourier k α q.quasi = W.fourier k α q := by
  simp only [physicalFourier, infraredTranslationProjection,
    if_pos q.conservation, fourier]

/-- Cross-flavor balanced quadratic coefficients vanish throughout the
physical field neighborhoods, for every lattice interaction in the class.
No flavor-conservation hypothesis appears. -/
theorem RenormalizedQuasiparticleInteraction.physicalFourier_crossFlavor
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1))
    (q : Fin 2 → ℝ × ℝ) (hq : ∀ i, momentumNorm (q i) ≤ W.radius) :
    W.physicalFourier 1 α q = 0 := by
  have hk : ¬ InfraredReciprocalMomentum
      (∑ i, infraredPhysicalMomenta W.fermiPoint α q i) := by
    intro hc
    exact hne ((⟨q, hq, hc⟩ : RenormalizedPhysicalMomenta W α).quadratic_sameFlavor hb)
  simp only [physicalFourier, infraredTranslationProjection, if_neg hk]

/-- The cross-flavor coefficient vanishes on an actual open neighborhood
of the quasi-particle origin; hence its entire local jet is zero. -/
theorem RenormalizedQuasiparticleInteraction.physicalFourier_crossFlavor_eventually
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1)) :
    W.physicalFourier 1 α =ᶠ[𝓝 0] (fun _ => 0) := by
  have he : ∀ᶠ q : Fin 2 → ℝ × ℝ in 𝓝 0,
      ∀ i, momentumNorm (q i) < W.radius := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun q : Fin 2 → ℝ × ℝ => momentumNorm (q i)) := by
      unfold momentumNorm
      fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa [momentumNorm] using W.radius_pos)
  filter_upwards [he] with q hq
  exact W.physicalFourier_crossFlavor α hb hne q (fun i => (hq i).le)

/-- Both constant and linear local quadratic coefficients are zero in the
cross-flavor sector of a physical interaction (§5.4.1 [`sec:infrared-scales`]). -/
theorem RenormalizedQuasiparticleInteraction.physicalFourier_crossFlavor_localJet
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1)) :
    W.physicalFourier 1 α 0 = 0 ∧
      HasFDerivAt (𝕜 := ℝ) (W.physicalFourier 1 α) 0 0 := by
  have he := W.physicalFourier_crossFlavor_eventually α hb hne
  exact ⟨he.eq_of_nhds, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) (0 : Fin 2 → ℝ × ℝ)).congr_of_eventuallyEq he⟩

end TiltedIsing.Impl.RG
