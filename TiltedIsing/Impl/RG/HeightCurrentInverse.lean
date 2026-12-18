-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentCellPoisson
public import TiltedIsing.Impl.Height.TestFourier
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Reality and divergence for the inverse height current (the proof of Theorem 5.58 [`thm:dimer-height-gff`]) -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace SchwartzMap Topology
open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The momentum-space current vanishes wherever the cell spectrum vanishes. -/
noncomputable def packet10CurrentSpectrum (k : ℕ+) (F : 𝓢(Plane, ℝ)) (i : Fin 2)
    (p : Plane) : ℂ :=
  packet10CurrentMultiplier (packet10DiscreteGradientSymbol p) (packet10CellSpectrum k F p) i

private theorem phase_neg_left (p x : Plane) : packet10MomentumPhase (-p) x = star (packet10MomentumPhase p x) := by
  simp [packet10MomentumPhase, inner_neg_left, ← Complex.exp_conj]

private theorem phase_translate_axis (p x : Plane) (i : Fin 2) :
    packet10MomentumPhase p (x - EuclideanSpace.single i 1) - packet10MomentumPhase p x =
      packet10MomentumPhase p x * star (packet10DiscreteGradientSymbol p i) := by
  have harg : inner ℝ p (EuclideanSpace.single i (1 : ℝ)) = p i := by
    simp [EuclideanSpace.inner_single_right]
  simp only [packet10MomentumPhase, inner_sub_right, harg, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    packet10DiscreteGradientSymbol, star_sub, star_one]
  simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, Complex.exp_neg, div_eq_mul_inv]
  rw [mul_comm Complex.I]
  ring

/-- No point of the fundamental momentum square except zero annihilates both symbols. -/
theorem packet10CurrentSymbolNormSq_ne_zero (p : Plane)
    (hp : ∀ i, |p i| ≤ Real.pi) (h0 : p ≠ 0) :
    packet10CurrentSymbolNormSq (packet10DiscreteGradientSymbol p) ≠ 0 := by
  intro hz
  apply h0
  ext i
  have hi := Finset.single_le_sum
    (f := fun j => ‖packet10DiscreteGradientSymbol p j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← packet10CurrentSymbolNormSq, hz] at hi
  have hdi : packet10DiscreteGradientSymbol p i = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (packet10DiscreteGradientSymbol p i)]
  rw [packet10DiscreteGradientSymbol, sub_eq_zero] at hdi
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hdi
  have hn' : p i = (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hn0 : n = 0 := by
    by_contra hn0
    have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h := hp i
    rw [hn', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
    nlinarith [Real.pi_pos]
  simp [hn', hn0]

/-- Cell weights of a real test have conjugate-symmetric spectrum. -/
theorem packet10CellSpectrum_neg (k : ℕ+) (F : 𝓢(Plane, ℝ)) (p : Plane) :
    packet10CellSpectrum k F (-p) = star (packet10CellSpectrum k F p) := by
  have hB : packet10CellFactor (-p) = star (packet10CellFactor p) := by
    simp only [packet10CellFactor, phase_neg_left]
    exact integral_conj (𝕜 := ℂ) (f := fun v => packet10MomentumPhase p v)
  rw [packet10CellSpectrum, packet10CellSpectrum, hB, smul_neg, packet10TestSpectrum_apply,
    logKernelFourierTransform_neg, ← packet10TestSpectrum_apply]
  simp

/-- A conjugate-symmetric spectrum has a real inverse integral. -/
theorem packet10InverseMomentum_star (g : Plane → ℂ)
    (hg : ∀ p, g (-p) = star (g p)) (x : Plane) :
    star (packet10InverseMomentum g x) = packet10InverseMomentum g x := by
  unfold packet10InverseMomentum
  change conj (_ • _) = _
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  rw [← integral_neg_eq_self (fun p => packet10MomentumPhase p x * g p)]
  apply integral_congr_ae
  filter_upwards with p
  rw [phase_neg_left, hg]
  exact map_mul _ _ _

/-- The inverse current is fixed by complex conjugation. -/
theorem packet10InverseCurrent_star (k : ℕ+) (F : 𝓢(Plane, ℝ)) (i : Fin 2) (x : Plane) :
    star (packet10InverseMomentum (packet10CurrentSpectrum k F i) x) =
      packet10InverseMomentum (packet10CurrentSpectrum k F i) x :=
  packet10InverseMomentum_star _ (fun p =>
    packet10DiscreteCurrentMultiplier_neg p _ (packet10CellSpectrum_neg k F) i) x

/-- Off zero the inverse divergence is computed by the lattice symbol. The support condition
restricts the use of the inverse multiplier to the nonzero part of the symbol. -/
theorem packet10InverseCurrent_divergence_of_integrable (k : ℕ+) (F : 𝓢(Plane, ℝ))
    (hint : ∀ i, Integrable (packet10CurrentSpectrum k F i))
    (hs : ∀ p ∈ Function.support (packet10CellSpectrum k F),
      p ≠ 0 ∧ ∀ i, |p i| ≤ Real.pi)
    (x : Plane) :
    (∑ i : Fin 2, (packet10InverseMomentum (packet10CurrentSpectrum k F i)
        (x - EuclideanSpace.single i 1) -
      packet10InverseMomentum (packet10CurrentSpectrum k F i) x)) =
      packet10InverseMomentum (packet10CellSpectrum k F) x := by
  have hi (i : Fin 2) (y : Plane) :
      Integrable (fun p => packet10MomentumPhase p y * packet10CurrentSpectrum k F i p) := by
    apply (hint i).mono
    · have hc : Continuous (fun p => packet10MomentumPhase p y) := by
        unfold packet10MomentumPhase
        fun_prop
      exact hc.aestronglyMeasurable.mul (hint i).aestronglyMeasurable
    · filter_upwards with p
      simp [packet10MomentumPhase_norm]
  have hfi (i : Fin 2) : Integrable (fun p => packet10MomentumPhase p x *
      star (packet10DiscreteGradientSymbol p i) * packet10CurrentSpectrum k F i p) := by
    refine ((hi i (x - EuclideanSpace.single i 1)).sub (hi i x)).congr ?_
    filter_upwards with p
    rw [← phase_translate_axis, sub_mul]
    rfl
  unfold packet10InverseMomentum
  simp_rw [← smul_sub, ← integral_sub (hi _ _) (hi _ _), ← sub_mul, phase_translate_axis,
    ← Finset.smul_sum]
  rw [← integral_finsetSum Finset.univ (fun i _ => hfi i)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  by_cases hp : p ∈ Function.support (packet10CellSpectrum k F)
  · exact packet10CurrentMultiplier_reconstructs _ _
      (packet10CurrentSymbolNormSq_ne_zero p (hs p hp).2 (hs p hp).1)
  · have hz : packet10CellSpectrum k F p = 0 := Function.notMem_support.mp hp
    simp [packet10CurrentSpectrum, packet10CurrentMultiplier, hz]

private theorem cellSpectrum_tsupport_subset (k : ℕ+) (F : 𝓢(Plane, ℝ))
    {ε R : ℝ} (hs : tsupport (packet10TestSpectrum F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) :
    tsupport (packet10CellSpectrum k F) ⊆
      {p : Plane | ε ≤ ‖((k : ℕ) : ℝ) • p‖ ∧ ‖((k : ℕ) : ℝ) • p‖ ≤ R} := by
  apply closure_minimal
  · intro p hp
    apply hs
    apply subset_closure
    apply Function.mem_support.mpr
    intro hz
    exact hp (by simp [packet10CellSpectrum, hz])
  · have hc : Continuous (fun p : Plane => ‖((k : ℕ) : ℝ) • p‖) := by fun_prop
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

/-- Step (ii). On the annular input, the integrable inverse currents have exact lattice
divergence equal to the physical cell weights. The inverse currents are real by
`packet10InverseCurrent_star`. -/
theorem packet10InverseCurrent_divergence (k : ℕ+) (F : 𝓢(Plane, ℝ))
    {ε R : ℝ} (hε : 0 < ε) (hk : R < Real.pi * ((k : ℕ) : ℝ))
    (hs : tsupport (packet10TestSpectrum F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R})
    (z : Fin 2 → ℤ) :
    (∑ i : Fin 2, (packet10InverseMomentum (packet10CurrentSpectrum k F i)
        (referenceLatticePoint z - EuclideanSpace.single i 1) -
      packet10InverseMomentum (packet10CurrentSpectrum k F i) (referenceLatticePoint z))) =
      (heightTestWeight k F (finTwoArrowEquiv ℤ z) : ℂ) := by
  let a : ℝ := ((k : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast k.pos
  have hsAnn := cellSpectrum_tsupport_subset k F hs
  have hsupport (p : Plane) (hp : p ∈ tsupport (packet10CellSpectrum k F)) :
      p ≠ 0 ∧ ∀ i, |p i| ≤ Real.pi := by
    have hpAnn := hsAnn hp
    change ε ≤ ‖a • p‖ ∧ ‖a • p‖ ≤ R at hpAnn
    refine ⟨?_, fun i => ?_⟩
    · intro h
      simpa [h, not_le.mpr hε] using hpAnn.1
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hpAnn
      have hnorm : ‖p‖ < Real.pi := by nlinarith [hpAnn.2]
      exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i :
        |p i| ≤ ‖p‖).trans hnorm.le
  have hcd (i : Fin 2) : Continuous (packet10CurrentSpectrum k F i) := by
    have hd (j : Fin 2) : Continuous (fun p : Plane => packet10DiscreteGradientSymbol p j) := by
      unfold packet10DiscreteGradientSymbol
      fun_prop
    have hden : Continuous (fun p : Plane =>
        ((packet10CurrentSymbolNormSq (packet10DiscreteGradientSymbol p) : ℝ) : ℂ)) := by
      apply Complex.continuous_ofReal.comp
      unfold packet10CurrentSymbolNormSq
      exact continuous_finsetSum _ (fun j _ => (hd j).norm.pow 2)
    have hF : Continuous (packet10CellSpectrum k F) :=
      packet10CellFactor_contDiff.continuous.mul ((packet10TestSpectrum F).continuous.comp
        (by fun_prop))
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ tsupport (packet10CellSpectrum k F)
    · have hnonzero := packet10CurrentSymbolNormSq_ne_zero p (hsupport p hp).2 (hsupport p hp).1
      exact ((hd i).continuousAt.div hden.continuousAt (Complex.ofReal_ne_zero.mpr hnonzero)).mul
        hF.continuousAt
    · have he : packet10CurrentSpectrum k F i =ᶠ[𝓝 p] (0 : Plane → ℂ) := by
        have hc : IsClosed (tsupport (packet10CellSpectrum k F)) := isClosed_closure
        filter_upwards [hc.isOpen_compl.mem_nhds hp] with q hq
        simp [packet10CurrentSpectrum, packet10CurrentMultiplier,
          image_eq_zero_of_notMem_tsupport hq]
      exact continuousAt_const.congr he.symm
  have hcomp (i : Fin 2) : HasCompactSupport (packet10CurrentSpectrum k F i) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (R / a))
    intro p hp
    have hps : p ∈ tsupport (packet10CellSpectrum k F) := by
      apply subset_closure
      by_contra hz
      exact hp (by simp [packet10CurrentSpectrum, packet10CurrentMultiplier,
        Function.notMem_support.mp hz])
    have h := (hsAnn hps).2
    change ‖a • p‖ ≤ R at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
    exact mem_closedBall_zero_iff.mpr ((le_div_iff₀ ha).mpr (by linarith))
  rw [packet10InverseCurrent_divergence_of_integrable k F
    (fun i => (hcd i).integrable_of_hasCompactSupport (hcomp i))
    (fun p hp => hsupport p (subset_closure hp)), packet10InverseMomentum_cellWeight]

end TiltedIsing.Impl.RG.Weak51
