-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellOuterNonnegative
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellUniformReadout
public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianPhysical
import Mathlib.Tactic

/-! # Centered shell readouts on a period cell -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- A centered shell-pair readout is bounded by its period-cell Gaussian mass
whenever the centered weight is pointwise dominated by the Gaussian weight. -/
theorem referenceLatticeTorusShellPair_centered_readout_le_cell
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (h j : ℤ) (ω ν : Bool)
    (v : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℂ) (v₀ : ℂ)
    (hi : Integrable (fun x => (v x - v₀) * referenceLatticeTorusShellPair χ B h j ω ν x)
      (referenceLatticePeriodQuotientMeasure B hB))
    (hv : ∀ x : ℝ × ℝ, ‖v (QuotientAddGroup.mk x) - v₀‖ₑ ≤
      referenceLatticeCenteredGaussianWeight B x) :
    ‖∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ B h j ω ν x
      ∂referenceLatticePeriodQuotientMeasure B hB‖ₑ ≤
    ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      referenceLatticeCenteredGaussianWeight B x *
        ‖referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x)‖ₑ := by
  rw [referenceLatticePeriodQuotientMeasure_complex_integral B hB _ hi.aestronglyMeasurable]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  rw [enorm_mul]
  exact mul_le_mul_left (hv x) _

/-- The two centered outer rectangles vanish uniformly on compact shape
families for weights dominated by the centered periodized Gaussian. -/
theorem referenceLatticeTorusShellPair_outer_centered_readout_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 → ∀ ω ν : Bool,
      ∀ (v : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)) → ℂ) (v₀ : ℂ),
      (∀ h j, Integrable (fun x => (v x - v₀) *
        referenceLatticeTorusShellPair χ (t • B) h j ω ν x)
        (referenceLatticePeriodQuotientMeasure (t • B) hB)) →
      (∀ x : ℝ × ℝ, ‖v (QuotientAddGroup.mk x) - v₀‖ₑ ≤
        referenceLatticeCenteredGaussianWeight (t • B) x) →
      ‖(∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
          ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ (t • B) h j ω ν x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB) +
      (∑ h ∈ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
          ∫ x, (v x - v₀) * referenceLatticeTorusShellPair χ (t • B) h j ω ν x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB)‖ₑ ≤ ENNReal.ofReal ε := by
  obtain ⟨H₀, htail⟩ := referenceLatticeTorusShellPair_outer_twoRectangles_tail_small χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM ω ν v v₀ hi hv
  apply (enorm_add_le _ _).trans
  apply (add_le_add ?_ ?_).trans (htail H N hH hHN B hBK t ht hB M hM ω ν)
  all_goals
    refine (enorm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro h hh
    refine (enorm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    exact referenceLatticeTorusShellPair_centered_readout_le_cell χ (t • B) hB h j ω ν v v₀ (hi h j) hv

/-- The periodized Gaussian as a complex-valued function on the physical torus. -/
@[expose] noncomputable def referenceLatticeQuotientGaussian
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) → ℂ :=
  Quotient.lift (fun x => (referenceLatticePeriodizedGaussian B x : ℂ)) (by
    intro x y hxy
    obtain ⟨m, hm⟩ := QuotientAddGroup.leftRel_apply.mp hxy
    change referenceLatticePeriodHom B m = -x + y at hm
    have hy : y = x + referenceLatticePeriodHom B m := by rw [hm]; abel
    rw [hy, referenceLatticePeriodizedGaussian_add_period])

/-- The quotient Gaussian has the prescribed periodized value at every representative. -/
theorem referenceLatticeQuotientGaussian_mk
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    referenceLatticeQuotientGaussian B (QuotientAddGroup.mk x) =
      (referenceLatticePeriodizedGaussian B x : ℂ) := rfl

/-- Centering the quotient Gaussian gives exactly the cell weight. -/
theorem referenceLatticeQuotientGaussian_centered_enorm
    (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    ‖referenceLatticeQuotientGaussian B (QuotientAddGroup.mk x) -
      (referenceLatticePeriodizedGaussian B 0 : ℂ)‖ₑ =
      referenceLatticeCenteredGaussianWeight B x := by
  simp [referenceLatticeQuotientGaussian_mk, referenceLatticeCenteredGaussianWeight,
    ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

/-- The periodized Gaussian is continuous on the physical period quotient. -/
theorem referenceLatticeQuotientGaussian_continuous
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Continuous (referenceLatticeQuotientGaussian B) := by
  apply (QuotientAddGroup.isQuotientMap_mk (referenceLatticePeriodSubgroup B)).continuous_iff.mpr
  simp only [Function.comp_def, referenceLatticeQuotientGaussian_mk]
  have heq : (fun x : ℝ × ℝ => (referenceLatticePeriodizedGaussian B x : ℂ)) =
      fun x => ∑' p : ℤ × ℤ, ((|B.det|⁻¹ : ℝ) : ℂ) * referenceLatticeGaussianSample B p *
        Complex.exp (Complex.I * (((referenceLatticePeriodicMomentum B p).1 * x.1 +
          (referenceLatticePeriodicMomentum B p).2 * x.2 : ℝ) : ℂ)) := by
    funext x
    exact referenceLatticePeriodizedGaussian_fourier B hB x
  rw [heq]
  apply continuous_tsum (u := fun p : ℤ × ℤ => |B.det|⁻¹ * ‖referenceLatticeGaussianSample B p‖)
  · intro p
    fun_prop
  · exact (referenceLatticeGaussianSample_summable B hB).mul_left _
  · intro p x
    simp [norm_mul, Complex.norm_exp]

/-- The value at the origin of the periodized Gaussian is uniformly bounded
on compact unit-area shapes and all dilations at least one. -/
theorem referenceLatticePeriodizedGaussian_zero_compact_uniform
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ _hB : (t • B).det ≠ 0,
      ‖(referenceLatticePeriodizedGaussian (t • B) 0 : ℂ)‖ ≤ C := by
  obtain ⟨a, ha, hco⟩ := referenceLattice_compact_dilated_coercivity K hK hdet
  let f : ℤ × ℤ → ℝ := fun n => Real.pi⁻¹ *
    Real.exp (-(a^2 * ((n.1 : ℝ)^2 + (n.2 : ℝ)^2)))
  have hs : Summable f := by
    simpa only [f, mul_assoc, neg_mul] using (summable_lattice_gaussian (sq_pos_of_pos ha)).mul_left Real.pi⁻¹
  refine ⟨∑' n, f n, tsum_nonneg (fun _ => by dsimp [f]; positivity), ?_⟩
  intro B hBK t ht hB
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (referenceLatticePeriodizedGaussian_pos (t • B) hB 0).le]
  unfold referenceLatticePeriodizedGaussian
  apply (referenceLatticePeriodizedGaussian_summable (t • B) hB 0).tsum_le_tsum _ hs
  intro n
  have hc := hco B hBK t (by linarith) ((n.1 : ℝ), (n.2 : ℝ))
  have ht' : a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤
      momentumNorm (referenceLatticePeriodHom (t • B) n) := by
    have hn := momentumNorm_nonneg ((n.1 : ℝ), (n.2 : ℝ))
    change t * a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤ _ at hc
    change t * a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤
      momentumNorm (referenceLatticePeriodHom (t • B) n) at hc
    nlinarith [mul_nonneg ha.le hn, mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg ha.le hn)]
  have hsq : a^2 * ((n.1 : ℝ)^2 + (n.2 : ℝ)^2) ≤
      (referenceLatticePeriodHom (t • B) n).1^2 +
        (referenceLatticePeriodHom (t • B) n).2^2 := by
    have h₁ : momentumNorm ((n.1 : ℝ), (n.2 : ℝ))^2 =
        (n.1 : ℝ)^2 + (n.2 : ℝ)^2 := by
      unfold momentumNorm; exact Real.sq_sqrt (by positivity)
    have h₂ : momentumNorm (referenceLatticePeriodHom (t • B) n)^2 =
        (referenceLatticePeriodHom (t • B) n).1^2 +
          (referenceLatticePeriodHom (t • B) n).2^2 := by
      unfold momentumNorm; exact Real.sq_sqrt (by positivity)
    have hx : 0 ≤ a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) := mul_nonneg ha.le (momentumNorm_nonneg _)
    have hz := mul_self_le_mul_self hx ht'
    have hz' : (a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)))^2 ≤
        momentumNorm (referenceLatticePeriodHom (t • B) n)^2 := by nlinarith
    rw [mul_pow, h₁, h₂] at hz'
    exact hz'
  dsimp [f]
  simp only [zero_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
  exact Real.exp_le_exp.mpr (by linarith)

/-- The Gaussian-dominated weighted outer readout is uniformly small after
combining the centered tail with the zero-bubble increment. -/
theorem referenceLatticeTorusShellPair_outer_weighted_gaussian_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ (ω : Bool) (v : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)) → ℂ) (v₀ : ℂ),
      ‖v₀‖ ≤ C →
      (∀ h j, Integrable (referenceLatticeTorusShellPair χ (t • B) h j ω ω)
        (referenceLatticePeriodQuotientMeasure (t • B) hB)) →
      (∀ h j, Integrable (fun x => v x * referenceLatticeTorusShellPair χ (t • B) h j ω ω x)
        (referenceLatticePeriodQuotientMeasure (t • B) hB)) →
      (∀ x : ℝ × ℝ, ‖v (QuotientAddGroup.mk x) - v₀‖ₑ ≤
        referenceLatticeCenteredGaussianWeight (t • B) x) →
      ‖(∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
          ∫ x, v x * referenceLatticeTorusShellPair χ (t • B) h j ω ω x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB) +
      (∑ h ∈ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
          ∫ x, v x * referenceLatticeTorusShellPair χ (t • B) h j ω ω x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB)‖ ≤ ε := by
  obtain ⟨H₁, hc⟩ := referenceLatticeTorusShellPair_outer_centered_readout_tail_small χ K hK hdet (ε/2) (by positivity)
  obtain ⟨H₂, hw⟩ := referenceLatticeTorusShellPair_outer_weighted_uniform_centering_error χ K hK hdet C (ε/2) hC (by positivity)
  refine ⟨max H₁ H₂, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM hz ω v v₀ hv₀ hf hv hdom
  have hi (h j : ℤ) : Integrable (fun x => (v x - v₀) *
      referenceLatticeTorusShellPair χ (t • B) h j ω ω x)
      (referenceLatticePeriodQuotientMeasure (t • B) hB) := by
    convert (hv h j).sub ((hf h j).const_mul v₀) using 1
    funext x
    simp [sub_mul]
  have hc' := hc H N (le_trans (le_max_left _ _) hH) hHN B hBK t ht hB M hM ω ω v v₀ hi hdom
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hc'
  have hw' := hw H N (le_trans (le_max_right _ _) hH) hHN B hBK t ht hB M hM.le hz ω v v₀ hv₀ hf hv
  linarith

/-- The periodized Gaussian weighted outer shell readout tends uniformly to
zero over compact unit-area shapes and all dilations at least one. -/
theorem referenceLatticeTorusShellPair_outer_periodizedGaussian_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ ω : Bool,
      ‖(∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
          ∫ x, referenceLatticeQuotientGaussian (t • B) x *
            referenceLatticeTorusShellPair χ (t • B) h j ω ω x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB) +
      (∑ h ∈ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
          ∫ x, referenceLatticeQuotientGaussian (t • B) x *
            referenceLatticeTorusShellPair χ (t • B) h j ω ω x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB)‖ ≤ ε := by
  have hne : ∀ B ∈ K, B.det ≠ 0 := by
    intro B hBK hz
    have := hdet B hBK
    simp [hz] at this
  obtain ⟨C, hC, hc⟩ := referenceLatticePeriodizedGaussian_zero_compact_uniform K hK hne
  obtain ⟨H₀, htail⟩ := referenceLatticeTorusShellPair_outer_weighted_gaussian_tail_small χ K hK hdet C ε hC hε
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM hz ω
  apply htail H N hH hHN B hBK t ht hB M hM hz ω
    (referenceLatticeQuotientGaussian (t • B)) (referenceLatticePeriodizedGaussian (t • B) 0 : ℂ)
    (hc B hBK t ht hB)
  · intro h j
    exact referenceLatticePeriodQuotientMeasure_complex_integrable_continuous _ _ _
      (referenceLatticeTorusShellPair_continuous χ (t • B) hB h j ω ω)
  · intro h j
    exact referenceLatticePeriodQuotientMeasure_complex_integrable_continuous _ _ _
      ((referenceLatticeQuotientGaussian_continuous (t • B) hB).mul
        (referenceLatticeTorusShellPair_continuous χ (t • B) hB h j ω ω))
  · intro x
    exact (referenceLatticeQuotientGaussian_centered_enorm (t • B) x).le

/-- The Gaussian-weighted shell-square readouts are uniformly Cauchy in the
ultraviolet cutoff, with an arbitrary vanishing lower cutoff. -/
theorem referenceLatticeTorusShellPair_periodizedGaussian_square_uniform_cauchy
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 →
      (∀ k, referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (t • B)) M k = 0) →
      ∀ ω : Bool,
      ‖(∑ h ∈ Finset.Icc (M+1) (N : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
          ∫ x, referenceLatticeQuotientGaussian (t • B) x *
            referenceLatticeTorusShellPair χ (t • B) h j ω ω x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB) -
      (∑ h ∈ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (H : ℤ),
          ∫ x, referenceLatticeQuotientGaussian (t • B) x *
            referenceLatticeTorusShellPair χ (t • B) h j ω ω x
            ∂referenceLatticePeriodQuotientMeasure (t • B) hB)‖ ≤ ε := by
  obtain ⟨H₀, htail⟩ := referenceLatticeTorusShellPair_outer_periodizedGaussian_tail_small χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM hz ω
  have hsub : Finset.Icc (M+1) (H : ℤ) ⊆ Finset.Icc (M+1) (N : ℤ) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    constructor <;> omega
  rw [referenceLattice_shellRectangle_sub _ _ hsub]
  exact htail H N hH hHN B hBK t ht hB M hM hz ω

end TiltedIsing.Impl.RG
