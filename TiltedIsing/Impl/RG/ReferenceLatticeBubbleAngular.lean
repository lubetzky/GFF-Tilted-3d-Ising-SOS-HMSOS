-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleRadial
import TiltedIsing.Impl.RG.ReferenceDensityBubbleRadialIntegral

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter
open scoped Topology

/-- The angular factor for an arbitrary physical transfer. -/
noncomputable def referenceLatticeBubbleAngularFactor
    (ω : Bool) (v : ℝ × ℝ) (θ : ℝ) : ℂ :=
  (((v.1 : ℂ) * (Real.cos θ : ℂ) + (v.2 : ℂ) * (Real.sin θ : ℂ)) *
    (Complex.I * (Real.cos θ : ℂ) +
      (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))))

/-- Angular integration selects the opposite chirality for any real transfer. -/
theorem referenceLatticeBubbleAngularFactor_integral (ω : Bool) (v : ℝ × ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, referenceLatticeBubbleAngularFactor ω v θ) =
      -(Real.pi : ℂ) * referenceDensityDiracDispersion (!ω)
        ((v.1 : ℂ) + Complex.I * (v.2 : ℂ)) := by
  let A : ℝ → ℂ := referenceDensityBubbleUVAngularFactor ω (1, 0)
  let B : ℝ → ℂ := referenceDensityBubbleUVAngularFactor ω (0, 1)
  have hA : Continuous A := by
    change Continuous (fun θ => referenceDensityBubbleUVAngularFactor ω (1, 0) θ)
    cases ω <;> simp only [referenceDensityBubbleUVAngularFactor, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hB : Continuous B := by
    change Continuous (fun θ => referenceDensityBubbleUVAngularFactor ω (0, 1) θ)
    cases ω <;> simp only [referenceDensityBubbleUVAngularFactor, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hAi : IntegrableOn A (Set.Ioo (-Real.pi) Real.pi) :=
    hA.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hBi : IntegrableOn B (Set.Ioo (-Real.pi) Real.pi) :=
    hB.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have heq : referenceLatticeBubbleAngularFactor ω v =
      fun θ => (v.1 : ℂ) * A θ + (v.2 : ℂ) * B θ := by
    funext θ
    cases ω <;> simp [referenceLatticeBubbleAngularFactor, A, B,
      referenceDensityBubbleUVAngularFactor] <;> ring
  rw [heq, integral_add (hAi.const_mul _) (hBi.const_mul _),
    integral_const_mul, integral_const_mul]
  have ha := referenceDensityBubbleUVAngularFactor_integral ω (1, 0)
  have hb := referenceDensityBubbleUVAngularFactor_integral ω (0, 1)
  change (∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ) = _ at ha
  change (∫ θ in Set.Ioo (-Real.pi) Real.pi, B θ) = _ at hb
  rw [ha, hb]
  cases ω <;> simp [referenceDensityDiracDispersion] <;> ring

/-- The radial derivative vanishes inside the profile's unit plateau. -/
theorem referenceLatticeProfile_radial_deriv_zero_of_pos_lt_one
    (χ : ReferenceLatticeProfile) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    deriv (fun t : ℝ => χ.chi (t, 0)) r = 0 := by
  have heq : (fun t : ℝ => χ.chi (t, 0)) =ᶠ[nhds r] fun _ : ℝ => 1 := by
    filter_upwards [Ioi_mem_nhds hr, Iio_mem_nhds hr1] with t ht ht1
    apply χ.chi_one
    simpa [momentumNorm, abs_of_pos ht] using ht1.le
  exact ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq heq).deriv

/-- The full positive radial integral is the universal cutoff moment. -/
theorem referenceLatticeProfile_radial_transition_integral_Ioi (χ : ReferenceLatticeProfile) :
    (∫ r in Set.Ioi (0 : ℝ),
      χ.chi (r, 0) * deriv (fun t : ℝ => χ.chi (t, 0)) r) = -(1 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun r => χ.chi (r, 0) * deriv (fun t : ℝ => χ.chi (t, 0)) r
  have hsubset : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := by
    intro r hr
    change 0 < r
    linarith [hr.1]
  have hzero : ∀ r ∈ Set.Ioi (0 : ℝ) \ Set.Icc (1 : ℝ) 2, f r = 0 := by
    intro r hr
    have hrpos : 0 < r := hr.1
    have hout : r < 1 ∨ 2 < r := by
      have h := hr.2
      simp only [Set.mem_Icc, not_and_or, not_le] at h
      exact h
    rcases hout with hlow | hhigh
    · simp [f, referenceLatticeProfile_radial_deriv_zero_of_pos_lt_one χ hrpos hlow]
    · have hχ : χ.chi (r, 0) = 0 := χ.chi_zero (r, 0) (by
        simpa [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_pos hrpos] using hhigh.le)
      simp [f, hχ]
  have hset : (∫ r in Set.Ioi (0 : ℝ), f r) = ∫ r in Set.Icc (1 : ℝ) 2, f r :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset hzero
  rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  exact referenceLatticeProfile_radial_transition_integral χ

/-- The physical transition integrand factors into radial and angular parts. -/
theorem referenceLatticeBubbleUVIntegrand_polar_factor
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ)
    (r θ : ℝ) (hr : 0 < r) :
    r • referenceLatticeBubbleUVIntegrand χ ω v (r * Real.cos θ, r * Real.sin θ) =
      (2 : ℂ) * ((χ.chi (r, 0) * deriv (fun t : ℝ => χ.chi (t, 0)) r : ℝ) : ℂ) *
        referenceLatticeBubbleAngularFactor ω v θ := by
  let q : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    simpa [add_comm] using Real.sin_sq_add_cos_sq θ
  have hsq : q.1 ^ 2 + q.2 ^ 2 = r ^ 2 := by dsimp [q]; nlinarith [htrig]
  have hnorm : momentumNorm q = r := by
    rw [momentumNorm, hsq, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hcut : χ.chi q = χ.chi (r, 0) := by
    rw [referenceLatticeProfile_chi_eq_radial, hnorm]
  have hderiv : (fderiv ℝ χ.chi q) v =
      deriv (fun t : ℝ => χ.chi (t, 0)) r *
        (v.1 * Real.cos θ + v.2 * Real.sin θ) := by
    rw [referenceLatticeProfile_fderiv_radial χ q v (by rw [hnorm]; exact hr.ne'), hnorm]
    dsimp [q]
    field_simp
    <;> ring
  have hcosReal : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.star_def, ← Complex.cos_conj]
    simp
  have hsinReal : star (Real.sin θ : ℂ) = (Real.sin θ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.star_def, ← Complex.sin_conj]
    simp
  have hcos : star (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
    rw [← Complex.ofReal_cos]
    exact hcosReal
  have hsin : star (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
    rw [← Complex.ofReal_sin]
    exact hsinReal
  have hstar : star (referenceDensityDiracDispersion ω
      ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) =
      (r : ℂ) * (Complex.I * (Real.cos θ : ℂ) +
        (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))) := by
    cases ω <;> simp [q, referenceDensityDiracDispersion, Complex.ofReal_cos, Complex.ofReal_sin, hcos, hsin] <;> ring
  by_cases hlo : r < 1
  · have hd := referenceLatticeProfile_radial_deriv_zero_of_pos_lt_one χ hr hlo
    change r • referenceLatticeBubbleUVIntegrand χ ω v q = _
    rw [referenceLatticeBubbleUVIntegrand, hcut, hderiv, hd]
    simp
  · have hlarge : (1 / 4 : ℝ) ≤ momentumNorm q ^ 2 := by
      rw [hnorm]
      have : 1 ≤ r := le_of_not_gt hlo
      nlinarith
    have hreg : referenceDensityBubbleRegularizedInverse ω q =
        (r : ℂ)⁻¹ * (Complex.I * (Real.cos θ : ℂ) +
          (((if ω then Real.sin θ else -Real.sin θ : ℝ) : ℂ))) := by
      rw [referenceDensityBubbleRegularizedInverse, max_eq_left hlarge, hstar, hnorm]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      push_cast
      field_simp
    change r • referenceLatticeBubbleUVIntegrand χ ω v q = _
    rw [referenceLatticeBubbleUVIntegrand, hcut, hderiv, hreg]
    simp only [referenceLatticeBubbleAngularFactor]
    change (r : ℂ) * _ = _
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

/-- The physical-momentum transition integral is universal. -/
theorem referenceLatticeBubbleUVIntegrand_integral
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ) :
    (∫ q : ℝ × ℝ, referenceLatticeBubbleUVIntegrand χ ω v q) =
      (Real.pi : ℂ) * referenceDensityDiracDispersion (!ω)
        ((v.1 : ℂ) + Complex.I * (v.2 : ℂ)) := by
  let R : ℝ → ℂ := fun r => (χ.chi (r, 0) * deriv (fun t : ℝ => χ.chi (t, 0)) r : ℝ)
  let A : ℝ → ℂ := referenceLatticeBubbleAngularFactor ω v
  have hrad : (∫ r in Set.Ioi (0 : ℝ), R r) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show R = fun r => ((χ.chi (r, 0) * deriv (fun t : ℝ => χ.chi (t, 0)) r : ℝ) : ℂ) by rfl,
      integral_complex_ofReal, referenceLatticeProfile_radial_transition_integral_Ioi]
  have hpolar : (∫ q : ℝ × ℝ, referenceLatticeBubbleUVIntegrand χ ω v q) =
      (2 : ℂ) * (∫ r in Set.Ioi (0 : ℝ), R r) *
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ) := by
    rw [← integral_comp_polarCoord_symm]
    change (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      q.1 • referenceLatticeBubbleUVIntegrand χ ω v (polarCoord.symm q)) = _
    calc
      _ = ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (2 : ℂ) * (R q.1 * A q.2) := by
        apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro q hq
        have hf := referenceLatticeBubbleUVIntegrand_polar_factor χ ω v q.1 q.2 hq.1
        simpa [polarCoord, R, A, mul_assoc] using hf
      _ = (2 : ℂ) * ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          R q.1 * A q.2 := by rw [integral_const_mul]
      _ = _ := by
        rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul]
        ring
  rw [hpolar, hrad, show (∫ θ in Set.Ioo (-Real.pi) Real.pi, A θ) = _ from
    referenceLatticeBubbleAngularFactor_integral ω v]
  push_cast
  ring

/-- A fixed box captures the full dual-coordinate transition integral and the bubble limit. -/
theorem referenceLatticeTorusBubble_tendsto_UVIntegral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto (fun N => referenceLatticeTorusBubble χ B hB N ω p) atTop
      (𝓝 (((referenceLatticeVolume B : ℂ)⁻¹ *
        ∫ x : Fin 2 → ℝ, referenceLatticeBubbleUVIntegrand χ ω
          (referenceLatticePeriodicMomentum B p) (referenceLatticeBubbleDualMap B x)) /
        referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p))) := by
  let R : ℝ := (2 * Real.pi)⁻¹ * (referenceLatticeEntrySum B.transpose * 2) + 1
  have hbox : ∀ (N : ℕ) (k : ReferenceLatticeRetainedMode χ B hB N),
      referenceDensityTorusModeRiemannBase N k.1 ∈
        Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R) := by
    intro N k
    have h := referenceLatticeBubbleDual_retained_base_bound χ B hB N k.1 k.2
    constructor <;> intro i
    · exact (abs_le.mp (h i)).1
    · exact (abs_le.mp (h i)).2
  have hint : (∫ x in Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R),
        referenceLatticeBubbleUVIntegrand χ ω (referenceLatticePeriodicMomentum B p)
          (referenceLatticeBubbleDualMap B x)) =
      ∫ x : Fin 2 → ℝ, referenceLatticeBubbleUVIntegrand χ ω
        (referenceLatticePeriodicMomentum B p) (referenceLatticeBubbleDualMap B x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hnorm : ¬ momentumNorm (referenceLatticeBubbleDualMap B x) ≤ 2 := by
      intro hn
      apply hx
      have hb := referenceLatticeBubbleDualMap_coordinate_bound B hB x hn
      constructor <;> intro i
      · have h := (abs_le.mp (hb i)).1
        dsimp [R]
        linarith
      · have h := (abs_le.mp (hb i)).2
        dsimp [R]
        linarith
    have hz := χ.chi_zero (referenceLatticeBubbleDualMap B x) (le_of_not_ge hnorm)
    simp [referenceLatticeBubbleUVIntegrand, hz]
  simpa only [hint] using
    referenceLatticeTorusBubble_tendsto_UVIntegral_of_box χ B hB ω p hp R hbox

/-- Integration after an invertible matrix change of coordinates on the plane. -/
theorem referenceLatticeBubble_matrix_integral
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (f : ℝ × ℝ → ℂ) (hf : Continuous f) :
    (∫ x : Fin 2 → ℝ, f (referenceLatticeMatrixApply M (x 0, x 1))) =
      |M.det|⁻¹ • ∫ q : ℝ × ℝ, f q := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let g : (Fin 2 → ℝ) → ℂ := fun x => f (e x)
  have hg : StronglyMeasurable g := by
    change StronglyMeasurable (fun x : Fin 2 → ℝ => f (x 0, x 1))
    exact (hf.comp (by fun_prop)).stronglyMeasurable
  have hm : Measurable (Matrix.toLin' M) := (Matrix.toLin' M).toContinuousLinearMap.continuous.measurable
  have happly (x : Fin 2 → ℝ) : e (Matrix.toLin' M x) =
      referenceLatticeMatrixApply M (x 0, x 1) := by
    ext <;> simp [e, MeasurableEquiv.finTwoArrow, referenceLatticeMatrixApply,
      Matrix.toLin'_apply, Matrix.mulVec, Fin.sum_univ_two]
  calc
    _ = ∫ x : Fin 2 → ℝ, g (Matrix.toLin' M x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      change f (referenceLatticeMatrixApply M (x 0, x 1)) = f (e (Matrix.toLin' M x))
      rw [happly]
    _ = ∫ x, g x ∂Measure.map (Matrix.toLin' M) volume :=
      (integral_map_of_stronglyMeasurable hm hg).symm
    _ = |M.det|⁻¹ • ∫ x : Fin 2 → ℝ, g x := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM, integral_smul_measure]
      simp [abs_inv]
    _ = _ := by
      congr 1
      exact (volume_preserving_finTwoArrow ℝ).integral_comp' f

/-- The dual-lattice Jacobian cancels the physical volume normalization. -/
theorem referenceLatticeBubbleUVIntegral_eq_scaledDirac
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (v : ℝ × ℝ) :
    (referenceLatticeVolume B : ℂ)⁻¹ *
      (∫ x : Fin 2 → ℝ, referenceLatticeBubbleUVIntegrand χ ω v
        (referenceLatticeBubbleDualMap B x)) =
      referenceDensityDiracDispersion (!ω) ((v.1 : ℂ) + Complex.I * (v.2 : ℂ)) /
        (4 * Real.pi : ℝ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 * Real.pi) • (B⁻¹).transpose
  have hdet : M.det = (2 * Real.pi) ^ 2 * B.det⁻¹ := by
    simp [M, Matrix.det_smul, Matrix.det_transpose, Matrix.det_nonsing_inv]
  have hM : M.det ≠ 0 := by rw [hdet]; positivity
  have hmap (x : Fin 2 → ℝ) : referenceLatticeBubbleDualMap B x =
      referenceLatticeMatrixApply M (x 0, x 1) := by
    simp [M, referenceLatticeBubbleDualMap, referenceLatticeMatrixApply_smul_matrix]
  have hi := referenceLatticeBubble_matrix_integral M hM
    (referenceLatticeBubbleUVIntegrand χ ω v)
    (referenceLatticeBubbleUVIntegrand_continuous χ ω v)
  have hvol : referenceLatticeVolume B ≠ 0 := (referenceLatticeVolume_pos B hB).ne'
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show (∫ x : Fin 2 → ℝ, referenceLatticeBubbleUVIntegrand χ ω v
      (referenceLatticeBubbleDualMap B x)) =
      (∫ x : Fin 2 → ℝ, referenceLatticeBubbleUVIntegrand χ ω v
        (referenceLatticeMatrixApply M (x 0, x 1))) by simp_rw [hmap], hi,
    referenceLatticeBubbleUVIntegrand_integral]
  rw [hdet]
  simp only [abs_mul, abs_pow, abs_inv, abs_of_pos (show 0 < 2 * Real.pi by positivity),
    mul_inv_rev, inv_inv, referenceLatticeVolume]
  rw [Algebra.smul_def]
  push_cast
  have hbC : ((|B.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hB)
  have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  field_simp [hbC, hpC]
  <;> norm_num
  <;> ring_nf

/-! ### Nonzero-transfer ultraviolet bubble 

Lean statement:
```
theorem referenceLatticeTorusBubble_tendsto_explicit
 (χ : ReferenceLatticeProfile) (B: Matrix (Fin 2) (Fin 2) ℝ) (hB: B.det ≠ 0)
 (ω : Bool) (p: ℤ × ℤ) (hp: p ≠ (0, 0)):
 Tendsto (fun N => referenceLatticeTorusBubble χ B hB N ω p) atTop
 (𝓝 (referenceDensityDiracDispersion (!ω) (referenceLatticePeriodicComplexMomentum B p) /
 ((4 * Real.pi: ℝ) * referenceDensityDiracDispersion ω
 (referenceLatticePeriodicComplexMomentum B p))))
```
* Quantifiers: every admissible radial profile `χ`, invertible real period matrix `B`,
 chirality `ω`, and nonzero integer transfer `p`; the UV cutoff `N` tends to infinity.
* Conclusion: the finite torus bubble converges to the opposite-chirality Dirac symbol
 divided by `4π` times the original-chirality symbol, at the physical transfer momentum.
* The profile and shape are fixed during the UV limit; no profile or shape dependence remains
 in the resulting expression.
-/
/-- The general-lattice nonzero-transfer bubble has the universal ultraviolet limit. -/
theorem referenceLatticeTorusBubble_tendsto_explicit
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto (fun N => referenceLatticeTorusBubble χ B hB N ω p) atTop
      (𝓝 (referenceDensityDiracDispersion (!ω) (referenceLatticePeriodicComplexMomentum B p) /
        ((4 * Real.pi : ℝ) * referenceDensityDiracDispersion ω
          (referenceLatticePeriodicComplexMomentum B p)))) := by
  have h := referenceLatticeTorusBubble_tendsto_UVIntegral χ B hB ω p hp
  rw [referenceLatticeBubbleUVIntegral_eq_scaledDirac χ B hB] at h
  convert h using 1 <;> simp [referenceLatticePeriodicComplexMomentum, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- The universal bubble limit expressed using the existing explicit multiplier. -/
theorem referenceLatticeTorusBubble_tendsto_explicitBubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto (fun N => referenceLatticeTorusBubble χ B hB N ω p) atTop
      (𝓝 (referenceLatticeExplicitBubble B ω p)) := by
  exact referenceLatticeTorusBubble_tendsto_explicit χ B hB ω p hp

/-- The general result recovers the earlier square-lattice multiplier. -/
theorem referenceLatticeTorusBubble_tendsto_explicitBubble_smul_one
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ 0) :
    Tendsto (fun N => referenceLatticeTorusBubble referenceLatticeHoneycombProfile (L • 1)
      (referenceLattice_smul_one_det_ne_zero hL.ne') N ω p) atTop
      (𝓝 (referenceLatticeExplicitBubble (L • 1) ω p)) :=
  referenceLatticeTorusBubble_tendsto_explicitBubble referenceLatticeHoneycombProfile
    (L • 1) (referenceLattice_smul_one_det_ne_zero hL.ne') ω p hp

end TiltedIsing.Impl.RG
