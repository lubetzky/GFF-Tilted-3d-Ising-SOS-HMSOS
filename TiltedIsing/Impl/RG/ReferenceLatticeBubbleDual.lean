-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleUV
public import TiltedIsing.Impl.RG.ReferenceLatticeTorusSetup

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory
open scoped Topology Pointwise

/-- The dual-lattice map in coordinates, including the Fourier factor. -/
noncomputable def referenceLatticeBubbleDualMap
    (B : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun x := (2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose (x 0, x 1)
  map_add' x y := by
    simp only [referenceLatticeMatrixApply, Pi.add_apply, Prod.smul_mk, smul_eq_mul,
      Prod.mk_add_mk]
    ext <;> dsimp <;> ring
  map_smul' c x := by
    simp only [referenceLatticeMatrixApply, Pi.smul_apply, Prod.smul_mk, smul_eq_mul,
      RingHom.id_apply]
    ext <;> dsimp <;> ring

/-- The dual-lattice coordinate map is uniformly continuous. -/
theorem referenceLatticeBubbleDualMap_uniformContinuous
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    UniformContinuous (referenceLatticeBubbleDualMap B) :=
  (referenceLatticeBubbleDualMap B).toContinuousLinearMap.uniformContinuous

/-- The half-shifted varying-integrand sums converge in dual-lattice coordinates. -/
theorem referenceLatticeBubbleDual_riemann_tendsto
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    Tendsto
      (referenceDensityHalfShiftedComplexRiemannSumSeq (Set.Icc a b)
        (fun n x => (χ.chi (referenceLatticeBubbleDualMap B x) : ℂ) *
          (((χ.chi (referenceLatticeBubbleDualMap B x + (((n + 1 : ℕ) : ℝ)⁻¹) • v) -
             χ.chi (referenceLatticeBubbleDualMap B x - (((n + 1 : ℕ) : ℝ)⁻¹) • v)) /
              (((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω (referenceLatticeBubbleDualMap B x))) atTop
      (𝓝 (∫ x in Set.Icc a b,
        referenceLatticeBubbleUVIntegrand χ ω v (referenceLatticeBubbleDualMap B x))) :=
  referenceLatticeBubbleUV_riemann_tendsto χ ω v _
    (referenceLatticeBubbleDualMap_uniformContinuous B) a b

/-- A finite half-shifted complex Riemann sum is the sum over its sampled cells. -/
theorem referenceLatticeBubbleDual_riemann_eq_finiteSum
    (s : Set (Fin 2 → ℝ)) (F : ℕ → (Fin 2 → ℝ) → ℂ) (n : ℕ)
    [Fintype ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))))] :
    referenceDensityHalfShiftedComplexRiemannSumSeq s F n =
      ((∑ x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
          (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))),
          F n (x.1 + referenceDensityHalfCellShift n)) /
        (((n + 1) ^ 2 : ℕ) : ℂ)) := by
  classical
  let S := s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
    (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  let g : ↑S → ℂ := fun x => F n (x.1 + referenceDensityHalfCellShift n)
  let d : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hsplit :
      ((∑ x : ↑S, (g x).re : ℝ) : ℂ) +
        Complex.I * ((∑ x : ↑S, (g x).im : ℝ) : ℂ) =
          ∑ x : ↑S, g x := by
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, g]
  have hratio :
      (((∑ x : ↑S, (g x).re) / d : ℝ) : ℂ) +
        Complex.I * (((∑ x : ↑S, (g x).im) / d : ℝ) : ℂ) =
          (∑ x : ↑S, g x) / (d : ℂ) := by
    rw [Complex.ofReal_div, ← hsplit, Complex.ofReal_div]
    ring
  simp only [referenceDensityHalfShiftedComplexRiemannSumSeq,
    referenceDensityHalfShiftedRiemannSumSeq, tsum_fintype]
  simpa [d, Nat.cast_pow, Finset.sum_div] using hratio

/-- Reindex a finite complex Riemann sum by the integer pairs of its cells. -/
theorem referenceLatticeBubbleDual_riemann_eq_modeSum
    (s : Set (Fin 2 → ℝ)) (F : ℕ → (Fin 2 → ℝ) → ℂ) (n : ℕ)
    [Fintype ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))))]
    [Fintype {k : ℤ × ℤ // referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k ∈ s}] :
    referenceDensityHalfShiftedComplexRiemannSumSeq s F n =
      (∑ k : {k : ℤ × ℤ // referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k ∈ s},
        F n (referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k.1 +
          referenceDensityHalfCellShift n)) / (((n + 1) ^ 2 : ℕ) : ℂ) := by
  classical
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : m ≠ 0 := by dsimp [m]; positivity
  let R := s ∩ (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  let T := {k : ℤ × ℤ | referenceDensityScaledRiemannPoint m k ∈ s}
  let E := referenceDensityScaledRiemannRegionEquiv m hm s
  letI : Fintype ↑T := by
    change Fintype {k : ℤ × ℤ // referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k ∈ s}
    infer_instance
  have hpoint (x : ↑R) : referenceDensityScaledRiemannPoint m (E x).1 = x.1 := by
    let e := referenceDensityScaledRiemannIntPairEquiv m hm
    let xL : {z : Fin 2 → ℝ // z ∈
        m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))} := ⟨x.1, x.2.2⟩
    have hE : (E x).1 = e xL := by rfl
    rw [hE]
    change m⁻¹ • (referenceDensityRiemannIntPairToLattice (e xL)).1 = x.1
    rw [← referenceDensityScaledRiemannIntPairEquiv_symm_apply m hm]
    exact congrArg Subtype.val (e.symm_apply_apply xL)
  let f : ↑T → ℂ := fun k => F n (referenceDensityScaledRiemannPoint m k.1 +
    referenceDensityHalfCellShift n)
  have hsum : (∑ x : ↑R, F n (x.1 + referenceDensityHalfCellShift n)) =
      ∑ k : ↑T, f k := by
    calc
      _ = ∑ x : ↑R, f (E x) := by
        apply Fintype.sum_congr
        intro x
        simp only [f, hpoint]
      _ = _ := Equiv.sum_comp E f
  rw [referenceLatticeBubbleDual_riemann_eq_finiteSum]
  exact congrArg (fun z : ℂ => z / (((n + 1) ^ 2 : ℕ) : ℂ)) hsum

/-- The standard mesh parameter contains the ultraviolet dyadic meshes as a cofinal
subsequence. -/
theorem referenceLatticeBubbleDual_dyadic_riemann_tendsto
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    Tendsto
      (fun N : ℕ => referenceDensityHalfShiftedComplexRiemannSumSeq (Set.Icc a b)
        (fun n x => (χ.chi (referenceLatticeBubbleDualMap B x) : ℂ) *
          (((χ.chi (referenceLatticeBubbleDualMap B x + (((n + 1 : ℕ) : ℝ)⁻¹) • v) -
             χ.chi (referenceLatticeBubbleDualMap B x - (((n + 1 : ℕ) : ℝ)⁻¹) • v)) /
              (((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω (referenceLatticeBubbleDualMap B x))
        (2 ^ N - 1)) atTop
      (𝓝 (∫ x in Set.Icc a b,
        referenceLatticeBubbleUVIntegrand χ ω v (referenceLatticeBubbleDualMap B x))) := by
  have hpow : Tendsto (fun N : ℕ => (2 : ℕ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (referenceLatticeBubbleDual_riemann_tendsto χ ω v B a b).comp
    ((tendsto_sub_atTop_nat 1).comp hpow)

/-- Rescaling the half-shifted integer coordinates matches rescaling the physical mode. -/
theorem referenceLatticeBubbleDualMap_mode (B : Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℤ × ℤ) (t : ℝ) :
    referenceLatticeBubbleDualMap B
      (fun i => t * (if i = 0 then (k.1 : ℝ) + 1 / 2 else (k.2 : ℝ) + 1 / 2)) =
      t • referenceLatticeModeMomentum B k := by
  simp only [referenceLatticeBubbleDualMap, LinearMap.coe_mk, AddHom.coe_mk,
    referenceLatticeModeMomentum, referenceDensityModeCoordinate, referenceLatticeMatrixApply,
    Prod.smul_mk, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  ext <;> dsimp <;> ring

/-- The half-cell center maps to the rescaled general-lattice momentum. -/
theorem referenceLatticeBubbleDualMap_riemannCenter
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k) =
      (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k := by
  apply Prod.ext <;>
    simp [referenceLatticeBubbleDualMap, referenceLatticeModeMomentum,
      referenceLatticeMatrixApply, referenceDensityModeCoordinate,
      referenceDensityTorusModeRiemannCenter, referenceDensityTorusBubbleRiemannIndex,
      referenceDensityRiemannIntPairToLattice_apply, referenceDensityTorusModeRiemannBase,
      referenceDensityHalfCellShift, referenceDensityPhysicalCutoffScale,
      referenceDensityUVScale, Prod.smul_mk]
  <;> field_simp
  <;> ring

/-- Translating an antiperiodic mode adds the corresponding periodic momentum. -/
theorem referenceLatticeModeMomentum_add_periodic
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k p : ℤ × ℤ) :
    referenceLatticeModeMomentum B (k + p) =
      referenceLatticeModeMomentum B k + referenceLatticePeriodicMomentum B p := by
  ext <;> simp [referenceLatticeModeMomentum, referenceLatticePeriodicMomentum,
    referenceLatticeMatrixApply, referenceDensityModeCoordinate] <;> ring

/-- The cutoff at a translated mode is the profile at the translated scaled momentum. -/
theorem referenceLatticeCutoffMultiplier_add_periodic
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (k p : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier χ B N (k + p) =
      χ.chi ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k +
        (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticePeriodicMomentum B p) := by
  rw [referenceLatticeCutoffMultiplier, referenceLatticeModeMomentum_add_periodic, smul_add]

/-- The negative translated cutoff uses the same scaled periodic momentum. -/
theorem referenceLatticeCutoffMultiplier_sub_periodic
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (k p : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier χ B N (k - p) =
      χ.chi ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k -
        (referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticePeriodicMomentum B p) := by
  have h := referenceLatticeModeMomentum_add_periodic B (k - p) p
  have hc : k - p + p = k := by abel
  rw [hc] at h
  rw [referenceLatticeCutoffMultiplier]
  congr 1
  rw [show referenceLatticeModeMomentum B (k - p) =
    referenceLatticeModeMomentum B k - referenceLatticePeriodicMomentum B p by rw [h]; abel,
    smul_sub]

/-- The inverse coordinate map recovers either coordinate of the dual-lattice map. -/
theorem referenceLatticeBubbleDualMap_recover
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : Fin 2 → ℝ) :
    (x 0, x 1) = (2 * Real.pi)⁻¹ •
      referenceLatticeMatrixApply B.transpose (referenceLatticeBubbleDualMap B x) := by
  change (x 0, x 1) = (2 * Real.pi)⁻¹ •
    referenceLatticeMatrixApply B.transpose
      ((2 * Real.pi) • referenceLatticeMatrixApply (B⁻¹).transpose (x 0, x 1))
  rw [referenceLatticeMatrixApply_smul, referenceLatticeMatrixApply_mul,
    referenceLattice_transpose_mul_inv_transpose B hB, referenceLatticeMatrixApply_one,
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The preimage of the radius-two cutoff disk lies in a fixed coordinate box. -/
theorem referenceLatticeBubbleDualMap_coordinate_bound
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : Fin 2 → ℝ)
    (hx : momentumNorm (referenceLatticeBubbleDualMap B x) ≤ 2) :
    ∀ i, |x i| ≤ (2 * Real.pi)⁻¹ * (referenceLatticeEntrySum B.transpose * 2) := by
  have hE : 0 ≤ referenceLatticeEntrySum B.transpose := by
    simp only [referenceLatticeEntrySum]
    positivity
  obtain ⟨h0, h1⟩ := referenceLatticeMatrixApply_abs_le B.transpose
    (referenceLatticeBubbleDualMap B x)
  have hp : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hb : referenceLatticeEntrySum B.transpose *
      momentumNorm (referenceLatticeBubbleDualMap B x) ≤
      referenceLatticeEntrySum B.transpose * 2 := mul_le_mul_of_nonneg_left hx hE
  have hrec := referenceLatticeBubbleDualMap_recover B hB x
  have hc0 := congrArg Prod.fst hrec
  have hc1 := congrArg Prod.snd hrec
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc0 hc1
  intro i
  fin_cases i
  · change |x 0| ≤ _
    rw [hc0, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (h0.trans hb) hp.le
  · change |x 1| ≤ _
    rw [hc1, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (h1.trans hb) hp.le

/-- Every retained mode has its unshifted Riemann point in one fixed box. -/
theorem referenceLatticeBubbleDual_retained_base_bound
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (k : ℤ × ℤ) (hk : referenceLatticeCutoffMultiplier χ B N k ≠ 0) :
    ∀ i, |referenceDensityTorusModeRiemannBase N k i| ≤
      (2 * Real.pi)⁻¹ * (referenceLatticeEntrySum B.transpose * 2) + 1 := by
  have hrad : momentumNorm (referenceLatticeBubbleDualMap B
      (referenceDensityTorusModeRiemannCenter N k)) ≤ 2 := by
    rw [referenceLatticeBubbleDualMap_riemannCenter]
    by_contra h
    apply hk
    exact χ.chi_zero _ (le_of_not_ge h)
  have hc := referenceLatticeBubbleDualMap_coordinate_bound B hB _ hrad
  have hs (i : Fin 2) : |referenceDensityHalfCellShift
      (referenceDensityTorusBubbleRiemannIndex N) i| ≤ 1 := by
    simp only [referenceDensityHalfCellShift, Pi.smul_apply, smul_eq_mul, mul_one]
    have hn : (1 : ℝ) ≤ ((referenceDensityTorusBubbleRiemannIndex N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    rw [abs_of_nonneg (by positivity)]
    exact (inv_le_one₀ (by positivity)).2 (by linarith)
  intro i
  have hcenter : referenceDensityTorusModeRiemannCenter N k i =
      referenceDensityTorusModeRiemannBase N k i +
        referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N) i := rfl
  have ht := abs_sub (referenceDensityTorusModeRiemannCenter N k i)
    (referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N) i)
  have hci := hc i
  rw [hcenter] at hci
  rw [hcenter, add_sub_cancel_right] at ht
  linarith [hs i]

/-- A single bounded coordinate box contains all retained Riemann cells at every UV scale. -/
theorem referenceLatticeBubbleDual_retained_mem_box
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    ∃ R : ℝ, ∀ (N : ℕ) (k : ℤ × ℤ),
      referenceLatticeCutoffMultiplier χ B N k ≠ 0 →
      referenceDensityTorusModeRiemannBase N k ∈
        Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R) := by
  refine ⟨(2 * Real.pi)⁻¹ * (referenceLatticeEntrySum B.transpose * 2) + 1, ?_⟩
  intro N k hk
  have h := referenceLatticeBubbleDual_retained_base_bound χ B hB N k hk
  constructor <;> intro i
  · exact (abs_le.mp (h i)).1
  · exact (abs_le.mp (h i)).2

end TiltedIsing.Impl.RG
