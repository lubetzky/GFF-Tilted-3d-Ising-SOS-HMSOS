-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleDual
public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleWard

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Bornology MeasureTheory
open scoped BigOperators Pointwise Topology

/-- The chiral Dirac symbol commutes with real rescaling. -/
theorem referenceLatticeBubble_dirac_real_scale (ω : Bool) (t : ℝ) (z : ℂ) :
    referenceDensityDiracDispersion ω ((t : ℂ) * z) =
      (t : ℂ) * referenceDensityDiracDispersion ω z := by
  cases ω <;> simp [referenceDensityDiracDispersion] <;> ring

/-- The complex momentum at a sampled cell is the scaled torus momentum. -/
theorem referenceLatticeBubble_center_complex (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (k : ℤ × ℤ) :
    let q := referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k)
    ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) =
      ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℝ) * referenceLatticeTorusMomentum B k := by
  rw [referenceLatticeBubbleDualMap_riemannCenter]
  simp [referenceLatticeTorusMomentum, Prod.smul_mk]
  ring

/-- Each uncut propagator rescales into the reciprocal symbol at the Riemann center. -/
theorem referenceLatticeBubble_uncut_rescale (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeUncutMultiplier B ω k =
      ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) *
        (referenceDensityDiracDispersion ω
          (((referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k)).1 : ℂ) +
            Complex.I * ((referenceLatticeBubbleDualMap B
              (referenceDensityTorusModeRiemannCenter N k)).2 : ℂ)))⁻¹ := by
  rw [referenceLatticeBubble_center_complex, referenceLatticeBubble_dirac_real_scale]
  have hs : (referenceDensityPhysicalCutoffScale N : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    dsimp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
    positivity
  simp only [referenceLatticeUncutMultiplier, Complex.ofReal_inv, mul_inv_rev, inv_inv]
  field_simp

/-- The translated Ward sum can be restricted to the retained loop modes. -/
theorem referenceLatticeTorusBubble_wardDifference_finite
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) *
        referenceLatticeTorusBubble χ B hB N ω p =
      (referenceLatticeVolume B : ℂ)⁻¹ *
        ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          (referenceLatticeCutoffMultiplier χ B N k.1 : ℂ) *
            ((referenceLatticeCutoffMultiplier χ B N (k.1 + p) : ℂ) -
              (referenceLatticeCutoffMultiplier χ B N (k.1 - p) : ℂ)) *
            referenceLatticeUncutMultiplier B ω k.1 := by
  rw [referenceLatticeTorusBubble_wardDifference]
  congr 1
  symm
  exact referenceLatticeRetainedMode_sum_eq_tsum χ B hB N
    (fun k => (referenceLatticeCutoffMultiplier χ B N k : ℂ) *
      ((referenceLatticeCutoffMultiplier χ B N (k + p) : ℂ) -
        (referenceLatticeCutoffMultiplier χ B N (k - p) : ℂ)) *
      referenceLatticeUncutMultiplier B ω k) (by intro k hk; simp [hk])

/-- Exact UV rescaling of the finite Ward difference. -/
theorem referenceLatticeTorusBubble_wardDifference_rescaled
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) *
        referenceLatticeTorusBubble χ B hB N ω p =
      (referenceLatticeVolume B : ℂ)⁻¹ *
        ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) *
        ∑ k : ReferenceLatticeRetainedMode χ B hB N,
          (referenceLatticeCutoffMultiplier χ B N k.1 : ℂ) *
            ((referenceLatticeCutoffMultiplier χ B N (k.1 + p) : ℂ) -
              (referenceLatticeCutoffMultiplier χ B N (k.1 - p) : ℂ)) *
            (referenceDensityDiracDispersion ω
              (((referenceLatticeBubbleDualMap B
                  (referenceDensityTorusModeRiemannCenter N k.1)).1 : ℂ) +
                Complex.I * ((referenceLatticeBubbleDualMap B
                  (referenceDensityTorusModeRiemannCenter N k.1)).2 : ℂ)))⁻¹ := by
  rw [referenceLatticeTorusBubble_wardDifference_finite]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro k
  rw [referenceLatticeBubble_uncut_rescale B N ω k.1]
  ring

/-- On a sufficiently fine mesh, a sampled regularized quotient is exactly the
rescaled summand of the finite Ward identity. -/
theorem referenceLatticeBubble_sampledQuotient_eq_wardTerm
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (ω : Bool) (p k : ℤ × ℤ)
    (hsmall : momentumNorm ((referenceDensityPhysicalCutoffScale N)⁻¹ •
      referenceLatticePeriodicMomentum B p) ≤ 1 / 2) :
    let δ := (referenceDensityPhysicalCutoffScale N)⁻¹
    let q := referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k)
    (δ : ℂ) * (χ.chi q : ℂ) *
        (((χ.chi (q + δ • referenceLatticePeriodicMomentum B p) -
          χ.chi (q - δ • referenceLatticePeriodicMomentum B p)) / δ : ℝ) : ℂ) *
        referenceDensityBubbleRegularizedInverse ω q =
      (referenceLatticeCutoffMultiplier χ B N k : ℂ) *
        ((referenceLatticeCutoffMultiplier χ B N (k + p) : ℂ) -
          (referenceLatticeCutoffMultiplier χ B N (k - p) : ℂ)) *
        (referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))⁻¹ := by
  have hδ : (referenceDensityPhysicalCutoffScale N)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    dsimp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
    positivity
  have h := referenceLatticeBubbleUV_quotient_eq_wardTerm χ ω
    (referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k))
    ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticePeriodicMomentum B p)
    (referenceDensityPhysicalCutoffScale N)⁻¹ hδ hsmall
  rw [referenceLatticeCutoffMultiplier_add_periodic,
    referenceLatticeCutoffMultiplier_sub_periodic]
  simpa [referenceLatticeBubbleDualMap_riemannCenter, referenceLatticeCutoffMultiplier,
    div_eq_mul_inv] using h

/-- At fixed lattice and transfer, the rescaled shift eventually lies inside the
inner cutoff plateau. -/
theorem referenceLatticeBubble_shift_eventually_small
    (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      momentumNorm ((referenceDensityPhysicalCutoffScale N)⁻¹ •
        referenceLatticePeriodicMomentum B p) ≤ 1 / 2 := by
  have hpow : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hscale (N : ℕ) : (referenceDensityPhysicalCutoffScale N)⁻¹ =
      (1 / 2 : ℝ) ^ N := by
    simp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale, inv_pow]
  have hshift : Filter.Tendsto
      (fun N : ℕ => (referenceDensityPhysicalCutoffScale N)⁻¹ •
        referenceLatticePeriodicMomentum B p) Filter.atTop (nhds 0) := by
    simpa only [hscale, zero_smul] using
      hpow.smul (tendsto_const_nhds : Filter.Tendsto
        (fun _ : ℕ => referenceLatticePeriodicMomentum B p) Filter.atTop
        (nhds (referenceLatticePeriodicMomentum B p)))
  have hc : Continuous momentumNorm := by fun_prop [momentumNorm]
  have hn := hc.continuousAt.tendsto.comp hshift
  have he : ∀ᶠ N : ℕ in Filter.atTop,
      momentumNorm ((referenceDensityPhysicalCutoffScale N)⁻¹ •
        referenceLatticePeriodicMomentum B p) < 1 / 2 := by
    have hevent := hn.eventually
      (show Set.Iio (1 / 2 : ℝ) ∈ nhds (momentumNorm 0) by
        simpa [momentumNorm] using (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
    simpa only [Function.comp_apply, Set.mem_Iio] using hevent
  exact he.mono (fun _ h => le_of_lt h)

/-- A sampled sum may be restricted to the retained modes whenever the sampled
integrand vanishes off the cutoff support and the box contains that support. -/
theorem referenceLatticeBubble_riemann_eq_retainedSum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (s : Set (Fin 2 → ℝ)) (F : ℕ → (Fin 2 → ℝ) → ℂ)
    [Fintype ↑(s ∩ (((referenceDensityTorusBubbleRiemannIndex N + 1 : ℕ) : ℝ)⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))))]
    [Fintype {k : ℤ × ℤ // referenceDensityScaledRiemannPoint
      ((referenceDensityTorusBubbleRiemannIndex N + 1 : ℕ) : ℝ) k ∈ s}]
    (hbox : ∀ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceDensityTorusModeRiemannBase N k.1 ∈ s)
    (hzero : ∀ k : ℤ × ℤ, referenceLatticeCutoffMultiplier χ B N k = 0 →
      F (referenceDensityTorusBubbleRiemannIndex N)
        (referenceDensityTorusModeRiemannCenter N k) = 0) :
    referenceDensityHalfShiftedComplexRiemannSumSeq s F
        (referenceDensityTorusBubbleRiemannIndex N) =
      (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        F (referenceDensityTorusBubbleRiemannIndex N)
          (referenceDensityTorusModeRiemannCenter N k.1)) /
        (((referenceDensityTorusBubbleRiemannIndex N + 1) ^ 2 : ℕ) : ℂ) := by
  classical
  let n := referenceDensityTorusBubbleRiemannIndex N
  let T := {k : ℤ × ℤ // referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k ∈ s}
  let U : Set T := {k | referenceLatticeCutoffMultiplier χ B N k.1 ≠ 0}
  have hbase (k : ℤ × ℤ) : referenceDensityScaledRiemannPoint ((n + 1 : ℕ) : ℝ) k =
      referenceDensityTorusModeRiemannBase N k := by
    rw [referenceDensityTorusModeRiemannBase_eq_scaledRiemannPoint]
    simp [n, referenceDensityTorusBubbleRiemannIndex_add_one]
  let f : T → ℂ := fun k => F n (referenceDensityTorusModeRiemannCenter N k.1)
  have hfiltered : (∑ k : T, f k) = ∑ k : ↑U, f k.1 := by
    calc
      _ = ∑ k : T, if k ∈ U then f k else 0 := by
        apply Fintype.sum_congr
        intro k
        by_cases hk : k ∈ U
        · simp [hk]
        · have hz : referenceLatticeCutoffMultiplier χ B N k.1 = 0 := by
            simpa [U] using hk
          simp [hk, f, n, hzero k.1 hz]
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp [U]) _
  let E : ReferenceLatticeRetainedMode χ B hB N ≃ ↑U :=
    { toFun := fun k => ⟨⟨k.1, by rw [hbase]; exact hbox k⟩, k.2⟩
      invFun := fun k => ⟨k.1.1, k.2⟩
      left_inv := by intro k; apply Subtype.ext; rfl
      right_inv := by intro k; apply Subtype.ext; apply Subtype.ext; rfl }
  have hsum : (∑ k : T, f k) =
      ∑ k : ReferenceLatticeRetainedMode χ B hB N,
        F n (referenceDensityTorusModeRiemannCenter N k.1) := by
    rw [hfiltered]
    exact (Equiv.sum_comp E (fun k : ↑U => f k.1)).symm
  rw [referenceLatticeBubbleDual_riemann_eq_modeSum]
  congr 1
  change (∑ k : T, F n (referenceDensityScaledRiemannPoint
    ((n + 1 : ℕ) : ℝ) k.1 + referenceDensityHalfCellShift n)) = _
  calc
    _ = ∑ k : T, f k := by
      apply Fintype.sum_congr
      intro k
      rw [hbase]
      rfl
    _ = _ := hsum

/-- A bounded region contains finitely many points of a scaled Riemann lattice. -/
theorem referenceLatticeBubble_scaledRegion_finite
    (s : Set (Fin 2 → ℝ)) (hs : IsBounded s) (m : ℝ) (hm : m ≠ 0) :
    (s ∩ (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))).Finite := by
  classical
  let S := s ∩ (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  have hfinite : (m • s ∩
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))).Finite :=
    ZSpan.setFinite_inter _ (IsBounded.smul₀ hs m)
  let e : ↑S ≃ ↑(m • s ∩ (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))) :=
    Equiv.subtypeEquiv (Equiv.smulRight hm) (fun x => by
      dsimp [S, Equiv.smulRight_apply]
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hxS, hxL⟩
        exact ⟨(Set.smul_mem_smul_set_iff₀ hm s x).mpr hxS,
          (Set.mem_inv_smul_set_iff₀ hm
            (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)) x).mp hxL⟩
      · rintro ⟨hxS, hxL⟩
        exact ⟨(Set.smul_mem_smul_set_iff₀ hm s x).mp hxS,
          (Set.mem_inv_smul_set_iff₀ hm
            (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)) x).mpr hxL⟩)
  letI : Finite ↑(m • s ∩ (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))) :=
    hfinite.to_subtype
  exact Finite.of_equiv _ e.symm

/-- The corresponding integer labels of sampled cells in a bounded region are finite. -/
theorem referenceLatticeBubble_scaledModeRegion_finite
    (s : Set (Fin 2 → ℝ)) (hs : IsBounded s) (m : ℝ) (hm : m ≠ 0) :
    {k : ℤ × ℤ | referenceDensityScaledRiemannPoint m k ∈ s}.Finite := by
  letI : Finite ↑(s ∩ (m⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))) :=
    (referenceLatticeBubble_scaledRegion_finite s hs m hm).to_subtype
  exact Finite.of_equiv _ (referenceDensityScaledRiemannRegionEquiv m hm s)

/-- The varying UV integrand sampled on the dual lattice. -/
noncomputable def referenceLatticeBubbleRiemannIntegrand
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : Bool) (p : ℤ × ℤ) (n : ℕ) (x : Fin 2 → ℝ) : ℂ :=
  let q := referenceLatticeBubbleDualMap B x
  let δ := (((n + 1 : ℕ) : ℝ)⁻¹)
  (χ.chi q : ℂ) *
    (((χ.chi (q + δ • referenceLatticePeriodicMomentum B p) -
      χ.chi (q - δ • referenceLatticePeriodicMomentum B p)) / δ : ℝ) : ℂ) *
    referenceDensityBubbleRegularizedInverse ω q

/-- The Dirac-weighted bubble is the dual-coordinate Riemann sum on any bounded
box containing all retained cells, once the shift lies in the cutoff plateau. -/
theorem referenceLatticeTorusBubble_eq_UVRiemannSum_of_box_of_small
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (ω : Bool) (p : ℤ × ℤ) (s : Set (Fin 2 → ℝ)) (hs : IsBounded s)
    (hbox : ∀ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceDensityTorusModeRiemannBase N k.1 ∈ s)
    (hsmall : momentumNorm ((referenceDensityPhysicalCutoffScale N)⁻¹ •
      referenceLatticePeriodicMomentum B p) ≤ 1 / 2) :
    referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) *
        referenceLatticeTorusBubble χ B hB N ω p =
      (referenceLatticeVolume B : ℂ)⁻¹ *
        referenceDensityHalfShiftedComplexRiemannSumSeq s
          (referenceLatticeBubbleRiemannIntegrand χ B ω p)
          (referenceDensityTorusBubbleRiemannIndex N) := by
  classical
  let n := referenceDensityTorusBubbleRiemannIndex N
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : m ≠ 0 := by dsimp [m]; positivity
  letI : Fintype ↑(s ∩ (m⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))) :=
    (referenceLatticeBubble_scaledRegion_finite s hs m hm).fintype
  letI : Fintype {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} :=
    (referenceLatticeBubble_scaledModeRegion_finite s hs m hm).fintype
  have hscale : m = referenceDensityPhysicalCutoffScale N := by
    dsimp [m, n, referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
    rw [referenceDensityTorusBubbleRiemannIndex_add_one]
    norm_cast
  have hzero (k : ℤ × ℤ) (hk : referenceLatticeCutoffMultiplier χ B N k = 0) :
      referenceLatticeBubbleRiemannIntegrand χ B ω p n
        (referenceDensityTorusModeRiemannCenter N k) = 0 := by
    have hcut : χ.chi ((referenceDensityPhysicalCutoffScale N)⁻¹ •
        referenceLatticeModeMomentum B k) = 0 := by
      simpa [referenceLatticeCutoffMultiplier] using hk
    simp [referenceLatticeBubbleRiemannIntegrand, referenceLatticeBubbleDualMap_riemannCenter,
      hcut]
  have hriemann := referenceLatticeBubble_riemann_eq_retainedSum χ B hB N s
    (referenceLatticeBubbleRiemannIntegrand χ B ω p) hbox hzero
  let f : ReferenceLatticeRetainedMode χ B hB N → ℂ := fun k =>
    referenceLatticeBubbleRiemannIntegrand χ B ω p n
      (referenceDensityTorusModeRiemannCenter N k.1)
  have hterm (k : ReferenceLatticeRetainedMode χ B hB N) :
      ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) * f k =
      (referenceLatticeCutoffMultiplier χ B N k.1 : ℂ) *
        ((referenceLatticeCutoffMultiplier χ B N (k.1 + p) : ℂ) -
          (referenceLatticeCutoffMultiplier χ B N (k.1 - p) : ℂ)) *
        (referenceDensityDiracDispersion ω
          (((referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k.1)).1 : ℂ) +
            Complex.I * ((referenceLatticeBubbleDualMap B
              (referenceDensityTorusModeRiemannCenter N k.1)).2 : ℂ)))⁻¹ := by
    simpa [f, referenceLatticeBubbleRiemannIntegrand, ← hscale, m, mul_assoc] using
      referenceLatticeBubble_sampledQuotient_eq_wardTerm χ B N ω p k.1 hsmall
  rw [referenceLatticeTorusBubble_wardDifference_rescaled]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun (k : ReferenceLatticeRetainedMode χ B hB N) _ => hterm k)
  rw [← hsum, ← Finset.mul_sum]
  rw [hriemann]
  change _ = (referenceLatticeVolume B : ℂ)⁻¹ *
    ((∑ k : ReferenceLatticeRetainedMode χ B hB N, f k) /
      (((n + 1) ^ 2 : ℕ) : ℂ))
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [← hscale]
  push_cast
  dsimp [m] at hmc ⊢
  field_simp
  push_cast
  ring

/-- The Dirac-weighted bubble converges to the transition integral on a fixed
dual-coordinate box containing all retained cells. -/
theorem referenceLatticeTorusBubbleDirac_mul_tendsto_UVIntegral_of_box
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) (R : ℝ)
    (hbox : ∀ (N : ℕ) (k : ReferenceLatticeRetainedMode χ B hB N),
      referenceDensityTorusModeRiemannBase N k.1 ∈
        Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)) :
    Tendsto (fun N => referenceDensityDiracDispersion ω
        (referenceLatticePeriodicComplexMomentum B p) *
          referenceLatticeTorusBubble χ B hB N ω p) atTop
      (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ *
        ∫ x in Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R),
          referenceLatticeBubbleUVIntegrand χ ω (referenceLatticePeriodicMomentum B p)
            (referenceLatticeBubbleDualMap B x))) := by
  let s : Set (Fin 2 → ℝ) := Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)
  have hlimit := (referenceLatticeBubbleDual_dyadic_riemann_tendsto χ ω
    (referenceLatticePeriodicMomentum B p) B (fun _ => -R) (fun _ => R)).const_mul
      ((referenceLatticeVolume B : ℂ)⁻¹)
  change Tendsto (fun N : ℕ => (referenceLatticeVolume B : ℂ)⁻¹ *
    referenceDensityHalfShiftedComplexRiemannSumSeq s
      (referenceLatticeBubbleRiemannIntegrand χ B ω p)
      (referenceDensityTorusBubbleRiemannIndex N)) atTop _ at hlimit
  have heq : ∀ᶠ N : ℕ in atTop,
      referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) *
          referenceLatticeTorusBubble χ B hB N ω p =
        (referenceLatticeVolume B : ℂ)⁻¹ *
          referenceDensityHalfShiftedComplexRiemannSumSeq s
            (referenceLatticeBubbleRiemannIntegrand χ B ω p)
            (referenceDensityTorusBubbleRiemannIndex N) := by
    filter_upwards [referenceLatticeBubble_shift_eventually_small B p] with N hN
    exact referenceLatticeTorusBubble_eq_UVRiemannSum_of_box_of_small χ B hB N ω p s
      (Metric.isBounded_Icc _ _) (hbox N) hN
  apply hlimit.congr'
  filter_upwards [heq] with N hN
  exact hN.symm

/-- A fixed dual-coordinate box gives the ultraviolet limit of the weighted bubble. -/
theorem referenceLatticeTorusBubbleDirac_mul_tendsto_some_UVIntegral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) :
    ∃ R : ℝ, Tendsto (fun N => referenceDensityDiracDispersion ω
        (referenceLatticePeriodicComplexMomentum B p) *
          referenceLatticeTorusBubble χ B hB N ω p) atTop
      (𝓝 ((referenceLatticeVolume B : ℂ)⁻¹ *
        ∫ x in Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R),
          referenceLatticeBubbleUVIntegrand χ ω (referenceLatticePeriodicMomentum B p)
            (referenceLatticeBubbleDualMap B x))) := by
  obtain ⟨R, hR⟩ := referenceLatticeBubbleDual_retained_mem_box χ B hB
  refine ⟨R, referenceLatticeTorusBubbleDirac_mul_tendsto_UVIntegral_of_box χ B hB ω p R ?_⟩
  intro N k
  exact hR N k.1 k.2

/-- At nonzero transfer the bubble itself converges to the integral quotient. -/
theorem referenceLatticeTorusBubble_tendsto_UVIntegral_of_box
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) (R : ℝ)
    (hbox : ∀ (N : ℕ) (k : ReferenceLatticeRetainedMode χ B hB N),
      referenceDensityTorusModeRiemannBase N k.1 ∈
        Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)) :
    Tendsto (fun N => referenceLatticeTorusBubble χ B hB N ω p) atTop
      (𝓝 (((referenceLatticeVolume B : ℂ)⁻¹ *
        ∫ x in Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R),
          referenceLatticeBubbleUVIntegrand χ ω (referenceLatticePeriodicMomentum B p)
            (referenceLatticeBubbleDualMap B x)) /
        referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p))) := by
  let D := referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p)
  have hD : D ≠ 0 := referenceLatticePeriodicDiracDispersion_ne_zero B hB ω hp
  have hlim := (referenceLatticeTorusBubbleDirac_mul_tendsto_UVIntegral_of_box
    χ B hB ω p R hbox).div_const D
  apply Tendsto.congr' (f₁ := fun N =>
    (D * referenceLatticeTorusBubble χ B hB N ω p) / D) ?_ hlim
  filter_upwards [] with N
  change (D * referenceLatticeTorusBubble χ B hB N ω p) / D = _
  field_simp

/-- Any two boxes containing all retained cells give the same normalized UV integral. -/
theorem referenceLatticeBubbleUVIntegral_box_independent
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) (R S : ℝ)
    (hR : ∀ (N : ℕ) (k : ReferenceLatticeRetainedMode χ B hB N),
      referenceDensityTorusModeRiemannBase N k.1 ∈
        Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R))
    (hS : ∀ (N : ℕ) (k : ReferenceLatticeRetainedMode χ B hB N),
      referenceDensityTorusModeRiemannBase N k.1 ∈
        Set.Icc (fun _ : Fin 2 => -S) (fun _ : Fin 2 => S)) :
    (referenceLatticeVolume B : ℂ)⁻¹ *
        (∫ x in Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R),
          referenceLatticeBubbleUVIntegrand χ ω (referenceLatticePeriodicMomentum B p)
            (referenceLatticeBubbleDualMap B x)) =
      (referenceLatticeVolume B : ℂ)⁻¹ *
        (∫ x in Set.Icc (fun _ : Fin 2 => -S) (fun _ : Fin 2 => S),
          referenceLatticeBubbleUVIntegrand χ ω (referenceLatticePeriodicMomentum B p)
            (referenceLatticeBubbleDualMap B x)) :=
  tendsto_nhds_unique
    (referenceLatticeTorusBubbleDirac_mul_tendsto_UVIntegral_of_box χ B hB ω p R hR)
    (referenceLatticeTorusBubbleDirac_mul_tendsto_UVIntegral_of_box χ B hB ω p S hS)

end TiltedIsing.Impl.RG
