-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSquareInstance
public import TiltedIsing.Impl.RG.ReferenceDensityTorusCycleWard
import TiltedIsing.Impl.RG.ReferenceDensityZeroTransferTraceLimits
import Mathlib.Tactic

/-!
# Finite bubbles and uncut propagators on a general period lattice

This file transfers the definitions of `ReferenceDensityBubble.lean` and
`ReferenceDensityBubbleFormula.lean` to the torus `ℝ² / Bℤ²`, with the admissible
profile `χ`, and proves the lattice identities used by the cycle and bubble
limits:

* the raw propagator multiplier `χ(2^{-N}q_k)/D_ω(q_k)` on the full antiperiodic lattice, the
 finite bubble `β_{ω,N}(p) = |det B|⁻¹ ∑_k G(k+p)G(k)` and the explicit bubble
 `D_{¬ω}(p̂)/(4π D_ω(p̂))` at `p̂ = 2πB^{-T}p`, each with its square instance at `B = L • 1`;
* the uncut multiplier `D_ω(q_k)⁻¹`, its reciprocal-difference (Ward) identity at a periodic
 transfer, its behaviour under the central inversion `k ↦ -k - 𝟙` (valid on every lattice, which
 replaces the square quarter turn), and the summability of `‖D_ω(q_k)⁻¹‖^r` for `r > 2`;
* the eventual equality of the cutoff with one at a fixed mode.

The quarter-turn statement `referenceDensityTorusBubble_zero` is NOT transferred: 
the zero-momentum bubble is a retained shape constant on a general lattice. Source: the proof of Lemma 5.55 [`lem:reference-density-gaussian`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open Classical
open scoped BigOperators Topology

/-! ### The Dirac symbol -/

theorem referenceLatticeDiracDispersion_add (ω : Bool) (z w : ℂ) :
    referenceDensityDiracDispersion ω (z + w) =
      referenceDensityDiracDispersion ω z + referenceDensityDiracDispersion ω w := by
  cases ω <;> simp [referenceDensityDiracDispersion] <;> ring

theorem referenceLatticeDiracDispersion_neg (ω : Bool) (z : ℂ) :
    referenceDensityDiracDispersion ω (-z) = -referenceDensityDiracDispersion ω z := by
  cases ω <;> simp [referenceDensityDiracDispersion] <;> ring

/-- The complex coordinate of a momentum has the Euclidean momentum norm. -/
theorem referenceLattice_complexCoordinate_norm (q : ℝ × ℝ) :
    ‖(q.1 : ℂ) + Complex.I * (q.2 : ℂ)‖ = momentumNorm q := by
  simp [momentumNorm, Complex.norm_def, Complex.normSq]
  ring_nf

theorem referenceLatticeDiracDispersion_norm (ω : Bool) (z : ℂ) :
    ‖referenceDensityDiracDispersion ω z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  cases ω <;> simp [referenceDensityDiracDispersion, Complex.normSq] <;> ring

theorem referenceLatticeDiracDispersion_ne_zero_of_ne_zero (ω : Bool) {z : ℂ} (hz : z ≠ 0) :
    referenceDensityDiracDispersion ω z ≠ 0 := by
  rw [← norm_ne_zero_iff, referenceLatticeDiracDispersion_norm]
  exact norm_ne_zero_iff.mpr hz

/-! ### Periodic momenta and the central inversion -/

/-- The complex coordinate of the periodic momentum `2πB^{-T}p`. -/
noncomputable def referenceLatticePeriodicComplexMomentum (B : Matrix (Fin 2) (Fin 2) ℝ)
    (p : ℤ × ℤ) : ℂ :=
  ((referenceLatticePeriodicMomentum B p).1 : ℂ) +
    Complex.I * ((referenceLatticePeriodicMomentum B p).2 : ℂ)

/-- An integer shift of an antiperiodic mode adds the periodic momentum. -/
theorem referenceLatticeTorusMomentum_add (B : Matrix (Fin 2) (Fin 2) ℝ) (k p : ℤ × ℤ) :
    referenceLatticeTorusMomentum B (k + p) =
      referenceLatticeTorusMomentum B k + referenceLatticePeriodicComplexMomentum B p := by
  apply Complex.ext <;>
    simp [referenceLatticeTorusMomentum, referenceLatticeModeMomentum,
      referenceLatticePeriodicComplexMomentum, referenceLatticePeriodicMomentum,
      referenceLatticeMatrixApply, referenceDensityModeCoordinate] <;> ring

/-- The central inversion `k ↦ -k - 𝟙` of the antiperiodic index lattice. -/
def referenceLatticeInversion (k : ℤ × ℤ) : ℤ × ℤ := (-k.1 - 1, -k.2 - 1)

theorem referenceLatticeInversion_involutive : Function.Involutive referenceLatticeInversion := by
  intro k
  ext <;> simp [referenceLatticeInversion]

/-- The central inversion negates every antiperiodic momentum, on every period lattice. -/
theorem referenceLatticeTorusMomentum_inversion (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    referenceLatticeTorusMomentum B (referenceLatticeInversion k) =
      -referenceLatticeTorusMomentum B k := by
  apply Complex.ext <;>
    simp [referenceLatticeTorusMomentum, referenceLatticeModeMomentum,
      referenceLatticeMatrixApply, referenceDensityModeCoordinate,
      referenceLatticeInversion] <;> ring

/-- A nonzero periodic frequency has nonzero momentum on an invertible lattice. -/
theorem referenceLatticePeriodicComplexMomentum_ne_zero (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) {p : ℤ × ℤ} (hp : p ≠ 0) :
    referenceLatticePeriodicComplexMomentum B p ≠ 0 := by
  intro h
  have h1 : (referenceLatticePeriodicMomentum B p).1 = 0 := by
    simpa [referenceLatticePeriodicComplexMomentum] using congrArg Complex.re h
  have h2 : (referenceLatticePeriodicMomentum B p).2 = 0 := by
    simpa [referenceLatticePeriodicComplexMomentum] using congrArg Complex.im h
  have h0 : referenceLatticePeriodicMomentum B p = 0 := Prod.ext h1 h2
  rw [referenceLatticePeriodicMomentum] at h0
  have hzero : referenceLatticeMatrixApply (B⁻¹).transpose ((p.1 : ℝ), (p.2 : ℝ)) = 0 :=
    (smul_eq_zero.mp h0).resolve_left (by positivity)
  have hback := congrArg (referenceLatticeMatrixApply B.transpose) hzero
  rw [referenceLatticeMatrixApply_mul, referenceLattice_transpose_mul_inv_transpose B hB,
    referenceLatticeMatrixApply_one] at hback
  have hz : referenceLatticeMatrixApply B.transpose (0 : ℝ × ℝ) = 0 := by
    simp [referenceLatticeMatrixApply]
  rw [hz] at hback
  apply hp
  have e1 : p.1 = 0 := by simpa using congrArg Prod.fst hback
  have e2 : p.2 = 0 := by simpa using congrArg Prod.snd hback
  exact Prod.ext e1 e2

theorem referenceLatticePeriodicDiracDispersion_ne_zero (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) {p : ℤ × ℤ} (hp : p ≠ 0) :
    referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) ≠ 0 :=
  referenceLatticeDiracDispersion_ne_zero_of_ne_zero ω
    (referenceLatticePeriodicComplexMomentum_ne_zero B hB hp)

theorem referenceLatticePeriodicComplexMomentum_smul_one_eq {L : ℝ} (hL : L ≠ 0) (p : ℤ × ℤ) :
    referenceLatticePeriodicComplexMomentum (L • 1) p =
      referenceDensityPeriodicComplexMomentum L p := by
  rw [referenceLatticePeriodicComplexMomentum, referenceLatticePeriodicMomentum_smul_one_eq hL]
  simp [referenceDensityPeriodicComplexMomentum, referenceDensityPeriodicMomentum]

/-! ### Raw propagators and the finite bubble (transfer of `ReferenceDensityBubble`) -/

/-- The finite-cutoff propagator multiplier `χ(2^{-N}q_k)/D_ω(q_k)` on the full antiperiodic
lattice of `ℝ² / Bℤ²`. -/
noncomputable def referenceLatticeRawPropagatorMultiplier (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (ω : Bool) (k : ℤ × ℤ) : ℂ :=
  (referenceLatticeCutoffMultiplier χ B N k : ℂ) /
    referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B k)

/-- The finite-cutoff torus bubble at periodic frequency `p`, summed over the retained modes and
normalized by the torus area `|det B|`. -/
noncomputable def referenceLatticeTorusBubble (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) : ℂ :=
  ((referenceLatticeVolume B : ℂ))⁻¹ *
    ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω (k.1 + p) *
        referenceLatticeRawPropagatorMultiplier χ B N ω k.1

/-- The explicit bubble multiplier `D_{¬ω}(p̂)/(4π D_ω(p̂))` at `p̂ = 2πB^{-T}p`. -/
noncomputable def referenceLatticeExplicitBubble (B : Matrix (Fin 2) (Fin 2) ℝ) (ω : Bool)
    (p : ℤ × ℤ) : ℂ :=
  referenceDensityDiracDispersion (!ω) (referenceLatticePeriodicComplexMomentum B p) /
    (((4 * Real.pi : ℝ) : ℂ) *
      referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p))

theorem referenceLatticeRawPropagatorMultiplier_eq_zero (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (ω : Bool) {k : ℤ × ℤ}
    (hk : referenceLatticeCutoffMultiplier χ B N k = 0) :
    referenceLatticeRawPropagatorMultiplier χ B N ω k = 0 := by
  simp [referenceLatticeRawPropagatorMultiplier, hk]

/-- A sum over the retained modes is the sum over the whole lattice of a function vanishing where
the cutoff vanishes. -/
theorem referenceLatticeRetainedMode_sum_eq_tsum (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (f : ℤ × ℤ → ℂ)
    (hf : ∀ k, referenceLatticeCutoffMultiplier χ B N k = 0 → f k = 0) :
    (∑ k : ReferenceLatticeRetainedMode χ B hB N, f k.1) = ∑' k : ℤ × ℤ, f k := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  refine tsum_subtype_eq_of_support_subset (s := referenceLatticeRetainedModeSet χ B N) ?_
  intro k hk
  by_contra h
  exact hk (hf k (by simpa [referenceLatticeRetainedModeSet] using h))

theorem referenceDensityRetainedMode_sum_eq_tsum (L : ℝ) (hL : 0 < L) (N : ℕ)
    (f : ℤ × ℤ → ℂ) (hf : ∀ k, referenceDensityCutoffMultiplier L N k = 0 → f k = 0) :
    (∑ k : ReferenceDensityRetainedMode L hL N, f k.1) = ∑' k : ℤ × ℤ, f k := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  refine tsum_subtype_eq_of_support_subset (s := referenceDensityRetainedModeSet L N) ?_
  intro k hk
  by_contra h
  exact hk (hf k (by simpa [referenceDensityRetainedModeSet] using h))

/-- The finite bubble as a lattice sum with finitely many nonzero terms. -/
theorem referenceLatticeTorusBubble_eq_tsum (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeTorusBubble χ B hB N ω p =
      ((referenceLatticeVolume B : ℂ))⁻¹ *
        ∑' k : ℤ × ℤ, referenceLatticeRawPropagatorMultiplier χ B N ω (k + p) *
          referenceLatticeRawPropagatorMultiplier χ B N ω k := by
  rw [referenceLatticeTorusBubble, referenceLatticeRetainedMode_sum_eq_tsum χ B hB N
    (fun k => referenceLatticeRawPropagatorMultiplier χ B N ω (k + p) *
      referenceLatticeRawPropagatorMultiplier χ B N ω k)]
  intro k hk
  simp [referenceLatticeRawPropagatorMultiplier_eq_zero χ B N ω hk]

theorem referenceDensityTorusBubble_eq_tsum (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ *
        ∑' k : ℤ × ℤ, referenceDensityRawPropagatorMultiplier L hL N ω (k + p) *
          referenceDensityRawPropagatorMultiplier L hL N ω k := by
  rw [referenceDensityTorusBubble, referenceDensityRetainedMode_sum_eq_tsum L hL N
    (fun k => referenceDensityRawPropagatorMultiplier L hL N ω (k + p) *
      referenceDensityRawPropagatorMultiplier L hL N ω k)]
  intro k hk
  simp [referenceDensityRawPropagatorMultiplier, hk]

theorem referenceLatticeRawPropagatorMultiplier_smul_one_eq {L : ℝ} (hL : 0 < L) (N : ℕ)
    (ω : Bool) :
    referenceLatticeRawPropagatorMultiplier referenceLatticeHoneycombProfile (L • 1) N ω =
      referenceDensityRawPropagatorMultiplier L hL N ω := by
  funext k
  simp only [referenceLatticeRawPropagatorMultiplier, referenceDensityRawPropagatorMultiplier,
    referenceLatticeCutoffMultiplier_smul_one_eq hL.ne',
    referenceLatticeTorusMomentum_smul_one_eq hL.ne']

/-- The square bubble of `ReferenceDensityBubble.lean` is the lattice bubble at `B = L • 1` with
the honeycomb profile. -/
theorem referenceLatticeTorusBubble_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeTorusBubble referenceLatticeHoneycombProfile (L • 1) hB N ω p =
      referenceDensityTorusBubble L hL N ω p := by
  rw [referenceLatticeTorusBubble_eq_tsum, referenceDensityTorusBubble_eq_tsum,
    referenceLatticeRawPropagatorMultiplier_smul_one_eq hL, referenceLatticeVolume_smul_one_eq]
  push_cast
  rfl

theorem referenceLatticeExplicitBubble_smul_one_eq {L : ℝ} (hL : L ≠ 0) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceLatticeExplicitBubble (L • 1) ω p = referenceDensityExplicitBubble L ω p := by
  rw [referenceLatticeExplicitBubble, referenceDensityExplicitBubble,
    referenceLatticePeriodicComplexMomentum_smul_one_eq hL]

/-! ### The uncut propagator -/

/-- The uncut chiral propagator `D_ω(q_k)⁻¹` on the whole antiperiodic lattice. -/
noncomputable def referenceLatticeUncutMultiplier (B : Matrix (Fin 2) (Fin 2) ℝ) (ω : Bool)
    (k : ℤ × ℤ) : ℂ :=
  (referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B k))⁻¹

theorem referenceLatticeUncutMultiplier_smul_one_eq {L : ℝ} (hL : L ≠ 0) (ω : Bool) :
    referenceLatticeUncutMultiplier (L • 1) ω = referenceDensityUncutMultiplier L ω := by
  funext k
  simp only [referenceLatticeUncutMultiplier, referenceDensityUncutMultiplier,
    referenceLatticeTorusMomentum_smul_one_eq hL]

theorem referenceLatticeRawPropagatorMultiplier_eq_cutoff_mul_uncut
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (ω : Bool)
    (k : ℤ × ℤ) :
    referenceLatticeRawPropagatorMultiplier χ B N ω k =
      (referenceLatticeCutoffMultiplier χ B N k : ℂ) * referenceLatticeUncutMultiplier B ω k := by
  rw [referenceLatticeRawPropagatorMultiplier, referenceLatticeUncutMultiplier, div_eq_mul_inv]

theorem referenceLatticeRawPropagatorMultiplier_norm_le_uncut
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (ω : Bool)
    (k : ℤ × ℤ) :
    ‖referenceLatticeRawPropagatorMultiplier χ B N ω k‖ ≤
      ‖referenceLatticeUncutMultiplier B ω k‖ := by
  rw [referenceLatticeRawPropagatorMultiplier_eq_cutoff_mul_uncut, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have h := χ.chi_mem_unitInterval
    ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k)
  have hc : |referenceLatticeCutoffMultiplier χ B N k| ≤ 1 := by
    change |χ.chi _| ≤ 1
    rw [abs_of_nonneg h.1]
    exact h.2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
    (norm_nonneg (referenceLatticeUncutMultiplier B ω k))

/-- The reciprocal-difference (Ward) identity of the uncut propagator at a periodic transfer. -/
theorem referenceLatticeUncutMultiplier_ward (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (k p : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) *
        (referenceLatticeUncutMultiplier B ω k * referenceLatticeUncutMultiplier B ω (k + p)) =
      referenceLatticeUncutMultiplier B ω k - referenceLatticeUncutMultiplier B ω (k + p) := by
  have hadd : referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B (k + p)) =
      referenceDensityDiracDispersion ω (referenceLatticeTorusMomentum B k) +
        referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) := by
    rw [referenceLatticeTorusMomentum_add, referenceLatticeDiracDispersion_add]
  unfold referenceLatticeUncutMultiplier
  field_simp [referenceLatticeDiracDispersion_ne_zero B hB ω k,
    referenceLatticeDiracDispersion_ne_zero B hB ω (k + p)]
  linear_combination -hadd

/-- The central inversion reverses the sign of the uncut propagator. -/
theorem referenceLatticeUncutMultiplier_inversion (B : Matrix (Fin 2) (Fin 2) ℝ) (ω : Bool)
    (k : ℤ × ℤ) :
    referenceLatticeUncutMultiplier B ω (referenceLatticeInversion k) =
      -referenceLatticeUncutMultiplier B ω k := by
  rw [referenceLatticeUncutMultiplier, referenceLatticeUncutMultiplier,
    referenceLatticeTorusMomentum_inversion, referenceLatticeDiracDispersion_neg, inv_neg]

/-- The comparison constant `2 E(Bᵀ) + 1` between the momenta of `ℝ² / Bℤ²` and of the unit
square torus. -/
noncomputable def referenceLatticeUnitComparison (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  2 * referenceLatticeEntrySum B.transpose + 1

theorem referenceLatticeUnitComparison_pos (B : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < referenceLatticeUnitComparison B := by
  have : 0 ≤ referenceLatticeEntrySum B.transpose := by
    unfold referenceLatticeEntrySum
    positivity
  unfold referenceLatticeUnitComparison
  linarith

private theorem referenceLattice_momentumNorm_le_abs_add (q : ℝ × ℝ) :
    momentumNorm q ≤ |q.1| + |q.2| := by
  rw [momentumNorm, Real.sqrt_le_left]
  · nlinarith [abs_nonneg q.1, abs_nonneg q.2, sq_abs q.1, sq_abs q.2,
      mul_nonneg (abs_nonneg q.1) (abs_nonneg q.2)]
  · positivity

/-- The unit-square momentum of a mode is controlled by its momentum on `ℝ² / Bℤ²`. -/
theorem referenceLatticeUnitMomentum_norm_le (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k : ℤ × ℤ) :
    ‖referenceDensityTorusMomentum 1 k‖ ≤
      referenceLatticeUnitComparison B * ‖referenceLatticeTorusMomentum B k‖ := by
  have hunit : referenceDensityPhysicalModeMomentum 1 k =
      referenceLatticeMatrixApply B.transpose (referenceLatticeModeMomentum B k) := by
    rw [referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate_eq_of_latticeMomentum B hB k, smul_smul, div_one,
      mul_inv_cancel₀ (by positivity), one_smul]
  rw [referenceDensityTorusMomentum_eq_physicalModeMomentum,
    referenceLatticeTorusMomentum_eq_physicalModeMomentum, referenceLattice_complexCoordinate_norm,
    referenceLattice_complexCoordinate_norm, hunit]
  obtain ⟨h1, h2⟩ := referenceLatticeMatrixApply_abs_le B.transpose
    (referenceLatticeModeMomentum B k)
  have hn := momentumNorm_nonneg (referenceLatticeModeMomentum B k)
  calc _ ≤ _ := referenceLattice_momentumNorm_le_abs_add _
    _ ≤ 2 * referenceLatticeEntrySum B.transpose *
          momentumNorm (referenceLatticeModeMomentum B k) := by linarith
    _ ≤ _ := by unfold referenceLatticeUnitComparison; nlinarith

/-- The uncut propagator on `ℝ² / Bℤ²` is dominated by the unit-square one. -/
theorem referenceLatticeUncutMultiplier_norm_le_unit (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) (k : ℤ × ℤ) :
    ‖referenceLatticeUncutMultiplier B ω k‖ ≤ referenceLatticeUnitComparison B *
      ‖referenceDensityDiracDispersion ω (referenceDensityTorusMomentum 1 k)‖⁻¹ := by
  rw [referenceLatticeUncutMultiplier, norm_inv, referenceLatticeDiracDispersion_norm,
    referenceLatticeDiracDispersion_norm]
  have hB0 : 0 < ‖referenceLatticeTorusMomentum B k‖ :=
    norm_pos_iff.mpr (referenceLatticeTorusMomentum_ne_zero B hB k)
  have h1 : 0 < ‖referenceDensityTorusMomentum 1 k‖ := by
    rw [← referenceLatticeTorusMomentum_smul_one_eq one_ne_zero, one_smul]
    exact norm_pos_iff.mpr (referenceLatticeTorusMomentum_ne_zero 1 (by simp) k)
  have hle := referenceLatticeUnitMomentum_norm_le B hB k
  rw [inv_le_comm₀ hB0 (mul_pos (referenceLatticeUnitComparison_pos B) (inv_pos.mpr h1)),
    mul_inv, inv_inv]
  rw [← div_eq_inv_mul, div_le_iff₀ (referenceLatticeUnitComparison_pos B)]
  linarith [mul_comm (referenceLatticeUnitComparison B) ‖referenceLatticeTorusMomentum B k‖]

/-- Absolute powers of the uncut propagator of exponent greater than two are summable, after
any shift of the loop label. -/
theorem referenceLatticeUncutMultiplier_norm_pow_summable (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (ω : Bool) (a : ℤ × ℤ) {r : ℕ} (hr : 2 < r) :
    Summable (fun k : ℤ × ℤ => ‖referenceLatticeUncutMultiplier B ω (k + a)‖ ^ r) := by
  have hs : Summable (fun k : ℤ × ℤ => ‖referenceLatticeUncutMultiplier B ω k‖ ^ r) := by
    refine ((referenceDensityUnitTrace_summable ω hr).mul_left
      (referenceLatticeUnitComparison B ^ r)).of_nonneg_of_le (fun k => by positivity) ?_
    intro k
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (referenceLatticeUncutMultiplier_norm_le_unit B hB ω k) r
  exact (Equiv.addRight a).summable_iff.mpr hs

/-- At a fixed mode the cutoff is eventually one. -/
theorem referenceLatticeCutoffMultiplier_eventually_one (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    ∀ᶠ N : ℕ in atTop, referenceLatticeCutoffMultiplier χ B N k = 1 := by
  let q := referenceLatticeModeMomentum B k
  have ht : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually_ge_atTop (momentumNorm q)] with N hN
  unfold referenceLatticeCutoffMultiplier
  apply χ.chi_one
  change momentumNorm (((2 : ℝ) ^ N)⁻¹ • q) ≤ 1
  change momentumNorm (((2 : ℝ) ^ N)⁻¹ * q.1, ((2 : ℝ) ^ N)⁻¹ * q.2) ≤ 1
  rw [momentumNorm_scale q _ (by positivity), ← div_eq_inv_mul]
  exact (div_le_one (by positivity)).mpr hN

end TiltedIsing.Impl.RG
