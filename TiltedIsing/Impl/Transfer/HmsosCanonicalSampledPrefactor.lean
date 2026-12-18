-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledDiscardedMoment
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalTransport
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import all TiltedIsing.Impl.Transfer.HmsosCanonicalPressure
import Mathlib.Tactic

/-! # The prefactor of the sourced sampled terminal polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

namespace HmsosCanonicalStoppedSourceReadouts

/-- Express the retained polynomial in the selected-mode coordinates
of the last integration, with the corresponding Berezin scalar
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def rescale (S : HmsosCanonicalStoppedSourceReadouts) (Z N t : ℂ) :
    HmsosCanonicalStoppedSourceReadouts :=
  let f : Algebra 2 →ₐ[ℂ] Algebra 2 := ExteriorAlgebra.map (t • LinearMap.id)
  { S with
    prefactor := (Z / N) ^ 2 * S.prefactor
    action := f S.action
    polynomial := fun E A => (Z / N) ^ 2 • f (S.polynomial E A)
    mixed := fun E A => f (S.mixed E A) }

set_option backward.isDefEq.respectTransparency false in
private theorem rescale_map_exp (t : ℂ) (U : Algebra 2) :
    let f : Algebra 2 →ₐ[ℂ] Algebra 2 := ExteriorAlgebra.map (t • LinearMap.id)
    f (NormedSpace.exp U) = NormedSpace.exp (f U) := by
  intro f
  let rationalNormedAlgebra : NormedAlgebra ℚ (Algebra 2) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp f f.toLinearMap.toContinuousLinearMap.continuous U

set_option backward.isDefEq.respectTransparency false in
/-- The last change of variables preserves the unnormalized Berezin
values and the sourced exponential identity, including at vanishing
selected eigenvalues (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem rescale_berezin_of_sq (S : HmsosCanonicalStoppedSourceReadouts)
    (Z N t : ℂ) (hZ : Z ≠ 0) (hN : N ≠ 0) (ht : t ^ 2 = N / Z) :
    let S' := S.rescale Z N t
    S'.prefactor * berezin 2 (NormedSpace.exp S'.action) =
        S.prefactor * berezin 2 (NormedSpace.exp S.action) ∧
      ∀ E A, berezin 2 (S'.polynomial E A) = berezin 2 (S.polynomial E A) ∧
        ((S.polynomial E A =
          (S.prefactor * Complex.exp (S.ultraviolet E A +
            (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A)) •
            NormedSpace.exp (S.action + S.mixed E A)) →
        S'.polynomial E A =
          (S'.prefactor * Complex.exp (S'.ultraviolet E A +
            (∑ j ∈ Finset.range S'.J, S'.shell E j A) + S'.terminal E A)) •
            NormedSpace.exp (S'.action + S'.mixed E A)) := by
  intro S'
  let f : Algebra 2 →ₐ[ℂ] Algebra 2 := ExteriorAlgebra.map (t • LinearMap.id)
  have he (U : Algebra 2) : f (NormedSpace.exp U) = NormedSpace.exp (f U) :=
    rescale_map_exp t U
  have hb (U : Algebra 2) : berezin 2 U = (Z / N) ^ 2 * berezin 2 (f U) :=
    hmsosSampledTerminal_berezin_eq_rescale_of_sq Z N t hZ hN ht U
  constructor
  · change ((Z / N) ^ 2 * S.prefactor) * berezin 2 (NormedSpace.exp (f S.action)) = _
    rw [← he, mul_comm ((Z / N) ^ 2) S.prefactor, mul_assoc, ← hb]
  intro E A
  constructor
  · change berezin 2 ((Z / N) ^ 2 • f (S.polynomial E A)) = _
    rw [map_smul, smul_eq_mul, ← hb]
  intro h
  let L := S.ultraviolet E A + (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A
  change (Z / N) ^ 2 • f (S.polynomial E A) =
    (((Z / N) ^ 2 * S.prefactor) * Complex.exp L) •
      NormedSpace.exp (f S.action + f (S.mixed E A))
  rw [h, map_smul, he, map_add, smul_smul, mul_assoc]

end HmsosCanonicalStoppedSourceReadouts

/-- Quadratic logarithm of the discarded modes at the scalar steps of the
sampled prefix. The bare annulus has determinant one (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def hmsosSampledDiscardedQuadraticLog
    (D : AdaptedInfraredCutoffData) {B : ReferenceNormalizationJet}
    (R : ReferenceNormalizationRecursion B)
    {n : ℕ} (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (J : ℕ) : ℂ :=
  ∑ j ∈ Finset.range J, ∑ i,
    let χ := (adaptedInfraredCutoff D (j + 1) (q i) : ℂ)
    let L := linearDispersion D.shell (ω i) (q i)
    let E := localDispersion D.shell (ω i) (q i) - L
    Complex.log (1 + (R.z (j + 1) : ℂ) * χ * L / (L + E / (R.Z j : ℂ)))

/-- Read the quadratic logarithm from the determinant product of the
Gaussian identity. The prefix length counts the bare annulus followed
by the scalar steps (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledDiscardedDeterminant_eq_exp {d n : ℕ}
    (D : AdaptedInfraredCutoffData) {B : ReferenceNormalizationJet}
    (R : ReferenceNormalizationRecursion B) (H : FiniteTorusPrescribedHistory)
    (G : HmsosCanonicalSampledSourcePrefix d n) (S : HmsosCanonicalSampledSplitGaussian n)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (active : ℕ → Finset (Fin n))
    (I : HmsosCanonicalSampledDiscardedInputs D R H G S ω q active)
    (J : ℕ) (hJ : G.J = J + 1) :
    (∏ j ∈ Finset.range G.J, S.determinant j) =
      Complex.exp (hmsosSampledDiscardedQuadraticLog D R ω q J) := by
  rw [hJ, Finset.prod_range_succ', I.determinant_bare, mul_one,
    hmsosSampledDiscardedQuadraticLog, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  exact (I.steps j (by rw [hJ]; exact Nat.succ_lt_succ (Finset.mem_range.mp hj))).1

/-- The two selected smooth deletions cancel the normalization part of
the Berezin Jacobian on the causal recursion (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledDeletedLogs_cancel_selectedJacobian
    {B : ReferenceNormalizationJet} (R : ReferenceNormalizationRecursion B) (J : ℕ) (N : ℂ)
    (hZ : ∀ j ≤ J, (R.Z j : ℂ) ≠ 0) :
    Complex.exp (-(2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ)))) *
      ((R.Z J : ℂ) / N) ^ 2 = (N ^ 2)⁻¹ := by
  have hstep (j : ℕ) : (R.Z (j + 1) : ℂ) = (R.Z j : ℂ) * (1 + (R.z (j + 1) : ℂ)) := by
    exact_mod_cast (R.step j).2
  have hratio (j : ℕ) (hj : j < J) : 1 + (R.z (j + 1) : ℂ) ≠ 0 := by
    intro hz
    exact hZ (j + 1) (Nat.succ_le_of_lt hj) (by rw [hstep, hz, mul_zero])
  have hprod (l : ℕ) :
      (∏ j ∈ Finset.range l, (1 + (R.z (j + 1) : ℂ))) = (R.Z l : ℂ) := by
    induction l with
    | zero => simp [R.Z_zero]
    | succ l ih => rw [Finset.prod_range_succ, ih, hstep]
  have hlogs :
      Complex.exp (-(2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ)))) =
        (∏ j ∈ Finset.range J, ((1 + (R.z (j + 1) : ℂ)) ^ 2))⁻¹ := by
    rw [Complex.exp_neg, Finset.mul_sum, Complex.exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [two_mul, Complex.exp_add, Complex.exp_log (hratio j (Finset.mem_range.mp hj)), pow_two]
  rw [hlogs, Finset.prod_pow, hprod, div_pow, div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (hZ J le_rfl)), one_mul]

/-- Deleted determinant on the physical shifted grid, with the selected
indices in the numbering of the moving Fourier polynomial
(Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
@[expose] noncomputable def hmsosSampledDeletedGridProduct (T : RGTorusShape) (y : Fin 3 → ℂ)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (select : Fin 2 → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) : ℂ :=
  ∏ i ∈ Finset.univ \ Finset.univ.image select,
    let k := hmsosStoppedMomentum T y i
    D (k.1, k.2)

private theorem fastNormalization_mul_deletedSlowProduct {n : ℕ}
    (μ dressed : Fin n → ℂ) (χ : Fin n → ℝ) (retained : Finset (Fin n))
    (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (hret : ∀ i ∈ retained, χ i = 1)
    (hfast : ∀ i, χ i = 0 → μ i = dressed i) :
    firstStepConvolutionNormalization μ χ *
        (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i) \ retained, dressed i / (χ i : ℂ)) =
      ∏ i ∈ Finset.univ \ retained, dressed i := by
  let fast := Finset.univ.filter (fun i => χ i = 0)
  let slow := Finset.univ.filter (fun i => 0 < χ i) \ retained
  have hmid :
      (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i ∧ χ i < 1), (χ i : ℂ)) =
        ∏ i ∈ slow, (χ i : ℂ) := by
    apply Finset.prod_subset
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1⟩, ?_⟩
      exact fun hir => (ne_of_lt hi'.2) (hret i hir)
    · intro i hi hn
      have hip := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hi1 : χ i = 1 := le_antisymm (hχ i).2
        (le_of_not_gt fun hil => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip, hil⟩))
      simp [hi1]
  have hfree : firstStepConvolutionNormalization μ χ =
      (∏ i ∈ fast, dressed i) * (∏ i ∈ slow, (χ i : ℂ)) := by
    unfold firstStepConvolutionNormalization
    rw [hmid]
    congr 1
    exact Finset.prod_congr rfl fun i hi => hfast i (Finset.mem_filter.mp hi).2
  have hdisj : Disjoint fast slow := by
    refine Finset.disjoint_left.mpr fun i hf hs => ?_
    have hp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
    rw [(Finset.mem_filter.mp hf).2] at hp
    exact (lt_irrefl 0) hp
  have hunion : fast ∪ slow = Finset.univ \ retained := by
    ext i
    simp only [fast, slow, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hz | ⟨_, hir⟩)
      · intro hir
        rw [hret i hir] at hz
        exact one_ne_zero hz
      · exact hir
    · intro hir
      rcases lt_or_eq_of_le (hχ i).1 with hp | hz
      · exact Or.inr ⟨hp, hir⟩
      · exact Or.inl hz.symm
  rw [hfree, mul_assoc, ← Finset.prod_mul_distrib, ← hunion, Finset.prod_union hdisj]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hpos := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  have hne : (χ i : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The fast factor and the discarded slow eigenvalues give the deleted
determinant on the physical shifted grid. Both selected indices lie in
the unit cutoff plateau and are outside the product (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledFastFactor_mul_discarded_of_plateau
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup) {n : ℕ}
    (S : HmsosCanonicalSampledSplitGaussian n)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (select : Fin 2 → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let p := hmsosStoppedMomentum T y
    let χ := physicalDispersionCutoff P ∘ p
    let kept := Finset.univ.image select
    let slow := Finset.univ.filter (fun i => 0 < χ i) \ kept
    (∀ k, 0 ≤ P.chi k) →
    (∀ i, χ i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ u, χ (select u) = 1) →
    (∀ k : ℝ × ℝ, physicalDressedDispersion P k = D (k.1, k.2)) →
    ∀ (index : Fin n ≃ ↥slow),
      (∀ i, S.discarded i = physicalDressedDispersion P (p (index i)) / (χ (index i) : ℂ)) →
      firstStepConvolutionNormalization (P.mu ∘ p) χ * (∏ i, S.discarded i) =
        hmsosSampledDeletedGridProduct T y D select := by
  intro p χ kept slow hχ₀ hχ hkept hD index hS
  let f i := physicalDressedDispersion P (p i) / (χ i : ℂ)
  have hprod : (∏ i, S.discarded i) = ∏ i ∈ slow, f i := by
    rw [Finset.prod_subtype slow (fun _ => Iff.rfl)]
    exact Fintype.prod_equiv index _ (fun i => f i) hS
  have hret (i) (hi : i ∈ kept) : χ i = 1 := by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    exact hkept u
  have hfast (i) (hi : χ i = 0) : (P.mu ∘ p) i = (physicalDressedDispersion P ∘ p) i :=
    (physicalDressedDispersion_eq_mu_of_cutoff_zero_of_nonneg P hχ₀ (p i) hi).symm
  rw [hprod]
  refine (fastNormalization_mul_deletedSlowProduct _ (physicalDressedDispersion P ∘ p) χ
    kept hχ hret hfast).trans ?_
  exact Finset.prod_congr rfl fun i _ => hD (p i)

set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian scalar in the exact sourced prefix consists of the two
Fourier-frame Jacobians, the deleted determinant and the sampled discarded
quadratic logarithm (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The ultraviolet product identity
uses the fast factor and the discarded slow modes of this frame. -/
theorem hmsosCanonicalSampledGaussianScalar_of_deletedGrid
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {n : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = n + 2)
    (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2))
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) n)
    (S : HmsosCanonicalSampledSplitGaussian n)
    (H : HmsosCanonicalSampledGaussianHistoryInputs T y P h e G S)
    (D : AdaptedInfraredCutoffData) (B : SourceCriticalHistory) (A : FiniteTorusPrescribedHistory)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (active : ℕ → Finset (Fin n))
    (I : HmsosCanonicalSampledDiscardedInputs D
      (criticalCausalNormalization (criticalCanonicalNormalizationJet D B.lambda)) A G S ω q active)
    (J : ℕ) (hJ : G.J = J + 1)
    (Dk : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (select : Fin 2 → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let p := hmsosStoppedMomentum T y
    let b := Pi.basisFun ℂ (Fin (2 * (n + 2)))
    let phase := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
      (LinearMap.toMatrix b b e.toLinearMap).det⁻¹
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D B.lambda)
    firstStepConvolutionNormalization (P.mu ∘ p) (physicalDispersionCutoff P ∘ p) *
      (∏ i, S.discarded i) = hmsosSampledDeletedGridProduct T y Dk select →
    G.gaussianScalar = phase * hmsosSampledDeletedGridProduct T y Dk select *
      Complex.exp (hmsosSampledDiscardedQuadraticLog D R ω q J) := by
  intro p b phase R hdet
  rw [H.gaussianScalar, hmsosSampledDiscardedDeterminant_eq_exp D R A G S ω q active I J hJ]
  dsimp only [phase]
  rw [← hdet]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Finite normalization inputs for the sourced terminal polynomial.
Its ultraviolet, sampled shell and terminal vacuum logs are the zero-source
values of the prefix used for the numerator. The bulk contributions are
the ultraviolet vacuum, the sum of sampled planar shell vacua and the
sampled causal quadratic density (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
structure HmsosCanonicalSampledPrefactorInputs
    (T : RGTorusShape) (y : Fin 3 → ℂ) (D : AdaptedInfraredCutoffData)
    (B : SourceCriticalHistory) {d n : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d n)
    (uv : (RGTorusEdgeOrbit T → ℂ) → ℂ) (seed : (RGTorusEdgeOrbit T → ℂ) → Algebra d)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (J : ℕ)
    (Dk : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (select : Fin 2 → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (phase Δuv Δvac Δquad : ℂ) (Cuv Cv Cq Ct Cd : ℝ) : Prop where
  stopLength : G.J = J + 1
  phase_norm : ‖phase‖ = 1
  gaussian :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D B.lambda)
    G.gaussianScalar = phase * hmsosSampledDeletedGridProduct T y Dk select *
      Complex.exp (hmsosSampledDiscardedQuadraticLog D R ω q J)
  ultraviolet :
    let V : ℝ := (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs
    ‖uv 0 - (V : ℂ) * Δuv‖ ≤ Cuv
  vacuum :
    let V : ℝ := (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs
    ‖(∑ j ∈ Finset.range G.J, (G.terminalMoments uv seed).shellLog j 0) - (V : ℂ) * Δvac‖ ≤ Cv
  quadratic :
    let V : ℝ := (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D B.lambda)
    ‖hmsosSampledDiscardedQuadraticLog D R ω q J +
        2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ)) -
        (V : ℂ) * Δquad‖ ≤ Cq
  terminal : ‖(G.terminalMoments uv seed).terminalLog 0‖ ≤ Ct
  deleted : ‖hmsosSampledDeletedGridProduct T y Dk select‖ ≤
    Cd * (T.scale : ℝ) ^ 2 * hmsosCanonicalSourceNormalization T Dk 0

set_option backward.isDefEq.respectTransparency false in
/-- The prefactor of the exact sourced readout in the final field units
is bounded on the normalization scale with the specified dressed
dispersion and bulk vacuum-plus-quadratic scalar. The two selected
smooth deletions leave the exact inverse square of the torus scale
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem hmsosCanonicalSampledPrefactor_of_logBounds
    (T : RGTorusShape) (y : Fin 3 → ℂ) (D : AdaptedInfraredCutoffData)
    (B : SourceCriticalHistory) {d n : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d n)
    (uv : (RGTorusEdgeOrbit T → ℂ) → ℂ) (seed : (RGTorusEdgeOrbit T → ℂ) → Algebra d)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (J : ℕ)
    (Dk : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (select : Fin 2 → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (phase Δuv Δvac Δquad : ℂ) (Cuv Cv Cq Ct Cd : ℝ)
    (I : HmsosCanonicalSampledPrefactorInputs T y D B G uv seed ω q J Dk select
      phase Δuv Δvac Δquad Cuv Cv Cq Ct Cd)
    (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (t : ℂ)
    (hZ : ∀ j ≤ J, ((criticalCausalNormalization
      (criticalCanonicalNormalizationJet D B.lambda)).Z j : ℂ) ≠ 0) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D B.lambda)
    let S := ((G.terminalMoments uv seed).toReadouts P).rescale (R.Z J) (T.scale : ℂ) t
    ‖S.prefactor‖ ≤ Cd * Real.exp (Cuv + Cv + Cq + Ct) *
      hmsosCanonicalSourceNormalization T Dk (Δuv + Δvac + Δquad) := by
  intro R S
  let V : ℝ := (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs
  let det := hmsosSampledDeletedGridProduct T y Dk select
  let M := G.terminalMoments uv seed
  let Lvac := ∑ j ∈ Finset.range G.J, M.shellLog j 0
  let Lquad := hmsosSampledDiscardedQuadraticLog D R ω q J
  let deleted := 2 * ∑ j ∈ Finset.range J, Complex.log (1 + (R.z (j + 1) : ℂ))
  let Δ := Δuv + Δvac + Δquad
  let r := (uv 0 - (V : ℂ) * Δuv) + (Lvac - (V : ℂ) * Δvac) +
    (Lquad + deleted - (V : ℂ) * Δquad) + M.terminalLog 0
  have hr : ‖r‖ ≤ Cuv + Cv + Cq + Ct :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add I.ultraviolet I.vacuum)) I.quadratic))
      I.terminal)
  have hcancel : Complex.exp (-deleted) * ((R.Z J : ℂ) / (T.scale : ℂ)) ^ 2 =
      ((T.scale : ℂ) ^ 2)⁻¹ :=
    hmsosSampledDeletedLogs_cancel_selectedJacobian R J _ hZ
  have hlog : Lquad + (uv 0 + Lvac + M.terminalLog 0) =
      (V : ℂ) * Δ + r + (-deleted) := by
    dsimp only [r, Δ]
    ring
  have hp : S.prefactor =
      phase * det * ((T.scale : ℂ) ^ 2)⁻¹ * Complex.exp ((V : ℂ) * Δ) * Complex.exp r := by
    change ((R.Z J : ℂ) / (T.scale : ℂ)) ^ 2 *
      (G.gaussianScalar * Complex.exp (uv 0 + Lvac + M.terminalLog 0)) = _
    rw [I.gaussian]
    change _ * (phase * det * Complex.exp Lquad * _) = _
    rw [mul_assoc (phase * det), ← Complex.exp_add, hlog, Complex.exp_add, Complex.exp_add]
    calc
      _ = (phase * det * Complex.exp ((V : ℂ) * Δ) * Complex.exp r) *
          (Complex.exp (-deleted) * ((R.Z J : ℂ) / (T.scale : ℂ)) ^ 2) := by ring
      _ = _ := by rw [hcancel]; ring
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hscaleC : ‖(T.scale : ℂ)‖ = (T.scale : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  have hrExp : Real.exp r.re ≤ Real.exp (Cuv + Cv + Cq + Ct) :=
    Real.exp_le_exp.mpr ((Complex.re_le_norm r).trans hr)
  have hDet : ‖det‖ * ((T.scale : ℝ) ^ 2)⁻¹ ≤ Cd * hmsosCanonicalSourceNormalization T Dk 0 := by
    calc
      _ ≤ (Cd * (T.scale : ℝ) ^ 2 * hmsosCanonicalSourceNormalization T Dk 0) *
            ((T.scale : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right I.deleted (by positivity)
      _ = _ := by field_simp
  have hM : hmsosCanonicalSourceNormalization T Dk 0 * Real.exp (V * Δ.re) =
      hmsosCanonicalSourceNormalization T Dk Δ := by
    simp only [hmsosCanonicalSourceNormalization, hmsosCanonicalBulkExponent, Complex.zero_re,
      add_zero, ← Real.exp_add, mul_add, V]
  rw [hp, norm_mul, norm_mul, norm_mul, norm_mul, I.phase_norm, one_mul, norm_inv, norm_pow,
    hscaleC, Complex.norm_exp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ ≤ (Cd * hmsosCanonicalSourceNormalization T Dk 0) * Real.exp (V * Δ.re) *
        Real.exp (Cuv + Cv + Cq + Ct) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hDet (Real.exp_pos _).le) hrExp
        (Real.exp_pos _).le (le_trans (by positivity) (mul_le_mul_of_nonneg_right hDet
          (Real.exp_pos _).le))
    _ = _ := by rw [mul_assoc Cd, hM]; ring

set_option backward.isDefEq.respectTransparency false in
/-- Supply the prefactor bound at the very dispersion and bulk scalar of
the shared-stop comparison. The vacuum summation is the outer shell sum
in the shared sampled member. The order of adding it to the quadratic
density leaves the complex scalar itself equal (Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem hmsosCanonicalSampledPrefactor_of_sharedStop
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {Member : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → Type*}
    {Coordinates : ∀ {β ξ w}, Member β ξ w → RGTorusShape → (Fin 3 → ℂ) → Type*}
    (X : HmsosCanonicalSharedSampledStop K hK W Member Coordinates)
    {β ξ w} (m : Member β ξ w)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (B : SourceCriticalHistory) {d n : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix d n)
    (uv : (RGTorusEdgeOrbit T → ℂ) → ℂ) (seed : (RGTorusEdgeOrbit T → ℂ) → Algebra d)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (J : ℕ)
    (select : Fin 2 → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (phase : ℂ) (Cuv Cv Cq Ct Cd : ℝ)
    (I : HmsosCanonicalSampledPrefactorInputs T y (X.cutoff m) B G uv seed ω q J
      (X.dispersion m) select phase (X.vacuumUltraviolet m) (∑' j, X.vacuumShell m j)
      (X.quadraticBulkDensity m) Cuv Cv Cq Ct Cd)
    (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (t : ℂ)
    (hZ : ∀ j ≤ J, ((criticalCausalNormalization
      (criticalCanonicalNormalizationJet (X.cutoff m) B.lambda)).Z j : ℂ) ≠ 0) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (X.cutoff m) B.lambda)
    let S := ((G.terminalMoments uv seed).toReadouts P).rescale (R.Z J) (T.scale : ℂ) t
    ‖S.prefactor‖ ≤ Cd * Real.exp (Cuv + Cv + Cq + Ct) *
      hmsosCanonicalSourceNormalization T (X.dispersion m) (X.bulkScalar m) := by
  intro R S
  rw [HmsosCanonicalSharedSampledStop.bulkScalar, add_right_comm (X.vacuumUltraviolet m)]
  exact hmsosCanonicalSampledPrefactor_of_logBounds T y (X.cutoff m) B G uv seed ω q J
    (X.dispersion m) select phase _ _ _ Cuv Cv Cq Ct Cd I P t hZ

end TiltedIsing.Impl.Transfer
