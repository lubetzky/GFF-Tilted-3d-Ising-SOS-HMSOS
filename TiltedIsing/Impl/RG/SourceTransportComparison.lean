-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.EdgeProfileRepresentation
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularContinuation
public import TiltedIsing.Impl.Height.LogKernelFourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The density-source transport and the finite-cutoff comparison

`prop:smooth-source-cumulants` (Proposition 5.56 [`prop:smooth-source-cumulants`]) and its proof (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).

* `Packet9SmoothSourceKernelComparisonAbstract` records only the exponent shape of the displayed
 inequality `eq:smooth-source-kernel-comparison` (§5.7.1 [`sec:sharp-source-flow`]), with the anchored norms
 `‖ΔW_{j;n,m}‖_{1,j}` replaced by an arbitrary number. It is NOT a statement and is never to be used
 as a premise (see its docstring).
* The profile transport `J_{i,ω} = ∑_r c_{r,ω} A_{k,i}(·,r)` (Proposition 5.56 [`prop:smooth-source-cumulants`]) is defined as a
 complex Schwartz function on the reference sampling plane, and its Fourier support is
 proved to lie in the closed annulus `{ε ≤ 2π k ‖w‖ ≤ R}`, whence the two hypotheses
 `HasCompactSupport (𝓕 J)` and `0 ∉ tsupport (𝓕 J)` of the annular consumer
 `referenceLatticeSmoothSourceCumulant_of_cutoffComparison`.
* `Packet9FiniteCutoffSignedDensity` renders `eq:finite-cutoff-signed-density`
 (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]) on existing objects, with the actual adapted cutoff reference
 `referenceLatticeHigherAnnularCutoff`; `packet9_largeScaleComparison_of_finiteCutoffSignedDensity`
 derives `Packet9AnnularLargeScaleComparisonInput` from it, the transport, and the annular zero limit.
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

/-! ### The displayed shell comparison (statement only) -/

/-- Never to be used as a premise or a hypothesis. It has no content beyond the
exponent shape of `eq:smooth-source-kernel-comparison` (§5.7.1 [`sec:sharp-source-flow`]): the anchored norms
are replaced by an arbitrary number `ΔW j n m`, so the statement is a bound on a free parameter
and says nothing about the lattice or continuum shell kernels. Here `s j` is the infrared scale
`s_j` and `ΔW j n m` stands for `‖ΔW_{j;n,m}‖_{1,j}`, the summed anchored bounds of the marked trees that remain after the
common local trees of the lattice and continuum expansions are identified on the specified
Fourier supports (§5.7.1 [`sec:sharp-source-flow`]). For `n ≥ 2` external fermions and `m ≥ 1` sources, and for
the scalar term extracted on a single shell (`n = 0`, `m ≥ 2`),
`s_j^{n/2+m-2} ‖ΔW_{j;n,m}‖_{1,j} ≤ C_m 2^{-bj}` with `b = 1/128`, and `C_m` depends on `m`
alone. NB. This is NOT a statement about existing objects: the lattice and continuum
`n`-fermion `m`-source shell kernels, the marked-tree expansions, and the anchored norms at scale
`j` are not defined in the repository (the first-step norm is `firstBulkSourceMarkedNorm`,
`BulkFirstStepSourceMarkedSupport.lean`; the lattice scalar kernels `W_{j,m}` exist only
through the statement `SourceShellSummabilityStatementAt`, `CoefficientRgSourceFunctionalSeries.lean`,
where `s_j = infraredScale D.shell j = d⋆ 2^{-j}`). -/
def Packet9SmoothSourceKernelComparisonAbstract (s : ℕ → ℝ) (ΔW : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (2 ≤ n ∨ (n = 0 ∧ 2 ≤ m)) → ∀ j : ℕ,
    s j ^ ((n : ℝ) / 2 + m - 2) * ΔW j n m ≤ C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * j)

/-! ### Fourier transform of a dilated function -/

/-- Dilation of the Fourier transform on the reference sampling plane:
`𝓕 (f (k⁻¹ · )) (w) = k² 𝓕 f (k w)`. -/
theorem packet9_fourier_dilate (f : ReferenceSamplingPlane → ℂ) {k : ℝ} (hk : 0 < k)
    (w : ReferenceSamplingPlane) :
    𝓕 (fun x : ReferenceSamplingPlane => f (k⁻¹ • x)) w = (k ^ 2 : ℝ) • 𝓕 f (k • w) := by
  simp only [Real.fourier_eq]
  let g : ReferenceSamplingPlane → ℂ := fun y => 𝐞 (-(inner ℝ (k • y) w)) • f y
  have h := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure ReferenceSamplingPlane) g hk.le
  have hx : ∀ x : ReferenceSamplingPlane, g (k⁻¹ • x) = 𝐞 (-(inner ℝ x w)) • f (k⁻¹ • x) := by
    intro x
    simp only [g]
    rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  have hy : ∀ y : ReferenceSamplingPlane, g y = 𝐞 (-(inner ℝ y (k • w))) • f y := by
    intro y
    simp only [g]
    rw [real_inner_smul_left, real_inner_smul_right]
  simp only [hx, hy, finrank_euclideanSpace_fin] at h
  simpa using h

/-! ### The profile transport -/

/-- The dilation `x ↦ k⁻¹ x` of the reference sampling plane. -/
noncomputable def packet9Dilation (k : ℕ+) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 ((((k : ℕ) : ℝ))⁻¹)
    (inv_ne_zero (by exact_mod_cast k.ne_zero)))

theorem packet9Dilation_apply (k : ℕ+) (x : ReferenceSamplingPlane) :
    packet9Dilation k x = (((k : ℕ) : ℝ))⁻¹ • x := rfl

/-- The profile transport of `prop:smooth-source-cumulants` (Proposition 5.56 [`prop:smooth-source-cumulants`]):
`J_{i,ω} = ∑_r c_{r,ω} A_{k,i}(·,r)` on the reference sampling plane, with
`A_{k,i}(x,r) = k⁻¹ a_{k,i,r}(x/k)` the continuum form of `eq:smooth-edge-source`. The density
coefficients `c_{r,ω}` of `thm:sharp-source-flow` (Proposition 5.50 [`thm:sharp-source-flow`]) are a parameter: that
proposition has no Lean statement yet. -/
noncomputable def packet9TransportedSource (c : Fin 3 → Bool → ℂ) (a : EdgeSourceProfiles)
    (k : ℕ+) (ω : Bool) : 𝓢(ReferenceSamplingPlane, ℂ) :=
  ∑ r : Fin 3, c r ω • ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9Dilation k) (packet9ComplexProfile a k r)

theorem packet9TransportedSource_apply (c : Fin 3 → Bool → ℂ) (a : EdgeSourceProfiles)
    (k : ℕ+) (ω : Bool) (x : ReferenceSamplingPlane) :
    packet9TransportedSource c a k ω x =
      ∑ r : Fin 3, c r ω * ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
        ((a k r ((((k : ℕ) : ℝ))⁻¹ • x) : ℝ) : ℂ) := by
  simp [packet9TransportedSource, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    packet9ComplexProfile, packet9Dilation_apply, mul_assoc]

/-- The closed annulus `{ε ≤ 2π k ‖w‖ ≤ R}` in the Mathlib frequency variable `w`. -/
def packet9TransportAnnulus (ε R : ℝ) (k : ℕ+) : Set ReferenceSamplingPlane :=
  {w | ε ≤ 2 * Real.pi * ((k : ℕ) : ℝ) * ‖w‖ ∧ 2 * Real.pi * ((k : ℕ) : ℝ) * ‖w‖ ≤ R}

theorem packet9_isClosed_transportAnnulus (ε R : ℝ) (k : ℕ+) :
    IsClosed (packet9TransportAnnulus ε R k) := by
  unfold packet9TransportAnnulus
  refine IsClosed.inter ?_ ?_
  · exact isClosed_le (f := fun _ : ReferenceSamplingPlane => ε)
      (g := fun w : ReferenceSamplingPlane => 2 * Real.pi * ((k : ℕ) : ℝ) * ‖w‖)
      continuous_const (continuous_const.mul continuous_norm)
  · exact isClosed_le (f := fun w : ReferenceSamplingPlane => 2 * Real.pi * ((k : ℕ) : ℝ) * ‖w‖)
      (g := fun _ : ReferenceSamplingPlane => R)
      (continuous_const.mul continuous_norm) continuous_const

/-- Mathlib's Fourier transform of a complexified real profile is the unscaled transform of
the convention at `2π w`. -/
theorem packet9_profile_fourier (a : EdgeSourceProfiles) (k : ℕ+) (r : Fin 3)
    (q : ReferenceSamplingPlane) :
    𝓕 (⇑(packet9ComplexProfile a k r) : ReferenceSamplingPlane → ℂ) q =
      logKernelFourierTransform (a k r) ((2 * Real.pi) • q) := by
  rw [logKernelFourierTransform_eq_mathlib, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]
  rfl

/-- The Fourier transform of the transported source, in terms of the transforms of the
profiles. -/
theorem packet9_transportedSource_fourier_apply (c : Fin 3 → Bool → ℂ) (a : EdgeSourceProfiles)
    (k : ℕ+) (ω : Bool) (w : ReferenceSamplingPlane) :
    𝓕 (⇑(packet9TransportedSource c a k ω) : ReferenceSamplingPlane → ℂ) w =
      ∑ r : Fin 3, c r ω * ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((k : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
        logKernelFourierTransform (a k r) ((2 * Real.pi) • (((k : ℕ) : ℝ) • w)) := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  rw [← SchwartzMap.fourier_coe]
  have h : 𝓕 (packet9TransportedSource c a k ω) = ∑ r : Fin 3, c r ω • ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9Dilation k)
        (packet9ComplexProfile a k r)) := by
    simp only [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum, map_smul,
      packet9TransportedSource]
  rw [h]
  simp only [sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [SchwartzMap.fourier_coe]
  have hφ : (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9Dilation k)
      (packet9ComplexProfile a k r)) : ReferenceSamplingPlane → ℂ) =
      fun x => (packet9ComplexProfile a k r) ((((k : ℕ) : ℝ))⁻¹ • x) := by
    funext x
    simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, packet9Dilation_apply]
  rw [hφ, packet9_fourier_dilate _ hk, packet9_profile_fourier]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- If the transforms of the profiles at scale `k` are supported in the annulus
`ε ≤ ‖p‖ ≤ R`, the transform of every transported source is supported in the closed annulus
`{ε ≤ 2π k ‖w‖ ≤ R}`, for every choice of the density coefficients. -/
theorem packet9_transportedSource_fourier_tsupport_subset (c : Fin 3 → Bool → ℂ)
    (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool) {ε R : ℝ}
    (hsupp : ∀ r, tsupport (fun p => logKernelFourierTransform (a k r) p) ⊆
      {p : ReferenceSamplingPlane | ε ≤ ‖p‖ ∧ ‖p‖ ≤ R}) :
    tsupport (𝓕 (⇑(packet9TransportedSource c a k ω) : ReferenceSamplingPlane → ℂ)) ⊆
      packet9TransportAnnulus ε R k := by
  refine closure_minimal ?_ (packet9_isClosed_transportAnnulus ε R k)
  intro w hw
  by_contra hnot
  apply hw
  rw [packet9_transportedSource_fourier_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hzero : logKernelFourierTransform (a k r) ((2 * Real.pi) • (((k : ℕ) : ℝ) • w)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem => hnot ?_
    obtain ⟨h1, h2⟩ := hsupp r hmem
    have hnorm : ‖(2 * Real.pi) • (((k : ℕ) : ℝ) • w)‖ = 2 * Real.pi * ((k : ℕ) : ℝ) * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      ring
    rw [hnorm] at h1 h2
    exact ⟨h1, h2⟩
  rw [hzero, mul_zero]

/-- The transported sources of an annular profile list have compactly supported Fourier
transforms. -/
theorem packet9_transportedSource_fourier_hasCompactSupport {m : ℕ} {ε R : ℝ}
    {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (c : Fin 3 → Bool → ℂ) (k : ℕ+)
    (i : Fin m) (ω : Bool) :
    HasCompactSupport (𝓕 (⇑(packet9TransportedSource c (a i) k ω) : ReferenceSamplingPlane → ℂ)) := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hsub := packet9_transportedSource_fourier_tsupport_subset c (a i) k ω
    (fun r => ha.2.2.2.1 i k r)
  have hball : packet9TransportAnnulus ε R k ⊆
      Metric.closedBall (0 : ReferenceSamplingPlane) (R / (2 * Real.pi * ((k : ℕ) : ℝ))) := by
    intro w hw
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)]
    nlinarith [hw.2]
  exact IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _)
    (hsub.trans hball)

/-- The transported sources of an annular profile list have Fourier transforms vanishing near
the origin. -/
theorem packet9_transportedSource_fourier_zero_notMem {m : ℕ} {ε R : ℝ}
    {S : ℕ × ℕ → ℝ} {a : Fin m → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (c : Fin 3 → Bool → ℂ) (k : ℕ+)
    (i : Fin m) (ω : Bool) :
    (0 : ReferenceSamplingPlane) ∉
      tsupport (𝓕 (⇑(packet9TransportedSource c (a i) k ω) : ReferenceSamplingPlane → ℂ)) := by
  intro h0
  have := (packet9_transportedSource_fourier_tsupport_subset c (a i) k ω
    (fun r => ha.2.2.2.1 i k r)) h0
  have h1 := this.1
  simp at h1
  linarith [ha.1]

/-! ### The finite-cutoff signed density and the large-scale comparison input -/

/-- `eq:finite-cutoff-signed-density` (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]) on existing objects. For each order
`m ≥ 3`, annulus and seminorm bound there are a scale threshold `k₀` and a constant `C ≥ 0`
such that, for every annular profile list and every `k ≥ k₀`, for all sufficiently large tori
(the family `T`, indexed by `i`), then all sufficiently large cutoffs `N`, then all sufficiently
large finite edge sets `F`, the mixed derivative of the physical source functional at the
sampled sources differs from the actual adapted annular cutoff coefficient
`referenceLatticeHigherAnnularCutoff` (with the transported sources `J_{i,ω}`, the reference
potential `P`, cutoff profile `χ` and coupling `g`, all fixed before `m`) by at most
`C k^{-1/128}`. The density coefficients `c`, the reference data `P, χ` and the coupling `g` are
parameters; the source takes them from `thm:sharp-source-flow` and the selected matched
coupling. NB. The tori `T` are a parameter (the source's adapted tori of period `L`); the
statement does not require them to grow. -/
def Packet9FiniteCutoffSignedDensity
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hT : ∀ i, (T i).det ≠ 0)
    (c : Fin 3 → Bool → ℂ) (g : ℂ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      ∀ ha : Packet10UniformAnnularEdgeProfiles ε R S a, ∀ k : ℕ+, k₀ ≤ k →
        ∀ᶠ i : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ F : Finset CoefficientRgEdge in atTop,
          ‖iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0
              (fun j e => smoothSource_latticeProfile ((k : ℕ) : ℝ)
                (packet9ComplexProfile (a j) k) e.val) -
            referenceLatticeHigherAnnularCutoff P χ (T i) (hT i)
              (fun j ω => packet9TransportedSource c (a j) k ω)
              (fun j ω => packet9_transportedSource_fourier_hasCompactSupport ha c k j ω)
              N g‖ ≤ C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))

/-- `Packet9AnnularLargeScaleComparisonInput` from the finite-cutoff signed density at a small
coupling, the transport, and the annular zero limit
(`referenceLatticeHigherAnnularPairing_nested_zero_smallCoupling`). The coupling radius `ε`
depends on the reference data `P, χ`, the compact shape set `K` and the tori, never on the
order `m`: this is the source's order-independent smallness requirement. The reference sequence
is the actual adapted cutoff coefficient at one torus of the family, which tends to zero. -/
theorem packet9_largeScaleComparison_of_finiteCutoffSignedDensity
    (ν : StationaryErgodicLozengeLaw) (B : CoefficientRgBulkSourceResponseData ν)
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ ε > (0 : ℝ), ∀ (Sh : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (_hSh : ∀ i, Sh i ∈ K)
      (V : ℕ → ℝ) (_hV : ∀ i, 1 ≤ V i)
      (hB : ∀ i, (Real.sqrt (V i) • Sh i).det ≠ 0) (c : Fin 3 → Bool → ℂ) (g : ℂ),
      g ∈ ball (0 : ℂ) ε →
      Packet9FiniteCutoffSignedDensity ν B P χ (fun i => Real.sqrt (V i) • Sh i) hB c g →
      Packet9AnnularLargeScaleComparisonInput ν B := by
  obtain ⟨ε, hε, hlim⟩ :=
    referenceLatticeHigherAnnularPairing_nested_zero_smallCoupling P hP hδ hw χ K hK hvol
  refine ⟨ε, hε, ?_⟩
  intro Sh hSh V hV hB c g hg hSD m hm ε' R S
  obtain ⟨k₀, C, hC, hSD'⟩ := hSD m hm ε' R S
  refine ⟨k₀, C, hC, fun a ha k hk => ?_⟩
  have hfix := (hlim atTop Sh hSh V hV hB m hm
    (fun j ω => packet9TransportedSource c (a j) k ω)
    (fun j ω => packet9_transportedSource_fourier_hasCompactSupport ha c k j ω)
    (fun j ω => packet9_transportedSource_fourier_zero_notMem ha c k j ω)).1
  obtain ⟨i, hi⟩ := (hSD' a ha k hk).exists
  exact ⟨fun N => referenceLatticeHigherAnnularCutoff P χ (Real.sqrt (V i) • Sh i) (hB i)
      (fun j ω => packet9TransportedSource c (a j) k ω)
      (fun j ω => packet9_transportedSource_fourier_hasCompactSupport ha c k j ω) N g,
    (hfix i).tendsto_at hg, hi⟩

end TiltedIsing.Impl.RG.Weak51
