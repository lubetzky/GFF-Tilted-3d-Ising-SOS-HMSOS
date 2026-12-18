-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3MarkedGaussianComposition
public import TiltedIsing.Impl.Reference.C3WardCalibration
import TiltedIsing.Impl.Reference.GMT20FiniteModelWick
import Mathlib.Tactic

/-! # Two independent finite C.3 Fourier sources

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The connected coefficient is formed from
the signed two-label weight of the native UV restart. Periodic transfer
labels use minus-field momentum minus plus-field momentum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The periodic momentum of a density transfer in the original adapted units. -/
noncomputable def packet7C3WardPeriodicMode (L : ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))

/-- The signed Fourier phase in the original physical position coordinates. -/
noncomputable def packet7C3WardDensityPhase (G : AdaptedInfraredCutoffData)
    (L : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp (-Complex.I *
    (dot ((packet7C3Parameters G).chart (packet7C3WardPeriodicMode L k)) x : ℂ))

private theorem modePhase_pair_eq_densityPhase (G : AdaptedInfraredCutoffData)
    (L : ℝ) (a b : ℤ × ℤ) (x : ℝ × ℝ) :
    let P := packet7C3Parameters G
    P.modePhase L true a x * P.modePhase L false b x =
      packet7C3WardDensityPhase G L (b-a) x := by
  intro P
  change Complex.exp (Complex.I * (dot (P.chart (adaptedMode L a)) x : ℂ)) *
      Complex.exp (-Complex.I * (dot (P.chart (adaptedMode L b)) x : ℂ)) =
    Complex.exp (-Complex.I * (dot (P.chart (packet7C3WardPeriodicMode L (b-a))) x : ℂ))
  rw [← Complex.exp_add, P.dot_chart, P.dot_chart, P.dot_chart]
  congr 1
  simp only [dot, adaptedMode, packet7C3WardPeriodicMode, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

/-- Transfer labels of the finite native carrier before removing inactive modes. -/
noncomputable def packet7C3WardTransferSet (L : ℝ) (N : ℤ) : Finset (ℤ × ℤ) :=
  ((irModes (gmt20NativeUVRadius N) L).product (irModes (gmt20NativeUVRadius N) L)).image
    (fun p => p.2 - p.1)

/-- A density Fourier coefficient on the native carrier, with both C.3 masks,
in the native ordered plus-minus convention. -/
noncomputable def packet7C3WardDensityMode (G : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (ω : ℤˣ) (k : ℤ × ℤ) : Alg (irDim (gmt20NativeUVRadius N) L) :=
  let b := gmt20NativeUVRadius N
  let χ := packet7C3UVProfile.cutoff (packet7C3Parameters G) L N
  ((L : ℂ)^4)⁻¹ • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L,
    if d - a = k ∧ χ a ≠ 0 ∧ χ d ≠ 0 then
      phiMode b L true a ω * phiMode b L false d ω
    else 0

/-- Finite Fourier reconstruction for either chirality on the very same
native carrier. The C.3 masks survive the reduction to periodic transfers. -/
theorem packet7C3Ward_pointDensity_eq_fourierSum (G : AdaptedInfraredCutoffData)
    (L : ℝ) (N : ℤ) (ω : ℤˣ) (x : ℝ × ℝ) :
    packet7C3PointField G L N true ω x * packet7C3PointField G L N false ω x =
      ∑ k ∈ packet7C3WardTransferSet L N,
        packet7C3WardDensityPhase G L k x • packet7C3WardDensityMode G L N ω k := by
  classical
  let b := gmt20NativeUVRadius N
  let A := irModes b L
  let χ := packet7C3UVProfile.cutoff (packet7C3Parameters G) L N
  let P := packet7C3Parameters G
  let B := packet7C3WardTransferSet L N
  let e (k : ℤ × ℤ) := packet7C3WardDensityPhase G L k x
  let f (a d : ℤ × ℤ) := phiMode b L true a ω * phiMode b L false d ω
  let z := ((L : ℂ)^2)⁻¹
  let Z := ((L : ℂ)^4)⁻¹
  have hz : z*z = Z := by simp [z, Z, ← inv_pow, pow_two]; ring
  change (z • ∑ a ∈ A, if χ a = 0 then 0 else P.modePhase L true a x •
      phiMode b L true a ω) * (z • ∑ d ∈ A, if χ d = 0 then 0 else P.modePhase L false d x •
      phiMode b L false d ω) =
    ∑ k ∈ B, e k • (Z • ∑ a ∈ A, ∑ d ∈ A,
      if d-a = k ∧ χ a ≠ 0 ∧ χ d ≠ 0 then f a d else 0)
  rw [smul_mul_smul_comm, hz]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [← smul_comm (M := ℂ) Z, ← Finset.smul_sum]
  congr 1
  simp_rw [Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hB : d-a ∈ B := Finset.mem_image.mpr ⟨(a,d), Finset.mem_product.mpr ⟨ha,hd⟩, rfl⟩
  rw [Finset.sum_eq_single_of_mem (d-a) hB]
  · by_cases h₁ : χ a = 0 <;> by_cases h₂ : χ d = 0 <;>
      simp [h₁, h₂]
    rw [smul_smul]
    exact congrArg (fun c : ℂ => c • f a d)
      ((mul_comm (P.modePhase L false d x) (P.modePhase L true a x)).trans
        (modePhase_pair_eq_densityPhase G L a d x))
  · intro k _ hk
    rw [ite_eq_right (fun h => hk h.1.symm), smul_zero]

/-- Test one labelled density in finite Fourier coordinates. The test is
specified by its normalized Haar Fourier coefficients at the physical
transfer momenta. The factor `L²` pairs the density Fourier series
against unnormalized Haar measure. -/
noncomputable def packet7C3WardTestedDensity
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) : Alg (irDim (gmt20NativeUVRadius N) L) :=
  ((L : ℂ)^2 / packet7C3WardInitialDensity G g ω) •
    ∑ k ∈ packet7C3WardTransferSet L N, a k • packet7C3WardDensityMode G L N ω k

/-- The normalized Fourier coefficient of the periodized test, from its
Euclidean Fourier transform in physical coordinates. -/
noncomputable def packet7C3WardPeriodizedFourier (G : AdaptedInfraredCutoffData)
    (L : ℝ) (Jhat : (ℝ × ℝ) → ℂ) (k : ℤ × ℤ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * Jhat ((packet7C3Parameters G).chart (packet7C3WardPeriodicMode L k))

/-- The Haar pairing cancels the inverse area of the periodized test.
The native density now carries just one inverse initial readout per label. -/
theorem packet7C3WardTestedDensity_periodizedFourier
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (ω : ℤˣ) (Jhat : (ℝ × ℝ) → ℂ) :
    packet7C3WardTestedDensity G g L N ω (packet7C3WardPeriodizedFourier G L Jhat) =
      (packet7C3WardInitialDensity G g ω)⁻¹ •
        ∑ k ∈ packet7C3WardTransferSet L N,
          Jhat ((packet7C3Parameters G).chart (packet7C3WardPeriodicMode L k)) •
            packet7C3WardDensityMode G L N ω k := by
  unfold packet7C3WardTestedDensity packet7C3WardPeriodizedFourier
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  have hL' : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  let a := Jhat ((packet7C3Parameters G).chart (packet7C3WardPeriodicMode L k))
  let n := packet7C3WardInitialDensity G g ω
  change ((L : ℂ)^2 / n) * (((L : ℂ)^2)⁻¹ * a) = n⁻¹ * a
  calc
    _ = ((L : ℂ)^2 * ((L : ℂ)^2)⁻¹) * (n⁻¹ * a) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ hL', one_mul]

/-- The constant Fourier test equals the actual unit insertion of the
native one-source recursion, divided by its own initial outgoing readout. -/
theorem packet7C3WardTestedDensity_constant
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (N : ℤ) (ω : ℤˣ) :
    packet7C3WardTestedDensity G g L N ω (fun k => if k = 0 then 1 else 0) =
      (packet7C3WardInitialDensity G g ω)⁻¹ •
        gmt20NativeUVInsertion (packet7C3Parameters G) packet7C3UVProfile L N ω ω := by
  classical
  let b := gmt20NativeUVRadius N
  let A := irModes b L
  let χ := packet7C3UVProfile.cutoff (packet7C3Parameters G) L N
  let f (a d : ℤ × ℤ) := phiMode b L true a ω * phiMode b L false d ω
  have hZ : (packet7C3Parameters G).Z = 1 := packet7C3_bareField_eq_one G
  have hfactor : (L : ℂ)^2 / packet7C3WardInitialDensity G g ω *
      ((L : ℂ)^4)⁻¹ = (packet7C3WardInitialDensity G g ω)⁻¹ * ((L : ℂ)^2)⁻¹ := by
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    simp only [div_eq_mul_inv]
    rw [mul_comm ((L : ℂ)^2), mul_assoc, ← div_eq_mul_inv]
    congr 1
    field_simp
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha⟩ := hA
    have hB : (0 : ℤ × ℤ) ∈ packet7C3WardTransferSet L N :=
      Finset.mem_image.mpr ⟨(a,a), Finset.mem_product.mpr ⟨ha,ha⟩, sub_self a⟩
    unfold packet7C3WardTestedDensity
    rw [Finset.sum_eq_single_of_mem 0 hB]
    · change ((L : ℂ)^2 / packet7C3WardInitialDensity G g ω) •
          ((1 : ℂ) • packet7C3WardDensityMode G L N ω 0) = _
      rw [one_smul, packet7C3WardDensityMode, gmt20NativeUVInsertion, hZ]
      simp only [Complex.ofReal_one, one_mul, smul_smul]
      rw [hfactor]
      refine congrArg (fun v : Alg (irDim b L) =>
        ((packet7C3WardInitialDensity G g ω)⁻¹ * ((L : ℂ)^2)⁻¹) • v) ?_
      refine Finset.sum_congr rfl fun c hc => ?_
      change (∑ d ∈ A, if d - c = 0 ∧ χ c ≠ 0 ∧ χ d ≠ 0 then f c d else 0) =
        if χ c = 0 then 0 else f c c
      rw [Finset.sum_eq_single_of_mem c hc]
      · by_cases hχ : χ c = 0 <;> simp [hχ]
      · intro d _ hd
        exact ite_eq_right (fun h => hd (sub_eq_zero.mp h.1))
    · intro k _ hk
      simp [hk]
  · have h : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hB : packet7C3WardTransferSet L N = ∅ := by
      unfold packet7C3WardTransferSet
      change (A.product A).image _ = ∅
      simp [h]
    unfold packet7C3WardTestedDensity gmt20NativeUVInsertion
    change _ = (packet7C3WardInitialDensity G g ω)⁻¹ •
      ((((packet7C3Parameters G).Z : ℂ) * (L : ℂ)^2)⁻¹ •
        ∑ a ∈ A, if χ a = 0 then 0 else f a a)
    simp [h, hB]

/-- The actual finite UV weight with two tested densities, each with its
own chirality and Fourier profile. The ordinary part is the native restart. -/
noncomputable def packet7C3WardUVWeight
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let b := gmt20NativeUVRadius N
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let ρ₁ := substitute (packet7C3WardTestedDensity G g L N ω₁ a₁)
  let ρ₂ := substitute (packet7C3WardTestedDensity G g L N ω₂ a₂)
  let integrate := fun A => gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) A)
  ⟨gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N,
    integrate (U * ρ₁), integrate (U * ρ₂), integrate (U * ρ₁ * ρ₂)⟩

/-- The guarded finite two-label logarithm splits into the mixed UV scalar
and the terminal integration at depth zero, with its original field
normalization. This identity applies also to opposite chiralities. -/
theorem packet7C3WardFiniteZeroStop_split_of_guards
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let cov := packet7C3RetainedCovariance G L 0
    let E := (partialWick cov).comp substitute.toLinearMap
    let U : Packet7C3MarkedWeight _ := ⟨E W.ordinary, E W.left, E W.right, E W.mixed⟩
    let T := packet7C3IntegrateMarks cov (logNormalized W.ordinary) W.normalizedMarks
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 →
    scalarPart U.mixedLog = scalarPart W.mixedLog + scalarPart T.mixedLog := by
  intro W cov E U T hW hT
  exact packet7C3MixedLog_eq_weightScalar_add_integrateNormalized cov W hW hT

end TiltedIsing.Impl.Reference
