-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYStep3Readout
public import TiltedIsing.Impl.RG.GaussianUVYStep1BareCumulant
public import TiltedIsing.Impl.RG.GaussianUVYNativeDensity
public import TiltedIsing.Impl.Reference.C3AnnularTopMask
public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
public import TiltedIsing.Impl.Reference.GMT20UVSmallPeriodPotential
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import TiltedIsing.Impl.Reference.C3WardFiniteMoments
import TiltedIsing.Impl.Reference.C3WardProfileInsertion
import TiltedIsing.Impl.Reference.NativeUVInputC3TopTestedCumulant
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import all TiltedIsing.Impl.Reference.C3WardUVScalar
import Mathlib.Tactic

@[expose] public section

open MeasureTheory TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.GMT17Native
open TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

/-- The fractional top scale in the coefficient identity is the UV
cutoff scale after changing to native torus momentum. -/
theorem packet8Y_fractionalCutoff_eq
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (j : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hscale : (j : ℝ) + θ = (N : ℝ) - Real.logb 2 (packet8UVLengthUnit D))
    (n : ℤ × ℤ) :
    let s := packet7InitialRadius D / 2
    let σ := packet8UVLengthUnit D
    let top := packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁
    (packet7C3Parameters D).uvCutoff L N n = nativeUVC3TopCutoff (s * L) top j n := by
  dsimp only
  let σ := packet8UVLengthUnit D
  let s := packet7InitialRadius D / 2
  have hsσ : s = σ := by
    dsimp [s, σ, packet7InitialRadius, packet8UVLengthUnit]
    ring
  have hs : 0 < s := by
    rw [hsσ]
    exact div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hnorm : adaptedMode L n = s • referenceDensityShellMomentum (s * L) n := by
    ext <;>
      simp only [adaptedMode, referenceDensityShellMomentum,
        referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [ne_of_gt hL, ne_of_gt hs, ne_of_gt (mul_pos hs hL)] <;>
      ring
  have hnorm' : planeNorm (adaptedMode L n) = s *
      momentumNorm (referenceDensityShellMomentum (s * L) n) := by
    change momentumNorm (adaptedMode L n) = _
    rw [hnorm]
    exact momentumNorm_scale (referenceDensityShellMomentum (s * L) n) s hs
  have hσpos : 0 < σ := by rw [← hsσ]; exact hs
  have hlog : Real.rpow 2 (Real.logb 2 σ) = σ :=
    Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) hσpos
  have hscale' : (j : ℝ) + θ = (N : ℝ) - Real.logb 2 σ := by
    change (j : ℝ) + θ = (N : ℝ) - Real.logb 2 σ
    exact hscale
  have hN : (N : ℝ) = (j : ℝ) + θ + Real.logb 2 σ := by
    linarith
  have hpowInt : (2 : ℝ)^(-N) = Real.rpow 2 (-(N : ℝ)) := by
    simpa using (Real.rpow_intCast 2 (-N)).symm
  have hneglog : Real.rpow 2 (-Real.logb 2 σ) = σ⁻¹ := by
    calc
      Real.rpow 2 (-Real.logb 2 σ) = (Real.rpow 2 (Real.logb 2 σ))⁻¹ :=
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _
      _ = σ⁻¹ := by rw [hlog]
  have hcoef : (2 : ℝ)^(-N) * s =
      (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁ : ℝ) *
        (2 : ℝ)^(-(j : ℤ)) := by
    calc
      (2 : ℝ)^(-N) * s = Real.rpow 2 (-(N : ℝ)) * σ := by rw [hpowInt, hsσ]
      _ = Real.rpow 2 (-((j : ℝ) + θ + Real.logb 2 σ)) * σ := by rw [hN]
      _ = Real.rpow 2 (-((j : ℝ) + θ)) * Real.rpow 2 (-Real.logb 2 σ) * σ := by
        have hsplit := Real.rpow_add (by norm_num : (0 : ℝ) < 2)
          (-((j : ℝ) + θ)) (-Real.logb 2 σ)
        rw [show -((j : ℝ) + θ + Real.logb 2 σ) =
          -((j : ℝ) + θ) + -Real.logb 2 σ by ring]
        exact congrArg (fun x : ℝ => x * σ) hsplit
      _ = Real.rpow 2 (-θ) * Real.rpow 2 (-(j : ℝ)) := by
        rw [hneglog]
        have hsplit : Real.rpow 2 (-((j : ℝ) + θ)) =
            Real.rpow 2 (-θ) * Real.rpow 2 (-(j : ℝ)) := by
          calc
            Real.rpow 2 (-((j : ℝ) + θ)) = Real.rpow 2 ((-θ) + (-(j : ℝ))) := by
              congr 1 <;> ring
            _ = Real.rpow 2 (-θ) * Real.rpow 2 (-(j : ℝ)) :=
              Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
        calc
          Real.rpow 2 (-((j : ℝ) + θ)) * σ⁻¹ * σ =
              (Real.rpow 2 (-θ) * Real.rpow 2 (-(j : ℝ))) * σ⁻¹ * σ :=
            congrArg (fun x : ℝ => x * σ⁻¹ * σ) hsplit
          _ = Real.rpow 2 (-θ) * Real.rpow 2 (-(j : ℝ)) := by
            field_simp [ne_of_gt hσpos]
      _ = (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁ : ℝ) *
          (2 : ℝ)^(-(j : ℤ)) := by
        rw [show (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁ : ℝ) =
            Real.rpow 2 (-θ) by rfl,
          show (2 : ℝ)^(-(j : ℤ)) = Real.rpow 2 (-(j : ℝ)) by
            simpa using (Real.rpow_intCast 2 (- (j : ℤ))).symm]
  rw [GMT20Parameters.uvCutoff_eq, nativeUVC3TopCutoff]
  change GMT17Native.chartProfile
      ((2 : ℝ)^(-N) * planeNorm (adaptedMode L n)) =
    GMT17Native.chartProfile
      ((packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁ : ℝ) *
        (2 : ℝ)^(-(j : ℤ)) *
          momentumNorm (referenceDensityShellMomentum (s * L) n))
  rw [hnorm']
  have htop : (packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁ : ℝ) =
      Real.rpow 2 (-θ) := rfl
  rw [htop]
  congr 1
  calc
    (2 : ℝ)^(-N) * (s * momentumNorm (referenceDensityShellMomentum (s * L) n)) =
        ((2 : ℝ)^(-N) * s) * momentumNorm (referenceDensityShellMomentum (s * L) n) := by ring
    _ = ((packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁ : ℝ) *
        (2 : ℝ)^(-(j : ℤ))) * momentumNorm (referenceDensityShellMomentum (s * L) n) := by
      rw [hcoef]

/-- The fractional scale identity supplies the geometric reserve needed by
the canonical projection, uniformly down to depth zero. -/
theorem packet8Y_stepIndex_le_nativeScale
    (D : AdaptedInfraredCutoffData) (N : ℤ) (j : ℕ) (θ : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hscale : (j : ℝ) + θ = (N : ℝ) - Real.logb 2 (packet8UVLengthUnit D)) :
    (2 : ℝ) ^ (N - (j : ℤ) - 1) ≤ packet8UVLengthUnit D := by
  let σ := packet8UVLengthUnit D
  have hσ : 0 < σ := by
    dsimp [σ, packet8UVLengthUnit]
    exact div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hexp : ((N - (j : ℤ) - 1 : ℤ) : ℝ) = θ - 1 + Real.logb 2 σ := by
    dsimp [σ]
    push_cast
    linarith [hscale]
  have htop : Real.rpow 2 (θ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hlog : Real.rpow 2 (Real.logb 2 σ) = σ :=
    Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) hσ
  calc
    (2 : ℝ) ^ (N - (j : ℤ) - 1) = Real.rpow 2 ((N - (j : ℤ) - 1 : ℤ) : ℝ) := by
      simpa using (Real.rpow_intCast 2 (N - (j : ℤ) - 1)).symm
    _ = Real.rpow 2 (θ - 1 + Real.logb 2 σ) := by rw [hexp]
    _ = Real.rpow 2 (θ - 1) * Real.rpow 2 (Real.logb 2 σ) :=
      Real.rpow_add (by norm_num) _ _
    _ ≤ 1 * σ := by rw [hlog]; exact mul_le_mul_of_nonneg_right htop hσ.le
    _ = σ := one_mul _
    _ = packet8UVLengthUnit D := rfl

/-- A plane wave at one torus transfer is the zero-coupling normalized
singleton test of the same bare source insertion. -/
theorem packet8Y_testedSingleton_eq_profileInsertion_zero
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (ω : ℤˣ) (p : ℤ × ℤ) (q : ℝ × ℝ)
    (hq : q = (packet7C3Parameters G).chart (packet7C3WardPeriodicMode L p))
    (hfree : packet7C3WardInitialDensity G 0 ω = 1) :
    packet7C3WardTestedDensity G 0 L N ω (fun k => if k = p then 1 else 0) =
      gmt20NativeProfileInsertion (packet7C3Parameters G) packet7C3UVProfile L N
        (fun w k => if w = ω ∧ k = q then (L : ℂ)^2 else 0) := by
  let P := packet7C3Parameters G
  let Jhat : ℝ × ℝ → ℂ := fun k => if k = q then (L : ℂ)^2 else 0
  let a : (ℤ × ℤ) → ℂ := fun k => if k = p then 1 else 0
  have hfourier : packet7C3WardPeriodizedFourier G L Jhat = a := by
    funext k
    by_cases hk : k = p
    · subst k
      simp [packet7C3WardPeriodizedFourier, Jhat, a, hq,
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')]
    · have hchart : P.chart (packet7C3WardPeriodicMode L k) ≠ q := by
        intro heq
        have hm : packet7C3WardPeriodicMode L k = packet7C3WardPeriodicMode L p := by
          calc
            _ = P.chartInv (P.chart (packet7C3WardPeriodicMode L k)) :=
              (P.chartInv_chart _).symm
            _ = P.chartInv q := congrArg P.chartInv heq
            _ = P.chartInv (P.chart (packet7C3WardPeriodicMode L p)) := congrArg P.chartInv hq
            _ = _ := P.chartInv_chart _
        have hc : (2 * Real.pi / L : ℝ) ≠ 0 := by positivity
        have hfst := congrArg Prod.fst hm
        have hsnd := congrArg Prod.snd hm
        simp only [packet7C3WardPeriodicMode, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hfst hsnd
        apply hk
        exact Prod.ext (by exact_mod_cast (mul_left_cancel₀ hc hfst))
          (by exact_mod_cast (mul_left_cancel₀ hc hsnd))
      simp [packet7C3WardPeriodizedFourier, Jhat, a, P, hk, hchart]
  have h := packet7C3WardTestedDensity_eq_normalizedProfileInsertion G 0 L hL N ω Jhat
  change packet7C3WardTestedDensity G 0 L N ω
    (packet7C3WardPeriodizedFourier G L Jhat) = _ at h
  rw [hfourier, hfree] at h
  have hprofile : (fun w k => if w = ω then Jhat k else 0) =
      (fun w k => if w = ω ∧ k = q then (L : ℂ)^2 else 0) := by
    funext w k
    by_cases hw : w = ω <;> by_cases hk : k = q <;> simp [Jhat, hw, hk]
  rw [hprofile] at h
  simpa [a] using h

/-- The pair of bare plane-wave insertions is the pair of singleton tests
at zero coupling calibration, while the quartic vertex stays at unit coupling. -/
theorem packet8Y_barePairInputs_eq_zeroCalibrated
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (N : ℤ) (r : ℕ)
    (ω : Fin 2 → ℤˣ) (p : Fin 2 → ℤ × ℤ)
    (hfree : ∀ i, packet7C3WardInitialDensity G 0 (ω i) = 1) :
    let P := packet7C3Parameters G
    let m := irDim (gmt20NativeUVRadius N) L
    let a i z := if z = p i then 1 else 0
    let Uraw : Fin (r + 2) → Alg m := Fin.addCases
      (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N)
      (fun i => gmt20NativeProfileInsertion P packet7C3UVProfile L N
        (packet8UVPlaneWave L (ω i) (packet8UVTransfer G L (p i))))
    let Utest : Fin (r + 2) → Alg m := Fin.addCases
      (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N)
      (fun i => packet7C3WardTestedDensity G 0 L N (ω i) (a i))
    Uraw = Utest := by
  intro P m a Uraw Utest
  funext i
  refine Fin.addCases (motive := fun j => Uraw j = Utest j) ?_ ?_ i
  · intro j
    simp [Uraw, Utest]
  · intro j
    let q := packet8UVTransfer G L (p j)
    have hq : q = P.chart (packet7C3WardPeriodicMode L (p j)) := by
      simp [q, packet8UVTransfer, packet7C3WardPeriodicMode, P, smul_eq_mul]
    have h := packet8Y_testedSingleton_eq_profileInsertion_zero G L hL N
      (ω j) (p j) q hq (hfree j)
    simp only [Uraw, Utest, Fin.addCases_right]
    change gmt20NativeProfileInsertion P packet7C3UVProfile L N
      (fun w k => if w = ω j ∧ k = packet8UVTransfer G L (p j) then (L : ℂ)^2 else 0) =
      packet7C3WardTestedDensity G 0 L N (ω j) (a j)
    simpa [q, a] using h.symm

/-- With an empty retained word, the native pair cumulant reads the pinned
smoothed scalar measure at the opposite character. -/
theorem packet8Y_nativePairCumulantCharacter
    {r d : ℕ} (T s : ℝ) [Fact (0 < T)] (hT : 0 < T) (hs : 0 < s)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin 2 → ℤˣ)
    (p : Fin 2 → ℤ × ℤ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (hv : Continuous (nativeUVTorusPotential T s hT hs))
    (hev : ∀ z, nativeUVTorusPotential T s hT hs (-z) =
      nativeUVTorusPotential T s hT hs z) :
    let χ : Fin 2 → Bool := fun i => decide (ω i = 1)
    let J : Fin 2 → ReferenceUVSquareTorus T → ℂ := fun i =>
      packet7C3WardSpatialProfile T {p i} (fun z => if z = p i then 1 else 0)
    let V : Fin (r+2) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) :=
      Fin.addCases (fun _ => referenceDensityTorusInteraction T hT (M+1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))
        (fun i => ∫ z : ReferenceUVSquareTorus T, J i z •
          referenceUV_densityOnTorus T hT (M+1) (χ i) z)
    ((r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant
        (-nativeUVC3TopBandCovariance T hT top 0 M)
        (fun i => referenceUV_externalSubstitution P (V i))) =
      if p 0 + p 1 = 0 then
        (T : ℂ)^2 * ((∫ᵛ y, referenceUV_densityPhase T (-p 1)
          (referenceUV_toSquareTorus T y) ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopSmoothed T s hT hs top M r (fun i => decide (ω i = 1))]) /
          gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) T (-p 1))
      else 0 := by
  classical
  intro χ J V
  let u : Finset (Fin (2*d)) := ∅
  have hu : u.card = 0 := by simp [u]
  let j : Fin u.card ⊕ Fin 2 := .inr 1
  let βempty : Fin u.card → Bool × Bool := fun i => Fin.elim0 (Fin.cast hu i)
  let betaDefault : Fin u.card → Bool × Bool := default
  let F (x : (Fin u.card ⊕ Fin 2) → ℝ × ℝ) :=
    referenceUV_densityPhase T (-p 0) (referenceUV_toSquareTorus T (x (.inr 0))) *
      referenceUV_densityPhase T (-p 1) (referenceUV_toSquareTorus T (x (.inr 1)))
  have hJphase (i : Fin 2) (x : ReferenceUVSquareTorus T) :
      J i x = referenceUV_densityPhase T (-p i) x := by
    simp [J, packet7C3WardSpatialProfile]
  have hJ (i : Fin 2) : Continuous (J i) := by
    exact packet7C3WardSpatialProfile_continuous T {p i} (fun z => if z = p i then 1 else 0)
  let Q := fun (β : Bool × Bool) x => P
    (referenceUV_positionFieldVector T hT (M+1) β.1 β.2 x)
  let Test := fun (β : Fin u.card → Bool × Bool)
      (x : (Fin u.card ⊕ Fin 2) → ℝ × ℝ) =>
    referenceUV_exteriorCoefficientTest u β Q
      (fun i y => J i (referenceUV_toSquareTorus T y)) x
  have hcoord : (monomialBasis d).coord u (1 : Algebra d) = 1 := by
    simpa [u] using (show (monomialBasis d).coord ∅ (1 : Algebra d) = 1 by
      rw [← monomialBasis_empty d, Module.Basis.coord_apply, Module.Basis.repr_self]
      simp)
  have hcoord0 : (monomialBasis d).coord ∅ (1 : Algebra d) = 1 := by
    simpa [u] using hcoord
  have hTest (β : Fin u.card → Bool × Bool) (x : (Fin u.card ⊕ Fin 2) → ℝ × ℝ) :
      Test β x = F x := by
    unfold Test referenceUV_exteriorCoefficientTest
    simp only [u, Finset.card_empty]
    change (∏ i, J i (referenceUV_toSquareTorus T (x (.inr i)))) *
      (monomialBasis d).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0
        (fun i => Q (β (Fin.cast hu.symm i))
          (x (.inl (Fin.cast hu.symm i))))) = _
    rw [ExteriorAlgebra.ιMulti_zero_apply, hcoord0, mul_one, Fin.prod_univ_two,
      hJphase, hJphase]
  have hF : Measurable F := by
    exact ((continuous_densityPhase T (-p 0)).measurable.comp
      ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _))).mul
      ((continuous_densityPhase T (-p 1)).measurable.comp
        ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _)))
  have hMeas : ∀ β : Fin u.card → Bool × Bool, Measurable (Test β) := by
    intro β
    rw [funext (hTest β)]
    exact hF
  have hBound : ∀ β : Fin u.card → Bool × Bool, ∃ C : ℝ, ∀ y, ‖Test β y‖ ≤ C := by
    intro β
    refine ⟨1, ?_⟩
    intro y
    rw [hTest]
    simp [F, referenceUV_densityPhase, fourier_apply]
  letI : Unique (Fin u.card → Bool × Bool) :=
    ⟨⟨betaDefault⟩, fun f => by
      funext i
      exact Fin.elim0 (Fin.cast hu i)⟩
  have hRead := nativeUVC3TopTestedCumulant_coord_eq_restoredPairings
    (r := r) (q := 2) (d := d) T hT top M
    (nativeUVTorusPotential T s hT hs) hv hev χ J hJ u j P hMeas hBound
  have hRead' : ((r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-nativeUVC3TopBandCovariance T hT top 0 M)
        (fun i => referenceUV_externalSubstitution P (V i))) =
      ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
          top 0 M χ betaDefault j] := by
    rw [Fintype.sum_unique] at hRead
    have hReadTest : ((r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ))⁻¹ *
        (monomialBasis d).coord u (gaussianCovarianceJointCumulant
          (-nativeUVC3TopBandCovariance T hT top 0 M)
          (fun i => referenceUV_externalSubstitution P (V i))) =
        ∫ᵛ y, Test betaDefault y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
            top 0 M χ betaDefault j] := by
      change _ = _
      exact hRead
    calc
      _ = ∫ᵛ y, Test betaDefault y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
            top 0 M χ betaDefault j] := hReadTest
      _ = ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
            top 0 M χ betaDefault j] := by
        apply VectorMeasure.integral_congr_ae
        exact Filter.Eventually.of_forall (hTest betaDefault)
  let j0 : Fin 0 ⊕ Fin 2 := .inr 1
  let F0 (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
    referenceUV_densityPhase T (-p 0) (referenceUV_toSquareTorus T (x (.inr 0))) *
      referenceUV_densityPhase T (-p 1) (referenceUV_toSquareTorus T (x (.inr 1)))
  have hα : (fun _ : Fin 0 => (default : Bool × Bool)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  have hReadCanon : ((r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant
        (-nativeUVC3TopBandCovariance T hT top 0 M)
        (fun i => referenceUV_externalSubstitution P (V i))) =
      ∫ᵛ y, F0 y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
          top 0 M χ Fin.elim0 j0] := by
    have hReadCanon' : ((r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ))⁻¹ *
        (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant
          (-nativeUVC3TopBandCovariance T hT top 0 M)
          (fun i => referenceUV_externalSubstitution P (V i))) =
        ∫ᵛ y, F0 y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
            top 0 M χ (fun _ : Fin 0 => (default : Bool × Bool)) j0] := by
      convert hRead' using 1
      rfl
    have hCoeffAlpha : nativeUVC3TopFullCoefficient (r := r) T hT
        (nativeUVTorusPotential T s hT hs) top 0 M χ
          (fun _ : Fin 0 => (default : Bool × Bool)) j0 =
        nativeUVC3TopFullCoefficient (r := r) T hT
          (nativeUVTorusPotential T s hT hs) top 0 M χ Fin.elim0 j0 := by
      congr 1
    rw [hCoeffAlpha] at hReadCanon'
    exact hReadCanon'
  let U := nativeUVC3TopCoefficient T s hT hs top 0 M r χ Fin.elim0 j0
  letI : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  letI : IsFiniteMeasure U.variation :=
    topCoefficient_finiteVariation (r := r) (q := 2) (f := 0)
      T hT s hs hv top 0 M χ Fin.elim0 j0
  have hRestore := nativeUVC3TopFullCoefficient_eq_restoreCoefficient
    (r := r) (q := 2) (f := 0) T hT s hs hv top 0 M χ Fin.elim0 j0
  have hChar := packet7C3WardRestoredScalar_characterPair T (p 0) (p 1) U
  have hFourier := packet7C3WardUVScalar_fourier_eq_smoothed_div T s hT hs top M r χ hv (-p 1)
  have hRestore' :
      nativeUVC3TopFullCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
        top (0 : ℤ) M χ Fin.elim0 j0 = referenceUV_restoreCoefficient T U := by
    simpa using hRestore
  rw [hRestore'] at hReadCanon
  rw [hChar, hFourier] at hReadCanon
  simpa [U, χ, F0] using hReadCanon

private def packet8Y_residueEquiv (k : ℕ) (hk : 0 < k) : Fin k × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + k * p.2
  invFun n := (⟨(n % (k : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos n (by exact_mod_cast hk : (0 : ℤ) < k)
    omega⟩, n / (k : ℤ))
  left_inv := by
    rintro ⟨i, n⟩
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    have hi : (i.val : ℤ) < k := by exact_mod_cast i.isLt
    have hi₀ : (0 : ℤ) ≤ i.val := by positivity
    apply Prod.ext
    · apply Fin.ext
      change (((i.val : ℤ) + k * n) % k).toNat = i.val
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi₀ hi]
      simp
    · change ((i.val : ℤ) + k * n) / k = n
      rw [Int.add_mul_ediv_left _ _ hk'.ne', Int.ediv_eq_zero_of_lt hi₀ hi, zero_add]
  right_inv n := by
    have hn := Int.emod_nonneg n (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
    change ((n % (k : ℤ)).toNat : ℤ) + k * (n / (k : ℤ)) = n
    rw [Int.toNat_of_nonneg hn, Int.emod_add_mul_ediv]

private theorem packet8Y_thetaCoverSum (T : ℝ) (k : ℕ) (hk : 0 < k)
    (hT : 1 ≤ (k : ℝ) * T) :
    referenceUV_theta T =
      fun u => ∑ i : Fin k, referenceUV_theta ((k : ℝ) * T) (u + T * (i.val : ℝ)) := by
  funext u
  let F : Fin k × ℤ → ℝ := fun p =>
    referenceUV_gauss0 ((u + T * (p.1.val : ℝ)) + ((k : ℝ) * T) * (p.2 : ℝ))
  have hF : Summable F := (summable_prod_of_nonneg (fun p => by
      change 0 ≤ referenceUV_gauss0 _
      unfold referenceUV_gauss0
      exact (Real.exp_pos _).le)).mpr
    ⟨fun i => referenceUV_thetaSum_summable (fun x => (referenceUV_gaussJet_le x).1)
      hT (u + T * (i.val : ℝ)), Summable.of_finite⟩
  unfold referenceUV_theta referenceUV_thetaSum
  rw [← (packet8Y_residueEquiv k hk).tsum_eq,
    ← tsum_fintype (L := .unconditional _) (fun i : Fin k => ∑' n : ℤ, F (i,n)),
    ← hF.tsum_prod]
  apply tsum_congr
  rintro ⟨i, n⟩
  simp only [packet8Y_residueEquiv, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, F]
  congr 1
  ring

private theorem packet8Y_nativePotential_continuous_even
    (T s : ℝ) [Fact (0 < T)] (hT : 0 < T) (hs : 0 < s) :
    Continuous (nativeUVTorusPotential T s hT hs) ∧
      ∀ z, nativeUVTorusPotential T s hT hs (-z) =
        nativeUVTorusPotential T s hT hs z := by
  let U := T / s
  have hU : 0 < U := div_pos hT hs
  have hcoverN : 0 < Nat.ceil (U⁻¹) + 1 := by omega
  have hcoverR : 1 ≤ ((Nat.ceil (U⁻¹) + 1 : ℕ) : ℝ) * U := by
    have hceil : U⁻¹ ≤ ((Nat.ceil (U⁻¹) + 1 : ℕ) : ℝ) := by
      exact (Nat.le_ceil _).trans (by push_cast; linarith)
    have hmul := mul_le_mul_of_nonneg_right hceil hU.le
    rw [inv_mul_cancel₀ hU.ne'] at hmul
    exact hmul
  have hθ : Continuous (referenceUV_theta U) := by
    rw [packet8Y_thetaCoverSum U (Nat.ceil (U⁻¹) + 1)
      hcoverN hcoverR]
    apply continuous_finsetSum
    intro i hi
    exact (TiltedIsing.Impl.RG.referenceUV_theta_contDiff hcoverR).continuous.comp
      (continuous_id.add continuous_const)
  have hθcircle : Continuous (TiltedIsing.Impl.RG.referenceUV_thetaCircle U) := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples U)).continuous_iff]
    exact hθ.congr (fun x =>
      (TiltedIsing.Impl.RG.referenceUV_thetaCircle_coe U x).symm)
  have hGaussian : Continuous (referenceUV_gaussianTorusPotential U) := by
    unfold referenceUV_gaussianTorusPotential
    exact Complex.continuous_ofReal.comp
      ((continuous_const.mul (hθcircle.comp continuous_fst)).mul
        (hθcircle.comp continuous_snd))
  have hCircleEven (x : AddCircle U) :
      TiltedIsing.Impl.RG.referenceUV_thetaCircle U (-x) =
        TiltedIsing.Impl.RG.referenceUV_thetaCircle U x := by
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_neg,
        TiltedIsing.Impl.RG.referenceUV_thetaCircle_coe,
        TiltedIsing.Impl.RG.referenceUV_thetaCircle_coe]
      unfold referenceUV_theta referenceUV_thetaSum
      rw [← (Equiv.neg ℤ).tsum_eq]
      apply tsum_congr
      intro n
      simp only [Equiv.neg_apply, Int.cast_neg, referenceUV_gauss0]
      ring_nf
  have hGaussianEven (z : ReferenceUVSquareTorus U) :
      referenceUV_gaussianTorusPotential U (-z) =
        referenceUV_gaussianTorusPotential U z := by
    simp [referenceUV_gaussianTorusPotential, Prod.fst_neg, Prod.snd_neg, hCircleEven]
  have hQ : Topology.IsQuotientMap (referenceUV_toSquareTorus T) := by
    change Topology.IsQuotientMap
      (fun x : ℝ × ℝ => ((x.1 : AddCircle T), (x.2 : AddCircle T)))
    have h : IsOpenQuotientMap (fun x : ℝ => (x : AddCircle T)) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    exact (h.prodMap h).isQuotientMap
  have hQneg (x : ℝ × ℝ) :
      referenceUV_toSquareTorus T (-x) = -referenceUV_toSquareTorus T x := by
    ext <;> simp [referenceUV_toSquareTorus]
  have hLift : Continuous (referencePlanar_widthPeriodicLift s T) := by
    unfold referencePlanar_widthPeriodicLift
    have hq : Continuous (referenceUV_toSquareTorus U) := by
      change Continuous (fun x : ℝ × ℝ => ((x.1 : AddCircle U), (x.2 : AddCircle U)))
      exact (AddCircle.continuous_mk' U |>.comp continuous_fst).prodMk
        (AddCircle.continuous_mk' U |>.comp continuous_snd)
    have hscale : Continuous (fun x : ℝ × ℝ => s⁻¹ • x) := by
      exact (continuous_const : Continuous (fun _ : ℝ × ℝ => s⁻¹)).smul continuous_id
    exact continuous_const.mul
      (hGaussian.comp (hq.comp hscale))
  have hcont : Continuous (nativeUVTorusPotential T s hT hs) := by
    apply hQ.continuous_iff.mpr
    rw [nativeUVTorusPotential_lift]
    exact hLift
  have hLiftEven (x : ℝ × ℝ) :
      referencePlanar_widthPeriodicLift s T (-x) =
        referencePlanar_widthPeriodicLift s T x := by
    unfold referencePlanar_widthPeriodicLift
    rw [smul_neg, show referenceUV_toSquareTorus U (-(s⁻¹ • x)) =
      -referenceUV_toSquareTorus U (s⁻¹ • x) by
        ext <;> simp [referenceUV_toSquareTorus]]
    rw [hGaussianEven]
  refine ⟨hcont, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := hQ.surjective z
  calc
    nativeUVTorusPotential T s hT hs (-z) =
        nativeUVTorusPotential T s hT hs (-(referenceUV_toSquareTorus T x)) := by rw [hx]
    _ = nativeUVTorusPotential T s hT hs (referenceUV_toSquareTorus T (-x)) := by
      rw [← hQneg x]
    _ = referencePlanar_widthPeriodicLift s T (-x) := by
      rw [← nativeUVTorusPotential_lift]
      rfl
    _ = referencePlanar_widthPeriodicLift s T x := hLiftEven x
    _ = nativeUVTorusPotential T s hT hs (referenceUV_toSquareTorus T x) := by
      rw [← nativeUVTorusPotential_lift]
      rfl
    _ = nativeUVTorusPotential T s hT hs z := congrArg _ hx

/-- A zero fractional top multiplier has zero canonical scale-zero
multiplier at every depth, including the initial shell. -/
private theorem packet8Y_topCutoff_zero_scaleZero_allDepth
    (L : ℝ) (top : NativeUVC3TopDilation) (M : ℕ) (p : ℤ × ℤ)
    (hcut : nativeUVC3TopCutoff L top M p = 0) :
    nativeUVC3ScaleCutoff L 0 p = 0 := by
  let x := momentumNorm (referenceDensityShellMomentum L p)
  let u := (top : ℝ) * (2 : ℝ)^(-(M : ℤ))
  have hchart : GMT17NativeShell.cdf (-2 * (u * x) + 3) = 0 := by
    change GMT17Native.chartProfile (u * x) = 0 at hcut
    change GMT17NativeShell.cdf (-2 * (u * x) + 3) = 0 at hcut
    exact hcut
  have hone : GMT17NativeShell.cdf (-(-2 * (u * x) + 3)) = 1 := by
    have h := GMT17NativeShell.cdf_reflect (-2 * (u * x) + 3)
    rw [hchart] at h
    linarith
  have harg : 2 ≤ u * x := by
    have h := (GMT17NativeShell.cdf_eq_one_iff (-(-2 * (u * x) + 3))).mp hone
    linarith
  have htop : (top : ℝ) ≤ 1 := top.property.2
  have hpowPos : 0 < (2 : ℝ)^(-(M : ℤ)) := by positivity
  have hpowLe : (2 : ℝ)^(-(M : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_le_one₀ (by positivity : 0 < (2 : ℝ)^M)).2
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hu : u ≤ 1 := by
    dsimp [u]
    calc
      (top : ℝ) * (2 : ℝ)^(-(M : ℤ)) ≤ 1 * (2 : ℝ)^(-(M : ℤ)) :=
        mul_le_mul_of_nonneg_right htop hpowPos.le
      _ ≤ 1 := by simpa using hpowLe
  have hx : 0 ≤ x := momentumNorm_nonneg _
  have hx2 : 2 ≤ x := by
    have hle := mul_le_mul_of_nonneg_right hu hx
    dsimp only [u] at harg hle
    linarith
  change GMT17Native.chartProfile ((2 : ℝ)^(-(0 : ℤ)) * x) = 0
  simp only [neg_zero, zpow_zero, one_mul]
  exact GMT17Native.chartProfile.eq_zero _ hx2

private theorem packet8Y_topBand_vanishesRow_allDepth
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ)
    (i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))))
    (hi : nativeUVC3TopCutoff L top M
      (referenceDensityTorusDecode L hL (M+1) i).2.val = 0) :
    nativeUVC3TopBandCovariance L hL top 0 M i j = 0 := by
  by_cases hij : i = j
  · subst j
    have hlo := packet8Y_topCutoff_zero_scaleZero_allDepth L top M _ hi
    simp [nativeUVC3TopBandCovariance, nativeUVC3TopBandMultiplier, hi, hlo]
  · exact Matrix.diagonal_apply_ne _ hij

private theorem packet8Y_topBand_vanishesCol_allDepth
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ)
    (i j : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))))
    (hj : nativeUVC3TopCutoff L top M
      (referenceDensityTorusDecode L hL (M+1) j).2.val = 0) :
    nativeUVC3TopBandCovariance L hL top 0 M i j = 0 := by
  by_cases hij : i = j
  · subst j
    exact packet8Y_topBand_vanishesRow_allDepth L hL top M i i hj
  · exact Matrix.diagonal_apply_ne _ hij

/-- An unmasked C.3 cumulant permits the top activity mask at every depth.
The strict support of the chart profile also removes the scale-zero band
when the mask is empty at depth zero. -/
theorem packet8Y_topCumulant_map_fourierMask_allDepth
    {d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (X : I → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1)))) :
    let keep i := nativeUVC3TopCutoff L top M
      (referenceDensityTorusDecode L hL (M+1) i).2.val ≠ 0
    let C := -nativeUVC3TopBandCovariance L hL top 0 M
    gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution P
        (ExteriorAlgebra.map (packet7C3FourierMask keep) (X i))) =
    gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution (P.comp (packet7C3FourierMask keep)) (X i)) := by
  intro keep C
  apply packet7C3_cumulant_map_fourierMask C P keep _ _ X
  · intro i j hi
    rw [show C i j = -(nativeUVC3TopBandCovariance L hL top 0 M i j) from rfl,
      packet8Y_topBand_vanishesRow_allDepth L hL top M i j
        (not_ne_iff.mp hi), neg_zero]
  · intro i j hj
    rw [show C i j = -(nativeUVC3TopBandCovariance L hL top 0 M i j) from rfl,
      packet8Y_topBand_vanishesCol_allDepth L hL top M i j
        (not_ne_iff.mp hj), neg_zero]

/-- The calibrated C.3 test cumulant transports through the canonical
projection with no positive-depth restriction. -/
theorem packet7C3WardTestedCumulant_eq_transported_allDepth
    {r q : ℕ} (G : AdaptedInfraredCutoffData) (g gSource : ℂ)
    (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin q → ℤˣ) (S : Fin q → Finset (ℤ × ℤ)) (a : Fin q → (ℤ × ℤ) → ℂ)
    (ha : ∀ i p, p ∉ S i → a i p = 0) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let J := ((phiGen.comp (gmt20NativeUVExternalGen m)).comp
      (packet7C3SignedFieldProjection e d)).comp (packet7C3FourierMask keep)
    let U : Fin (r+q) → Alg m :=
      Fin.addCases (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
        (fun i => packet7C3WardTestedDensity G gSource L N (ω i) (a i))
    let V : Fin (r+q) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))) :=
      Fin.addCases (fun _ => referenceDensityTorusInteraction T hT (M+1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))
        (fun i => ∫ z : ReferenceUVSquareTorus T, packet7C3WardSpatialProfile T (S i) (a i) z •
          referenceUV_densityOnTorus T hT (M+1) (decide (ω i = 1)) z)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G gSource (ω i))
    let D := -nativeUVC3TopBandCovariance T hT top 0 M
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
    E₀ (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))) =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
        E₀ (gaussianCovarianceJointCumulant D (fun i => referenceUV_externalSubstitution J (V i))) := by
  classical
  intro s P N T hT b c m E e d keep J U V A D C E₀
  let B := gmt20NativeUVBareColourMap m
  let R := ExteriorAlgebra.map (packet7C3FourierMask keep)
  let F := ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e d)
  let Q := (phiGen.comp (gmt20NativeUVExternalGen m)).comp (packet7C3SignedFieldProjection e d)
  let X i := B (U i)
  have hU (i : Fin (r+q)) : ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i) = U i := by
    refine Fin.addCases (motive := fun j =>
      ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X j) = U j) ?_ ?_ i
    · intro j
      simpa only [U, X, Fin.addCases_left] using packet7C3_restore_uvVertex G g L N
    · intro j
      simpa only [U, X, B, Fin.addCases_right] using
        packet7C3_restore_testedDensity G gSource L N (ω j) (a j)
  let p : Fin (r+q) → ℂ := Fin.addCases (fun _ => g / (P.discriminant : ℂ)) A
  have hV (i : Fin (r+q)) : F (X i) = R (p i • V i) := by
    refine Fin.addCases (motive := fun j => F (X j) = R (p j • V j)) ?_ ?_ i
    · intro j
      have h := packet7C3_bareVertex_eq_maskedTorusInteraction G L hL k hs hk top M htop g
      dsimp only at h
      rw [referenceDensityTorusInteraction_eq_smul] at h
      simpa only [U, V, X, p, Fin.addCases_left] using h
    · intro j
      have h := packet7C3WardTestedDensity_eq_transportedSpatial G L hL k hs hk top M htop
        gSource (ω j) (S j) (a j) (ha j)
      change F (B (packet7C3WardTestedDensity G gSource L N (ω j) (a j))) =
        A j • R (∫ z : ReferenceUVSquareTorus T, packet7C3WardSpatialProfile T (S j) (a j) z •
          referenceUV_densityOnTorus T hT (M+1) (decide (ω j = 1)) z) at h
      simpa only [U, V, X, p, Fin.addCases_right, map_smul] using h
  have h := packet7C3_uvJointCumulant_eq_canonicalProjection G L hL k hs hk top M htop X
  change E₀ (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (X i))))) =
    E₀ (gaussianCovarianceJointCumulant D
      (fun i => referenceUV_externalSubstitution Q (F (X i)))) at h
  simp_rw [hU, hV] at h
  rw [h, packet8Y_topCumulant_map_fourierMask_allDepth T hT top M Q (fun i => p i • V i)]
  simp only [map_smul]
  rw [← firstSourceCumulantMultilinear_gaussian D, MultilinearMap.map_smul_univ,
    firstSourceCumulantMultilinear_gaussian, map_smul, Fin.prod_univ_add]
  simp only [p, Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  change ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
    E₀ (gaussianCovarianceJointCumulant D (fun i => referenceUV_externalSubstitution J (V i))) = _
  rfl

/-- The pair-labelled transport specialization at `k = N-j-1`, including
the initial top depth. -/
theorem packet8YStep2_transportPair_allDepth
    (G : AdaptedInfraredCutoffData) (g gSource : ℂ) (L : ℝ) (hL : 0 < L)
    (N : ℤ) (j : ℕ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ) ^ (N - (j : ℤ) - 1) ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2) * L)]
    (top : NativeUVC3TopDilation)
    (htop : ∀ z, (packet7C3Parameters G).uvCutoff L N z =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2) * L) top j z)
    (ω : Fin 2 → ℤˣ) (p : Fin 2 → ℤ × ℤ) (r : ℕ) :
    let k : ℤ := N - (j : ℤ) - 1
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N' : ℤ := (j : ℤ) + k + 1
    let T := s * L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N'
    let c := packet7InitialRadius G
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (j + 1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk j)).trans E.toEmbedding
    let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top j
      (referenceDensityTorusDecode T hT (j + 1) i).2.val ≠ 0
    let J := ((phiGen.comp (gmt20NativeUVExternalGen m)).comp
      (packet7C3SignedFieldProjection e d)).comp (packet7C3FourierMask keep)
    let S i := ({p i} : Finset (ℤ × ℤ))
    let a i z := if z = p i then 1 else 0
    let U : Fin (r + 2) → Alg m := Fin.addCases
      (fun _ => gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N')
      (fun i => packet7C3WardTestedDensity G gSource L N' (ω i) (a i))
    let V : Fin (r + 2) → Algebra (Fintype.card
      (ReferenceDensityTorusFieldMode T hT (j + 1))) := Fin.addCases
      (fun _ => referenceDensityTorusInteraction T hT (j + 1) 1
        (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))
      (fun i => ∫ z : ReferenceUVSquareTorus T,
        packet7C3WardSpatialProfile T (S i) (a i) z •
          referenceUV_densityOnTorus T hT (j + 1) (decide (ω i = 1)) z)
    let A i := (s : ℂ) * (L : ℂ)^2 /
      ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G gSource (ω i))
    let D := -nativeUVC3TopBandCovariance T hT top 0 j
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N')
    let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
    E₀ (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (U i)))) =
      ((g / (P.discriminant : ℂ))^r * ∏ i, A i) •
        E₀ (gaussianCovarianceJointCumulant D (fun i => referenceUV_externalSubstitution J (V i))) := by
  let k : ℤ := N - (j : ℤ) - 1
  have hindex : (j : ℤ) + k + 1 = N := by dsimp [k]; omega
  have htop' : ∀ z, (packet7C3Parameters G).uvCutoff L ((j : ℤ) + k + 1) z =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2) * L) top j z := by
    intro z
    rw [hindex]
    exact htop z
  let S : Fin 2 → Finset (ℤ × ℤ) := fun i => {p i}
  let a : Fin 2 → (ℤ × ℤ) → ℂ := fun i z => if z = p i then 1 else 0
  have ha : ∀ i z, z ∉ S i → a i z = 0 := by
    intro i z hz
    simp only [S, Finset.mem_singleton] at hz
    simp [a, hz]
  have h := packet7C3WardTestedCumulant_eq_transported_allDepth (r := r) (q := 2)
    G g gSource L hL k hs hk top j
    htop' ω S a ha
  simpa [S, a] using h

/-- The coefficient readout follows from the bare cumulant bridge
and the zero-coupling free calibration. The latter is an unconditional
Ward normalization supplied by the free-calibration module. -/
theorem packet8UVYNativeCharacterReadout_of_step1_and_freeCalibration
    (hfree : ∀ D ω, packet7C3WardInitialDensity D 0 ω = 1) :
    ∀ D, Packet8UVYNativeCharacterReadout D := by
  intro D
  unfold Packet8UVYNativeCharacterReadout
  intro L hL N j r θ hθ₀ hθ₁ hscale a b n
  dsimp only
  let s := packet8UVLengthUnit D
  have hs : 0 < s := by
    dsimp [s, packet8UVLengthUnit]
    exact div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let T := s * L
  have hT : 0 < T := mul_pos hs hL
  haveI : Fact (0 < T) := ⟨hT⟩
  let top := packet8GaussianUVFractionalTopDilation θ hθ₀ hθ₁
  have hs' : 0 < packet7InitialRadius D / 2 := by
    unfold packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) (by norm_num)
  have hinit : packet7InitialRadius D / 2 = s := by
    change packet7InitialRadius D / 2 = packet8UVLengthUnit D
    unfold packet7InitialRadius packet8UVLengthUnit
    ring
  have hk0 := packet8Y_stepIndex_le_nativeScale D N j θ hθ₀ hθ₁ hscale
  have hk : (2 : ℝ) ^ (N - (j : ℤ) - 1) ≤ packet7InitialRadius D / 2 := by
    rw [hinit]
    exact hk0
  have htop : ∀ z, (packet7C3Parameters D).uvCutoff L N z =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2) * L) top j z := by
    intro z
    simpa [top] using packet8Y_fractionalCutoff_eq D hL N j hθ₀ hθ₁ hscale z
  obtain ⟨k0, hindex⟩ : ∃ k : ℤ, (j : ℤ) + k + 1 = N := by
    refine ⟨N - (j : ℤ) - 1, ?_⟩
    omega
  have hkK : (2 : ℝ)^k0 ≤ packet7InitialRadius D / 2 := by
    have hkEq : k0 = N - (j : ℤ) - 1 := by omega
    rw [hkEq]
    exact hk
  let N0 : ℤ := (j : ℤ) + k0 + 1
  have hN0 : N0 = N := hindex
  let ω : Fin 2 → ℤˣ := ![a, b]
  let p : Fin 2 → ℤ × ℤ := ![-n, n]
  have hfreeD (i : Fin 2) : packet7C3WardInitialDensity D 0 (ω i) = 1 := by
    fin_cases i <;> simp [ω, hfree]
  let P0 := packet7C3Parameters D
  let c0 := packet7InitialRadius D
  let m0 := irDim (gmt20NativeUVRadius N0) L
  let q0 := packet8UVTransfer D L n
  let J0 : Fin 2 → ℤˣ → ℝ × ℝ → ℂ :=
    ![packet8UVPlaneWave L a (-q0), packet8UVPlaneWave L b q0]
  let V0 := gmt20NativeUVVertex P0 packet7C3UVProfile packet7Gaussian 1 L N0
  let H0 i := gmt20NativeProfileInsertion P0 packet7C3UVProfile L N0 (J0 i)
  let restore0 := (ExteriorAlgebra.map (gmt20NativeUVExternalGen m0)).comp
    (gmt20NativeUVBareColourMap m0)
  let C0 := Matrix.diagonal (gmt20NativeUVCovariance P0 packet7C3UVProfile c0 L N0)
  have hStep1 := packet8UVTwoDensity_iteratedDeriv_eq_bareGaussianCumulant
    D L hL N0 r a b n
  have hSingle (i : Fin 2) :
      H0 i = packet7C3WardTestedDensity D 0 L N0 (ω i)
        (fun z => if z = p i then 1 else 0) := by
    fin_cases i
    · have hq : packet8UVTransfer D L (-n) =
          (packet7C3Parameters D).chart (packet7C3WardPeriodicMode L (-n)) := by
        simp [packet8UVTransfer, packet7C3WardPeriodicMode]
      have hh := packet8Y_testedSingleton_eq_profileInsertion_zero D L hL N0
        (ω 0) (-n) (packet8UVTransfer D L (-n)) hq (hfreeD 0)
      have hneg : packet8UVTransfer D L (-n) = -q0 := by
        ext <;> simp [packet8UVTransfer, q0, packet7C3WardPeriodicMode,
          GMT20Parameters.chart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      have hfun : packet8UVPlaneWave L a (-q0) =
          (fun w k => if w = a ∧ k = packet8UVTransfer D L (-n) then (L : ℂ)^2 else 0) := by
        funext w k
        simp [packet8UVPlaneWave, hneg]
      change gmt20NativeProfileInsertion P0 packet7C3UVProfile L N0
          (packet8UVPlaneWave L a (-q0)) =
        packet7C3WardTestedDensity D 0 L N0 a (fun z => if z = -n then 1 else 0)
      rw [hfun]
      exact hh.symm
    · have hq : packet8UVTransfer D L n =
          (packet7C3Parameters D).chart (packet7C3WardPeriodicMode L n) := by
        simp [packet8UVTransfer, packet7C3WardPeriodicMode]
      have hh := packet8Y_testedSingleton_eq_profileInsertion_zero D L hL N0
        (ω 1) n (packet8UVTransfer D L n) hq (hfreeD 1)
      have hfun : packet8UVPlaneWave L b q0 =
          (fun w k => if w = b ∧ k = packet8UVTransfer D L n then (L : ℂ)^2 else 0) := by
        funext w k
        rfl
      change gmt20NativeProfileInsertion P0 packet7C3UVProfile L N0
          (packet8UVPlaneWave L b q0) =
        packet7C3WardTestedDensity D 0 L N0 b (fun z => if z = n then 1 else 0)
      rw [hfun]
      exact hh.symm
  let U0 : Fin (r + 2) → Alg m0 := Fin.addCases
    (fun _ => V0) (fun i => packet7C3WardTestedDensity D 0 L N0 (ω i)
      (fun z => if z = p i then 1 else 0))
  have hRestore : ∀ i : Fin (r + 2),
      restore0 (Fin.addCases (fun _ : Fin r => V0) H0 i) = U0 i := by
    intro i
    refine Fin.addCases (motive := fun k =>
      restore0 (Fin.addCases (fun _ : Fin r => V0) H0 k) = U0 k) ?_ ?_ i
    · intro k
      simpa [restore0, m0, P0, c0, V0, U0] using
        (packet7C3_restore_uvVertex D 1 L N0)
    · intro k
      simp only [Fin.addCases_right, U0]
      rw [hSingle k]
      simpa [restore0, m0, U0] using
        (packet7C3_restore_testedDensity D 0 L N0 (ω k)
          (fun z => if z = p k then 1 else 0))
  have hStep1' :
      (r.factorial : ℂ)⁻¹ * iteratedDeriv r
          (fun u : ℂ => packet8UVTwoDensity D u L N0 a b n) 0 =
        ((L : ℂ)^2)⁻¹ * (r.factorial : ℂ)⁻¹ *
          scalarPart (gmt20NativeRestrictModes (gmt20NativeUVRadius N0) c0 L
            (phiEmbed (gaussianCovarianceJointCumulant C0
              (fun i => splitAlg (substitute (U0 i)))))) := by
    simpa [P0, c0, m0, q0, J0, V0, H0, restore0, C0, U0, hRestore] using hStep1
  let T0 := (packet7InitialRadius D / 2) * L
  have hT0 : T0 = T := by simp [T0, T, hinit]
  have hT0pos : 0 < T0 := hT0 ▸ hT
  haveI : Fact (0 < T0) := ⟨hT0pos⟩
  let b0 := gmt20NativeUVRadius N0
  let c1 := packet7InitialRadius D
  let m1 := irDim b0 L
  let E0 := referenceDensityTorusFieldModeEquiv T0 hT0pos (j + 1)
  let e0 := ((irEquiv b0 L).symm.toEmbedding.trans
    (packet7C3_uvMode_topEmbedding (packet7InitialRadius D / 2) L hs' hL k0 hkK j)).trans
      E0.toEmbedding
  let d0 : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 * P0.sqrtDisc) : ℂ)⁻¹
  let keep0 i := nativeUVC3TopCutoff T0 top j
    (referenceDensityTorusDecode T0 hT0pos (j + 1) i).2.val ≠ 0
  let J1 := ((phiGen.comp (gmt20NativeUVExternalGen m1)).comp
    (packet7C3SignedFieldProjection e0 d0)).comp (packet7C3FourierMask keep0)
  let S1 (i : Fin 2) := ({p i} : Finset (ℤ × ℤ))
  let a1 (i : Fin 2) (z : ℤ × ℤ) : ℂ := if z = p i then 1 else 0
  let V1 : Fin (r + 2) → Algebra
      (Fintype.card (ReferenceDensityTorusFieldMode T0 hT0pos (j + 1))) := Fin.addCases
    (fun _ => referenceDensityTorusInteraction T0 hT0pos (j + 1) 1
      (referenceUV_potentialFourier T0 (nativeUVTorusPotential T0
        (packet7InitialRadius D / 2) hT0pos hs')))
    (fun i => ∫ z : ReferenceUVSquareTorus T0,
      packet7C3WardSpatialProfile T0 (S1 i) (a1 i) z •
        referenceUV_densityOnTorus T0 hT0pos (j + 1) (decide (ω i = 1)) z)
  let A1 i := ((packet7InitialRadius D / 2 : ℂ) * (L : ℂ)^2) /
    ((P0.sqrtDisc : ℂ) * (T0 : ℂ)^2 * packet7C3WardInitialDensity D 0 (ω i))
  let D1 := -nativeUVC3TopBandCovariance T0 hT0pos top 0 j
  let C1 := Matrix.diagonal
    (gmt20NativeUVCovariance P0 packet7C3UVProfile c1 L N0)
  let R1 := (gmt20NativeRestrictModes b0 c1 L).comp phiEmbed
  have htop0 : ∀ z, (packet7C3Parameters D).uvCutoff L ((j : ℤ) + k0 + 1) z =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2) * L) top j z := by
    intro z
    rw [hindex]
    exact htop z
  have ha1 : ∀ i z, z ∉ S1 i → a1 i z = 0 := by
    intro i z hz
    simp only [S1, Finset.mem_singleton] at hz
    simp [a1, hz]
  have hTransport := packet7C3WardTestedCumulant_eq_transported_allDepth
    (r := r) (q := 2) D 1 0 L hL k0 hs' hkK top j htop0 ω S1 a1 ha1
  have hChar := packet8Y_nativePairCumulantCharacter
    (r := r) (d := m1) T0 (packet7InitialRadius D / 2) hT0pos hs'
    top j ω p J1
    (packet8Y_nativePotential_continuous_even T0 (packet7InitialRadius D / 2)
      hT0pos hs').1
    (packet8Y_nativePotential_continuous_even T0 (packet7InitialRadius D / 2)
      hT0pos hs').2
  have hChar' : ((r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ))⁻¹ *
      (monomialBasis m1).coord ∅
        (gaussianCovarianceJointCumulant D1
          (fun i => referenceUV_externalSubstitution J1 (V1 i))) =
      (T0 : ℂ)^2 *
        ((∫ᵛ y, referenceUV_densityPhase T0 (-n)
          (referenceUV_toSquareTorus T0 y)
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopSmoothed T0 (packet7InitialRadius D / 2) hT0pos hs'
              top j r (fun i => decide (ω i = 1))]) /
          gmt20NativeUVTransfer
            (gmt20NativeUVWidthGaussian (packet7InitialRadius D / 2) hs') T0 (-n)) := by
    simpa [S1, a1, V1, D1, J1, ω, p] using hChar
  have hTrans' : R1 (gaussianCovarianceJointCumulant C1
      (fun i => splitAlg (substitute (U0 i)))) =
      (((1 / (P0.discriminant : ℂ)) ^ r * ∏ i, A1 i) •
        R1 (gaussianCovarianceJointCumulant D1
          (fun i => referenceUV_externalSubstitution J1 (V1 i)))) := by
    simpa [N0, b0, c1, m1, E0, e0, d0, keep0, J1, S1, a1, U0, V1,
      A1, D1, C1, R1, P0, T0, hT0, Complex.ofReal_div] using hTransport
  have hRestrict (X : Grassmann.Algebra (irDim b0 L)) :
      scalarPart (gmt20NativeRestrictModes b0 c1 L (phiEmbed X)) =
        (monomialBasis (irDim b0 L)).coord ∅ X := by
    rw [gmt20NativeRestrictModes_scalarPart, scalarPart_phiEmbed,
      TiltedIsing.Impl.Reference.SiteCluster.algebraMapInv_eq_coord_empty]
  have hRestrict0 (X : Grassmann.Algebra (irDim (gmt20NativeUVRadius N0) L)) :
      scalarPart (gmt20NativeRestrictModes (gmt20NativeUVRadius N0) c0 L
        (phiEmbed X)) = (monomialBasis m0).coord ∅ X := by
    rw [gmt20NativeRestrictModes_scalarPart, scalarPart_phiEmbed,
      TiltedIsing.Impl.Reference.SiteCluster.algebraMapInv_eq_coord_empty]
  have hScalarTransport := congrArg scalarPart hTrans'
  simp only [map_smul] at hScalarTransport
  have hCoeffFactor :
      packet8UVYcoeff D r L N0 a b n =
        (packet7Gaussian.fourier
          (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ))) *
          (((L : ℂ)^2)⁻¹ * (r.factorial : ℂ)⁻¹ *
            scalarPart (gmt20NativeRestrictModes (gmt20NativeUVRadius N0) c0 L
              (phiEmbed (gaussianCovarianceJointCumulant C0
                (fun i => splitAlg (substitute (U0 i))))))) := by
    unfold packet8UVYcoeff packet8UVYhat
    rw [iteratedDeriv_const_mul_field]
    calc
      _ = packet7Gaussian.fourier
          (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ)) *
          ((r.factorial : ℂ)⁻¹ * iteratedDeriv r
            (fun u : ℂ => packet8UVTwoDensity D u L N0 a b n) 0) := by ring
      _ = _ := by rw [hStep1']
  have hFourierTransfer := packet8YStep3_gaussianWidthTransfer D hL n
  have hGne : gmt20NativeUVTransfer
      (gmt20NativeUVWidthGaussian (packet7InitialRadius D / 2) hs') T0 (-n) ≠ 0 := by
    have h := gmt20NativeUVWidthGaussian_transfer_eq_torus P0
      (packet7InitialRadius D / 2) L hs' hL (-n)
    rw [referencePlanar_widthTorusPotential_fourier L
      (packet7InitialRadius D / 2) hL hs'] at h
    rw [gaussianWeight_eq_exp] at h
    rw [h]
    exact_mod_cast Real.exp_ne_zero _
  have hFactorReal : packet8UVPhysicalOrderFactor D r 2 =
      (packet8UVDiscriminant D ^ (r + 1))⁻¹ := by
    unfold packet8UVPhysicalOrderFactor
    change Real.rpow (packet8UVDiscriminant D) (-(r : ℝ) - (2 : ℝ) / 2) = _
    have hexp : -(r : ℝ) - (2 : ℝ) / 2 = -((r + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp]
    calc
      Real.rpow (packet8UVDiscriminant D) (-((r + 1 : ℕ) : ℝ)) =
          (Real.rpow (packet8UVDiscriminant D) ((r + 1 : ℕ) : ℝ))⁻¹ :=
        Real.rpow_neg (le_of_lt (packet8UVDiscriminant_pos D)) _
      _ = _ := by
        apply congrArg Inv.inv
        exact Real.rpow_natCast (packet8UVDiscriminant D) (r + 1)
  have hFinalScale :
      (1 / (P0.discriminant : ℂ)) ^ r *
        ((packet7InitialRadius D / 2 : ℂ) * (L : ℂ)^2 /
          ((P0.sqrtDisc : ℂ) * (T0 : ℂ)^2)) ^ 2 *
        ((T0 : ℂ)^2 / (L : ℂ)^2) =
          (packet8UVPhysicalOrderFactor D r 2 : ℂ) := by
    rw [hFactorReal]
    have hΔ : packet8UVDiscriminant D = P0.discriminant := by
      unfold packet8UVDiscriminant
      exact (packet7C3_discriminant_eq D).symm
    have hinitC : (packet7InitialRadius D / 2 : ℂ) = (s : ℂ) := by
      exact_mod_cast hinit
    rw [hΔ, hT0, hinitC]
    simp only [T]
    have hsl : s * L ≠ 0 := mul_ne_zero hs.ne' hL.ne'
    have hsqrt : (P0.sqrtDisc : ℂ)^2 = (P0.discriminant : ℂ) := by
      rw [← Complex.ofReal_pow, P0.sqrtDisc_sq]
    have hΔC : (P0.discriminant : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr P0.discriminant_pos.ne'
    field_simp [Complex.ofReal_ne_zero.mpr P0.discriminant_pos.ne',
      Complex.ofReal_ne_zero.mpr P0.sqrtDisc_pos.ne',
      Complex.ofReal_ne_zero.mpr hs'.ne', Complex.ofReal_ne_zero.mpr hL.ne',
      Complex.ofReal_ne_zero.mpr hT.ne', Complex.ofReal_ne_zero.mpr hsl]
    rw [hsqrt]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_pow]
    field_simp [Complex.ofReal_ne_zero.mpr P0.discriminant_pos.ne',
      Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hL.ne',
      Complex.ofReal_ne_zero.mpr hsl]
    <;> simp [Complex.ofReal_pow, Complex.ofReal_inv, inv_pow,
      mul_assoc, mul_left_comm, mul_comm, hΔC, hs.ne', hL.ne']
    <;> field_simp [hΔC]
    <;> ring
  have hScalarTransportCoord := hScalarTransport
  simp only [R1, AlgHom.comp_apply] at hScalarTransportCoord
  simp only [hRestrict] at hScalarTransportCoord
  have hCore := hCoeffFactor
  rw [hRestrict0] at hCore
  have hScalarTransportCoord' :
      (monomialBasis m0).coord ∅
        (gaussianCovarianceJointCumulant C0
          (fun i => splitAlg (substitute (U0 i)))) =
        ((1 / (P0.discriminant : ℂ)) ^ r * ∏ i, A1 i) *
          (monomialBasis m1).coord ∅
            (gaussianCovarianceJointCumulant D1
              (fun i => referenceUV_externalSubstitution J1 (V1 i))) := by
    simpa [C0, C1, U0, m0, m1] using hScalarTransportCoord
  rw [hScalarTransportCoord'] at hCore
  have hCoreReassoc : packet8UVYcoeff D r L N0 a b n =
      (packet7Gaussian.fourier
        (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ))) *
        (((L : ℂ)^2)⁻¹ * ((1 / (P0.discriminant : ℂ)) ^ r * ∏ i, A1 i) *
          ((r.factorial : ℂ)⁻¹ *
            (monomialBasis m1).coord ∅
              (gaussianCovarianceJointCumulant D1
                (fun i => referenceUV_externalSubstitution J1 (V1 i))))) := by
    calc
      _ = _ := hCore
      _ = _ := by ring
  clear hCore
  have hCore := hCoreReassoc
  have hPairScale : (r.factorial : ℂ)⁻¹ *
      (monomialBasis m1).coord ∅
        (gaussianCovarianceJointCumulant D1
          (fun i => referenceUV_externalSubstitution J1 (V1 i))) =
      ((2 : ℕ).factorial : ℂ) * (T0 : ℂ)^2 *
        ((∫ᵛ y, referenceUV_densityPhase T0 (-n)
          (referenceUV_toSquareTorus T0 y)
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopSmoothed T0 (packet7InitialRadius D / 2) hT0pos hs'
              top j r (fun i => decide (ω i = 1))]) /
          gmt20NativeUVTransfer
            (gmt20NativeUVWidthGaussian (packet7InitialRadius D / 2) hs') T0 (-n)) := by
    let F : ℂ := (r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ)
    have hFne : F ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h := congrArg (fun z : ℂ => F * z) hChar'
    rw [← mul_assoc, mul_inv_cancel₀ hFne, one_mul] at h
    rw [h]
    field_simp [F, hGne,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2)]
    <;> ring
  have hGFourier :
      packet7Gaussian.fourier
          (2 * Real.pi / L * (n.1 : ℝ), 2 * Real.pi / L * (n.2 : ℝ)) =
        gmt20NativeUVTransfer
          (gmt20NativeUVWidthGaussian (packet7InitialRadius D / 2) hs') T0 (-n) := by
    simpa [hinit, T0, T] using hFourierTransfer
  let I0 := ∫ᵛ y, referenceUV_densityPhase T0 (-n)
    (referenceUV_toSquareTorus T0 y)
    ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopSmoothed T0 (packet7InitialRadius D / 2) hT0pos hs'
        top j r (fun i => decide (ω i = 1))]
  let G0 := gmt20NativeUVTransfer
    (gmt20NativeUVWidthGaussian (packet7InitialRadius D / 2) hs') T0 (-n)
  let B0 := (1 / (P0.discriminant : ℂ)) ^ r * ∏ i, A1 i
  have hCancel : G0 * (((L : ℂ)^2)⁻¹ * B0 *
      (((2 : ℕ).factorial : ℂ) * (T0 : ℂ)^2 * (I0 / G0))) =
      (B0 * ((L : ℂ)^2)⁻¹ * ((2 : ℕ).factorial : ℂ) * (T0 : ℂ)^2) * I0 := by
    field_simp [G0, hGne]
    <;> ring
  have hGoalInt := hCore
  rw [hPairScale, hGFourier] at hGoalInt
  rw [hCancel] at hGoalInt
  have hScaleEq :
      ((1 / (P0.discriminant : ℂ)) ^ r * ∏ i : Fin 2, A1 i) *
          ((L : ℂ)^2)⁻¹ * ((2 : ℕ).factorial : ℂ) * (T0 : ℂ)^2 =
        2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ) := by
    have hA (i : Fin 2) : A1 i =
        ((packet7InitialRadius D / 2 : ℂ) * (L : ℂ)^2 /
          ((P0.sqrtDisc : ℂ) * (T0 : ℂ)^2)) := by
      simp [A1, hfreeD i]
    rw [Fin.prod_univ_two, hA 0, hA 1]
    have hfact : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
    rw [hfact]
    calc
      _ = 2 * ((1 / (P0.discriminant : ℂ)) ^ r *
          ((packet7InitialRadius D / 2 : ℂ) * (L : ℂ)^2 /
            ((P0.sqrtDisc : ℂ) * (T0 : ℂ)^2)) ^ 2 *
            ((T0 : ℂ)^2 / (L : ℂ)^2)) := by ring
      _ = _ := by rw [hFinalScale]
  have hI0 : I0 =
      (∫ᵛ y, referenceUV_densityPhase T (-n)
        (referenceUV_toSquareTorus T y)
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopSmoothed T s hT hs top j r
            ![decide (a = 1), decide (b = 1)]]) := by
    let χ₀ : Fin 2 → Bool := fun i => decide (ω i = 1)
    let χ₁ : Fin 2 → Bool := ![decide (a = 1), decide (b = 1)]
    let X := {u : ℝ // 0 < u} × {w : ℝ // 0 < w}
    let readout : X → (Fin 2 → Bool) → ℂ := fun x χ =>
      letI : Fact (0 < x.1.val) := ⟨x.1.property⟩
      ∫ᵛ y, referenceUV_densityPhase x.1.val (-n)
        (referenceUV_toSquareTorus x.1.val y)
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopSmoothed x.1.val x.2.val x.1.property x.2.property top j r χ]
    let x₀ : X := (⟨T0, hT0pos⟩, ⟨packet7InitialRadius D / 2, hs'⟩)
    let x₁ : X := (⟨T, hT⟩, ⟨s, hs⟩)
    have hx : x₀ = x₁ := by
      apply Prod.ext
      · apply Subtype.ext
        exact hT0
      · apply Subtype.ext
        exact hinit
    have hχ : χ₀ = χ₁ := by
      funext i
      fin_cases i <;> rfl
    calc
      I0 = readout x₀ χ₀ := rfl
      _ = readout x₁ χ₀ := congrArg (fun x => readout x χ₀) hx
      _ = readout x₁ χ₁ := by rw [hχ]
      _ = _ := rfl
  calc
    packet8UVYcoeff D r L N a b n = packet8UVYcoeff D r L N0 a b n := by
      rw [← hN0]
    _ = _ := hGoalInt
    _ = 2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ) *
        (∫ᵛ y, referenceUV_densityPhase T (-n)
          (referenceUV_toSquareTorus T y)
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopSmoothed T s hT hs top j r
              ![decide (a = 1), decide (b = 1)]]) := by
      rw [hScaleEq, hI0]

example (hfree : ∀ D ω, packet7C3WardInitialDensity D 0 ω = 1) :
    ∀ D, Packet8UVYNativeCharacterReadout D :=
  packet8UVYNativeCharacterReadout_of_step1_and_freeCalibration hfree

end TiltedIsing.Impl.RG.Weak51

end
