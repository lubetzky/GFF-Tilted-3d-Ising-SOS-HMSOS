-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalGaussianScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal
import all TiltedIsing.Impl.RG.CommonSignedTreePhysicalGaussianScalar
public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import all TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedScalar
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumRemainder
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceScalar
import Mathlib.Tactic

/-! # Complex vacuum remainder on the native half-scale history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51 Grassmann

/-- Deleting the two ordered modes subtracts the plateau logarithm twice
at each regular absorption. The residual retains its complex value at
each selected mode. The smooth product has the exact cumulative inverse
square required by the native retained Jacobian. -/
theorem physicalT3_nativeKinetic_unselectedExp_of_fullReadout
    {ι : Type*} [Fintype ι] [DecidableEq ι] (selected : Fin 2 → ι)
    (hSelected : Function.Injective selected) (J : ℕ) (z : ℕ → ℂ) (f : ℕ → ι → ℂ)
    (hRatio : ∀ j < J, 1 + z (j + 1) ≠ 0) :
    let residual := ∑ j ∈ Finset.range J, ∑ w : Fin 2,
      (f j (selected w) - Complex.log (1 + z (j + 1)))
    let full := ∑ j ∈ Finset.range J, ∑ i, f j i
    let kept := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.univ \ Finset.univ.image selected, f j i
    Complex.exp kept = ((criticalComplexCumulativeNormalization z J) ^ 2)⁻¹ *
      Complex.exp (full - residual) := by
  intro residual full kept
  let smooth j := Complex.log (1 + z (j + 1))
  have hSplit (j : ℕ) :
      (∑ i ∈ Finset.univ \ Finset.univ.image selected, f j i) =
        (∑ i, f j i) - ∑ w : Fin 2, f j (selected w) := by
    have h := Finset.sum_sdiff (f := f j) (Finset.subset_univ (Finset.univ.image selected))
    rw [Finset.sum_image (fun x _ y _ hxy => hSelected hxy)] at h
    exact eq_sub_of_add_eq h
  have hKept : kept = (full - residual) - 2 * (∑ j ∈ Finset.range J, smooth j) := by
    dsimp only [kept, full, residual, smooth]
    simp only [hSplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    ring
  have hProd (k : ℕ) : (∏ j ∈ Finset.range k, (1 + z (j + 1))) =
      criticalComplexCumulativeNormalization z k := by
    induction k with
    | zero => simp [criticalComplexCumulativeNormalization]
    | succ k ih => rw [Finset.prod_range_succ, ih, criticalComplexCumulativeNormalization]
  have hExp : Complex.exp (∑ j ∈ Finset.range J, smooth j) =
      criticalComplexCumulativeNormalization z J := by
    rw [Complex.exp_sum, ← hProd]
    exact Finset.prod_congr rfl fun j hj => Complex.exp_log (hRatio j (Finset.mem_range.mp hj))
  rw [hKept, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, two_mul, Complex.exp_add,
    hExp, pow_two, mul_comm]

/-- The source-order-zero increments telescope on the actual
unnormalized native regular moments. An exponential UV augmentation
and the multiplicative shell identities give nonvanishing at every
intermediate scale. -/
theorem physicalT3_nativeRegularVacuum_of_incrementIdentities
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (J : ℕ) (uv : ℂ) (torus : ℕ → ℂ)
    (hUV : grassmannScalarPart G.modes UV = Complex.exp uv)
    (hStep : ∀ j < J,
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV (j+1)) =
        grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) * Complex.exp (torus j)) :
    ∀ j ≤ J, grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) =
        Complex.exp (uv + ∑ k ∈ Finset.range j, torus k) ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) ≠ 0 := by
  have hVac j (hj : j ≤ J) :
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) =
        Complex.exp (uv + ∑ k ∈ Finset.range j, torus k) := by
    induction j with
    | zero => simpa only [physicalT3RegularMoment, Finset.range_zero, Finset.sum_empty, add_zero] using hUV
    | succ j ih =>
        rw [hStep j (Nat.lt_of_succ_le hj), ih (Nat.le_of_succ_le hj),
          Finset.sum_range_succ, ← add_assoc]
        exact (Complex.exp_add _ _).symm
  refine fun j hj => ⟨hVac j hj, ?_⟩
  rw [hVac j hj]
  exact Complex.exp_ne_zero _

/-- Normalize the actual stopped polynomial by its augmentation.
The signed unnormalized formula and the exponential vacuum identities
fix the Fourier phase and complex remainder jointly. The regular
normalization and retained Jacobian appear with their original powers. -/
theorem physicalT3_nativeSignedVacuumFactor_of_incrementIdentities
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (J : ℕ) (selected : Fin 2 → Fin G.modes)
    (uv kinetic terminal Δ Dt Z₀ : ℂ) (torus : ℕ → ℂ)
    (hUV : grassmannScalarPart G.modes UV = Complex.exp uv)
    (hStep : ∀ j < J,
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV (j+1)) =
        grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) * Complex.exp (torus j)) :
    let W := physicalT3NativeStoppedPolynomial G A u J selected UV
    let aug := grassmannScalarPart 2 W
    let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
    let phase := (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹
    let rem := uv + (∑ j ∈ Finset.range J, torus j) + kinetic + terminal - (rgTorusVolume T : ℂ) * Δ
    aug = grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J) * Complex.exp terminal →
    Z₀ = phase * (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * Dt * Complex.exp kinetic * berezin 2 W →
    aug ≠ 0 ∧ Z₀ = phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
      (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * Dt * Complex.exp rem * berezin 2 (aug⁻¹ • W) := by
  intro W aug Z phase rem hTerminal hRaw
  have hReg := (physicalT3_nativeRegularVacuum_of_incrementIdentities G A u UV J uv torus
    hUV hStep J le_rfl).1
  let v := uv + ∑ j ∈ Finset.range J, torus j
  have hAug : aug = Complex.exp (v + terminal) := by
    rw [hTerminal, hReg]
    exact (Complex.exp_add v terminal).symm
  have hNz : aug ≠ 0 := by
    rw [hAug]
    exact Complex.exp_ne_zero _
  have hBerezin : berezin 2 W = aug * berezin 2 (aug⁻¹ • W) := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNz, one_mul]
  have hScalar : Complex.exp kinetic * aug =
      Complex.exp ((rgTorusVolume T : ℂ) * Δ) * Complex.exp rem := by
    rw [hAug, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [v, rem]
    ring
  refine ⟨hNz, ?_⟩
  rw [hRaw, hBerezin]
  calc
    _ = phase * (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * Dt *
        (Complex.exp kinetic * aug) * berezin 2 (aug⁻¹ • W) := by ring
    _ = _ := by rw [hScalar]; ring

/-- The regular native vacuum increment and the omitted planar tail
are summed on the native half-scale chart (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The shell comparison and density estimates are inputs to the scalar
summation. The bulk logarithm can include the UV and kinetic terms
on the same matched member. -/
theorem physicalT3_nativeVacuumRemainder_le_of_shellBounds
    (H hi c Cuv Ckin Cterm : ℝ) (hH : 0 < H) (hhi : 0 ≤ hi) (hc : 0 < c)
    (hCuv : 0 ≤ Cuv) (hCkin : 0 ≤ Ckin) (hCterm : 0 ≤ Cterm) :
    ∃ Cr > 0, ∀ (A : AdaptedInfraredCutoffData) (T : RGTorusShape)
      (J : ℕ) (δ : ℝ), rgTorusShapeNorm T ≤ H → 0 ≤ δ →
      let s := infraredScale (physicalNativeShellChart A).shell
      let n := (T.scale : ℝ)
      let V := rgTorusVolume T
      n * s J ≤ hi →
      ∀ (torus bulk : ℕ → ℂ) (uv Δuv kinetic Δkin terminal : ℂ),
        Summable (fun j => ‖bulk j‖) →
        (∀ j < J, ‖torus j - (V : ℂ) * bulk j‖ ≤
          V * (δ * (s j)^2 * Real.exp (-c * Real.sqrt (n * s j)))) →
        (∀ j, ‖bulk j‖ ≤ δ * (s j)^2) →
        ‖uv - (V : ℂ) * Δuv‖ ≤ Cuv * δ →
        ‖kinetic - (V : ℂ) * Δkin‖ ≤ Ckin * δ →
        ‖terminal‖ ≤ Cterm * δ →
        let Δ := Δuv + (∑' j, bulk j) + Δkin
        let rem := uv + (∑ j ∈ Finset.range J, torus j) + kinetic + terminal - (V : ℂ) * Δ
        ‖rem‖ ≤ Cr * δ := by
  obtain ⟨Cv, hCv, hVac⟩ := witnessLastMode_vacuumRemainder_le_of_shellBounds
    (H^2 / 2) hi c (by positivity) hhi hc
  refine ⟨Cuv + Cv + Ckin + Cterm, by positivity, ?_⟩
  intro A T J δ hshape hδ s n V hstop torus bulk uv Δuv kinetic Δkin terminal
    hSum hShell hBulk hUV hKin hTerm Δ rem
  let D := physicalNativeShellChart A
  have hn : 0 < n := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.pos
  have hs j : s j = D.shell.dStar.val * dyadicScale j :=
    infraredScale_eq_mul_dyadicScale D.shell j
  have hReg := hVac n (V : ℝ) D.shell.dStar.val δ hn (Nat.cast_nonneg _)
    (rgTorusVolume_le_of_shape T H hH hshape) D.shell.dStar.property hδ
    J ((hs J) ▸ hstop) torus bulk hSum
    (fun j hj => by simpa only [← hs j, Complex.ofReal_natCast] using hShell j hj)
    (fun j => by simpa only [← hs j] using hBulk j)
  have hReg' : ‖(∑ j ∈ Finset.range J, torus j) - (V : ℂ) * (∑' j, bulk j)‖ ≤ Cv * δ := by
    simpa only [Complex.ofReal_natCast] using hReg
  let v := (∑ j ∈ Finset.range J, torus j) - (V : ℂ) * (∑' j, bulk j)
  let u := uv - (V : ℂ) * Δuv
  let k := kinetic - (V : ℂ) * Δkin
  have he : rem = u + v + k + terminal := by
    dsimp only [rem, Δ, u, v, k]
    ring
  rw [he]
  calc
    _ ≤ ‖u + v + k‖ + ‖terminal‖ := norm_add_le _ _
    _ ≤ (‖u + v‖ + ‖k‖) + ‖terminal‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖u‖ + ‖v‖) + ‖k‖) + ‖terminal‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := (add_le_add (add_le_add (add_le_add hUV hReg') hKin) hTerm).trans_eq (by ring)

/-- The native kinetic determinant on the regular modes is the
exponential of the specified small-disc logs. Each log splits into the
smooth cutoff part and a curvature residual with both small factors
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The regular inputs have nonzero linear dispersion. -/
theorem physicalT3_nativeKineticFactor_eq_exp_of_regular
    (A : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ)
    (M : Finset (Fin 2 × (ℝ × ℝ))) (hz : ‖z‖ ≤ 1 / 4) :
    let L (m : Fin 2 × (ℝ × ℝ)) := linearDispersion A.shell m.1 m.2
    let u (m : Fin 2 × (ℝ × ℝ)) := z * (nativeAdaptedInfraredCutoff A j m.2 : ℂ)
    let r (m : Fin 2 × (ℝ × ℝ)) := (localDispersion A.shell m.1 m.2 - L m) / Z / L m
    (∀ m ∈ M, L m ≠ 0 ∧ ‖r m‖ ≤ 1 / 2) →
    let f m := Complex.log (1 + u m / (1 + r m))
    physicalKineticGaussianFactor A j z Z M = Complex.exp (∑ m ∈ M, f m) ∧
    ∀ m ∈ M, ‖f m - Complex.log (1 + u m)‖ ≤ 4 * ‖u m‖ * ‖r m‖ := by
  intro L u r hRegular f
  have hu (m : Fin 2 × (ℝ × ℝ)) : ‖u m‖ ≤ 1 / 4 := by
    have hcut : 0 ≤ nativeAdaptedInfraredCutoff A j m.2 ∧ nativeAdaptedInfraredCutoff A j m.2 ≤ 1 :=
      infraredCutoff_value_bounds (physicalNativeShellChart A).shell
        (A.A ((infraredScale A.shell j)⁻¹ • m.2))
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcut.1]
    exact (mul_le_of_le_one_right (norm_nonneg z) hcut.2).trans hz
  refine ⟨?_, fun m hm => witnessLastMode_quadraticLogResidual_le _ _ (hu m) (hRegular m hm).2⟩
  rw [Complex.exp_sum]
  unfold physicalKineticGaussianFactor
  apply Finset.prod_congr rfl
  intro m hm
  obtain ⟨hL, hr⟩ := hRegular m hm
  have hLow : (1 / 2 : ℝ) ≤ ‖1 + r m‖ := by linarith [norm_one_add_ge (x := r m)]
  have hPos : 0 < ‖1 + r m‖ := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hLow
  have hR : 1 + r m ≠ 0 := norm_pos_iff.mp hPos
  have hSmall : ‖u m / (1 + r m)‖ ≤ 1 / 2 := by
    rw [norm_div]
    calc
      _ ≤ (1 / 4 : ℝ) / (1 / 2 : ℝ) :=
        div_le_div₀ (by norm_num) (hu m) (by norm_num) hLow
      _ = _ := by norm_num
  have hUnit : 1 + u m / (1 + r m) ≠ 0 := by
    apply norm_pos_iff.mp
    linarith [norm_one_add_ge (x := u m / (1 + r m))]
  rw [show f m = Complex.log (1 + u m / (1 + r m)) from rfl, Complex.exp_log hUnit]
  let E := (localDispersion A.shell m.1 m.2 - L m) / Z
  have he : E = L m * r m := by
    change E = L m * (E / L m)
    rw [mul_comm, div_mul_cancel₀ _ hL]
  change ((1 + u m) * L m + E) / (L m + E) = 1 + u m / (1 + r m)
  rw [he, show L m + L m * r m = L m * (1 + r m) by ring]
  field_simp [hL, hR] <;> ring

end TiltedIsing.Impl.RG.Packet3
