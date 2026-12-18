-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
public import TiltedIsing.Impl.Reference.C3WardZeroStopCarrier
import all TiltedIsing.Impl.Reference.C3WardCarrierGaussian
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import all TiltedIsing.Impl.Reference.C3WardFiniteMoments
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
public import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
public import TiltedIsing.Impl.RG.NativeFixedPeriodPolarizedReadout
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularContinuation
import Mathlib.Tactic

/-! # Full Ward carrier for fixed-period readout -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Filter
open scoped Topology FourierTransform SchwartzMap

variable (G : AdaptedInfraredCutoffData)
  (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
  (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
  (N : ℕ)

include hL in
theorem packet9_fullMatrix_eq_ward :
    Matrix.diagonal (gmt20NativeFullCovariance (packet7C3Parameters G) packet7C3UVProfile L N) =
      packet7C3WardNativeFullMatrix G L N := by
  unfold packet7C3WardNativeFullMatrix
  exact congrArg Matrix.diagonal (funext fun i =>
    (wardNativeFullCovariance_eq_cutoff G L hL N i).symm)

include hχ hL in
theorem packet9_fullWick_eq_fullWard_of_profile
    (Y : Alg (irDim (gmt20NativeUVRadius N) L)) :
    let C := gmt20NativeFullCovariance (packet7C3Parameters G) packet7C3UVProfile L N
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
    scalarPart (partialWick C (substitute Y)) =
      gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D) (F Y) := by
  intro C D F
  let B := gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L)
  have h : scalarPart (partialWick C (substitute Y)) =
      gaussianCovarianceFunctional (Matrix.diagonal C) (B Y) := by
    simpa only [pow_one] using partialWick_vacuum_moment C Y 1
  rw [h, show Matrix.diagonal C = packet7C3WardNativeFullMatrix G L N from
    packet9_fullMatrix_eq_ward G L hL N]
  simpa only [F, B, AlgHom.comp_apply, packet7C3WardNativeFullMatrix] using
    (packet7C3WardCarrierGaussian_eq_native G hχ L hL hB N (B Y)).symm

include hχ hL in
theorem packet9_signedFinitePartition_eq_mappedExp_of_profile
    (z : ℂ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
    gmt20SignedFinitePartition P packet7C3UVProfile packet7Gaussian z J L N t =
      gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
        (F (expTrunc (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t))) := by
  intro P D F
  unfold gmt20SignedFinitePartition
  rw [← wardSubstitute_expTrunc]
  exact packet9_fullWick_eq_fullWard_of_profile G hχ L hL hB N _

private theorem packet9_scalarPart_signedExponent
    (z : ℂ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ) :
    let P := packet7C3Parameters G
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z L N
    scalarPart (V + gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t) = 0 := by
  intro P V
  have hV : scalarPart V = 0 := by
    simpa only [scalarPart_substitute] using
      scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian z L N
  have hf (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      scalarPart (if packet7C3UVProfile.cutoff P L N n = 0 then 0
        else phiMode (gmt20NativeUVRadius N) L p n w) = 0 := by
    split_ifs <;> simp [scalarPart_phiMode]
  simp only [map_add, hV, gmt20SignedUVSourceTerm, gmt20NativeProfileInsertion,
      map_sum, map_smul, scalarPart_mul, hf, mul_zero, smul_zero, Finset.sum_const_zero, add_zero]

include hχ hL in
theorem packet9_signedFinitePartition_eq_fullWard_of_profile
    (z : ℂ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (t : Fin m → ℂ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
    gmt20SignedFinitePartition P packet7C3UVProfile packet7Gaussian z J L N t =
      gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D)
        (IsNilpotent.exp (referenceLatticeCarrierInteraction D (z / (P.discriminant : ℂ))
          (gmt20NativeUVTransfer packet7Gaussian L) +
          ∑ i, t i • F (gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)))) := by
  intro P D F
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z L N
  let X := V + gmt20SignedUVSourceTerm P packet7C3UVProfile L N J t
  have hX : scalarPart X = 0 := packet9_scalarPart_signedExponent G L N z J t
  have hv : F V = referenceLatticeCarrierInteraction D (z / (P.discriminant : ℂ))
      (gmt20NativeUVTransfer packet7Gaussian L) :=
    packet7C3WardCarrierFieldMap_nativeVertex G hχ packet7Gaussian z L hL hB N
  have he : F (expTrunc X) = IsNilpotent.exp (F X) := by
    rw [expTrunc_eq_exp hX]
    exact (isNilpotent_of_scalarPart_eq_zero hX).map_exp F
  refine (packet9_signedFinitePartition_eq_mappedExp_of_profile G hχ L hL hB N z J t).trans ?_
  change gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D) (F (expTrunc X)) = _
  rw [he]
  simp only [X, map_add, hv, gmt20SignedUVSourceTerm, map_sum, map_smul]

open Weak51

include hχ hL in
theorem packet9_chiralInsertion_eq_fullWard_of_profile
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (i : Fin m) (u : ℝ) (ω : ℤˣ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L))
    let A (q : ℝ × ℝ) := 𝓕 (J i (decide (ω = 1)) : ReferenceSamplingPlane → ℂ)
      ((2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![q.1, q.2] : ReferenceSamplingPlane))
    F (gmt20NativeProfileInsertion P packet7C3UVProfile L N
      (fun w q => if w = ω then packet9BareProfileFourier J (packet9InitialDensity G u) i w q
        else 0)) =
      (-packet7C3WardLabelCalibration G (u : ℂ) ω) •
        ∑ k ∈ packet7C3WardTransferSet L N, A (P.chart (packet7C3WardPeriodicMode L k)) •
          referenceLatticeCarrierDensityFourier D (decide (ω = 1)) k := by
  intro P D F A
  exact (congrArg F
    (packet9Packet7C3WardTestedDensity_eq_chiralBareProfileInsertion G J i u L hL N ω).symm).trans
      (packet7C3WardCarrierFieldMap_periodizedDensity G hχ (u : ℂ) L hL hB N ω A)

theorem packet9_cancellation_of_fullWardReadout
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile) :
    let W := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    ∃ ρ > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData) (u : ℝ),
      let g := (u : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)
      ‖g‖ ≤ ρ → ∀ (L : ℝ), 1 ≤ L →
      ∀ (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
        (m : ℕ), 3 ≤ m →
      ∀ (J A : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (hc : ∀ i ω, HasCompactSupport (𝓕 (A i ω : ReferenceSamplingPlane → ℂ))),
        (∀ i ω, (0 : ReferenceSamplingPlane) ∉
          tsupport (𝓕 (A i ω : ReferenceSamplingPlane → ℂ))) →
        (∀ᶠ n : ℕ in atTop, packet9FiniteCumulant D u J L n =
          referenceLatticeHigherAnnularCutoff W χ (L • 1) hB A hc n g) →
        Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0) := by
  intro W
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {1}
  have hv : ∀ S ∈ K, referenceLatticeVolume S = 1 := by
    intro S hS
    rw [show S = 1 from hS]
    simp [referenceLatticeVolume]
  obtain ⟨ρ, hρ, H⟩ := referenceLatticeHigherAnnularPairing_tendsto_zero_smallCoupling W
    (referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one)
    zero_lt_one le_rfl χ K isCompact_singleton hv
  refine ⟨ρ, hρ, ?_⟩
  intro D u g hg L hL hB m hm J A hc ha he
  have h := H 1 (Set.mem_singleton _) (L^2) (one_le_pow₀ hL)
  rw [Real.sqrt_sq (zero_le_one.trans hL)] at h
  have hu : TendstoUniformlyOn (referenceLatticeHigherAnnularCutoff W χ (L • 1) hB A hc)
      0 atTop (Metric.closedBall 0 ρ) := h hB m hm A hc ha
  have hg' : g ∈ Metric.closedBall (0 : ℂ) ρ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hg
  have h0 : Tendsto (fun n : ℕ => packet9FiniteCumulant D u J L n) atTop (𝓝 0) :=
    (hu.tendsto_at hg').congr' (he.mono fun _ hn => hn.symm)
  have ht : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n : ℤ)).mono fun x hx => by omega
  refine (h0.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  simp only [Function.comp_apply, Int.toNat_of_nonneg hn]

end TiltedIsing.Impl.Reference
