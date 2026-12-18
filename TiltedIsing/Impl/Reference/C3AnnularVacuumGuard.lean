-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularVacuumSeries
public import TiltedIsing.Impl.Reference.C3AnnularSpatialCumulant
import all TiltedIsing.Impl.Reference.C3AbsorbedDensity
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import all TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import all TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import all TiltedIsing.Impl.Reference.C3AnnularPinning
import all TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.RG.DiracParityReferenceFinite
import Mathlib.Tactic

/-! # The nonzero guard for the actual C.3 finite UV partition -/

public section

open Filter Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem scalarStep_eq_singletonConnected
    {n d : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (J : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (V : Algebra n) (r : ℕ) :
    ((r.factorial : ℂ)⁻¹) * grassmannScalarPart _
      (gaussianCovarianceJointCumulant D (fun _ : Fin r => referenceUV_externalSubstitution J V)) =
      grassmannScalarPart _ (diracSuccessiveConnectedCoefficient [D] V r) := by
  have hc : diracSuccessiveConnectedCoefficient [D] V r =
      diracConnectedCoefficient D (ExteriorAlgebra.map (diracFieldDiagonal n) V) r := by
    simp [diracSuccessiveConnectedCoefficient, diracSuccessiveMoment, diracGaussianIntegration,
      diracLogMomentCoefficient, diracConnectedCoefficient, map_pow]
  have hJ : referenceUV_externalSubstitution J V =
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prodMap J)
        (ExteriorAlgebra.map (diracFieldDiagonal n) V) := by
    simp only [referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2
    apply LinearMap.ext
    intro x
    simp [diracFieldDiagonal, LinearMap.prodMap_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  rw [hc, diracConnectedCoefficient_eq_cumulant, map_smul, smul_eq_mul]
  simp_rw [hJ, gaussianCovarianceJointCumulant_map_external, grassmannScalarPart_exteriorMap]

/-- The empty coordinate of the native UV logarithm at each coupling
order is the canonical per-area vacuum multiplied by the transported area
and by the coupling power. The signed Fourier mask disappears in the scalar
readout. -/
theorem packet7C3UVVacuumOrder_eq_topVacuum
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n) (r : ℕ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let T := s*L
    let N : ℤ := (M : ℤ)+k+1
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    let X := substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
    scalarPart (gmt20NativeRestrictModes b c L (stepLogCoefficient C X r)) =
      ((T : ℂ)^2) * (((g : ℂ)/(P.discriminant : ℂ))^r *
        nativeUVC3TopVacuumCoefficient T s (mul_pos hs hL) hs top 0 M r) := by
  intro s P T N b c C X
  let hT := mul_pos hs hL
  let n := Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))
  let m := irDim b L
  let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
  let e := ((irEquiv b L).symm.toEmbedding.trans
    (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
  let J : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
    ((phiGen.comp (gmt20NativeUVExternalGen m)).comp (packet7C3SignedFieldProjection e a)).comp
      (packet7C3FourierMask keep)
  let D := -nativeUVC3TopBandCovariance T hT top 0 M
  let V := referenceDensityTorusInteraction T hT (M+1) 1
    (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))
  let E₀ := (gmt20NativeRestrictModes b c L).comp phiEmbed
  let z : ℂ := (g : ℂ)/(P.discriminant : ℂ)
  let F := gaussianCovarianceJointCumulant D (fun _ : Fin r => referenceUV_externalSubstitution J V)
  have h := packet7C3_uvDensityCumulant_eq_topSpatial (r := r) (q := 0) G g L hL k hs hk
    top M hM htop Fin.elim0 Fin.elim0
  have hc : E₀ (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun _ : Fin r => splitAlg X)) =
      z^r • E₀ F := by
    dsimp only at h
    have emptyCases {α : Type} (U : α) (W : Fin 0 → α) (i : Fin (r+0)) :
        Fin.addCases (fun _ : Fin r => U) W i = U := by
      refine Fin.addCases ?_ (fun j => Fin.elim0 j) i
      intro j
      rw [Fin.addCases_left]
    simp only [emptyCases, pow_zero, mul_one] at h
    exact h
  have hsPart : scalarPart (E₀ F) = grassmannScalarPart _ F := by
    simp only [E₀, AlgHom.comp_apply, uvScalar_restrictModes, scalarPart_phiEmbed,
      grassmannScalarPart_eq_augmentation]
    rfl
  have hstep := gmt20NativeUV_stepLogCoefficient_eq_cumulant P packet7C3UVProfile c packet7Gaussian g L N r
  change gmt20NativeRestrictModes b c L (stepLogCoefficient C X r) =
    ((r.factorial : ℂ)⁻¹) • E₀ (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun _ : Fin r => splitAlg X)) at hstep
  have hT' : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hT.ne')
  rw [hstep, hc, map_smul, map_smul, hsPart, smul_eq_mul, smul_eq_mul, mul_left_comm,
    scalarStep_eq_singletonConnected]
  change z^r * _ = (T : ℂ)^2 * (z^r * (((T : ℂ)^2)⁻¹ *
    grassmannScalarPart _ (diracSuccessiveConnectedCoefficient [D] V r)))
  rw [mul_left_comm, ← mul_assoc ((T : ℂ)^2), mul_inv_cancel₀ hT', one_mul]

/-- The ordinary finite UV partition is nonzero on the same compact-width
coupling disc at all sufficiently large cutoffs. -/
theorem packet7C3UVMarkedWeight_ordinary_guard_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      ∀ (g L : ℝ), 0 < L → 1 ≤ (packet7InitialRadius G / 2)*L →
      ‖(g : ℂ)/(packet7C3Parameters G).discriminant‖ ≤ γ →
      ∀ (w : ℤˣ), ∀ᶠ N : ℤ in atTop,
        scalarPart (packet7C3UVMarkedWeight G g L N w 0).ordinary ≠ 0 := by
  obtain ⟨γ,hγ,H⟩ := nativeUVC3TopVacuumSeries_summable_on_compact K hK hpos ε hε hsmall
  refine ⟨γ,hγ,?_⟩
  intro G hsK g L hL hside hg w
  obtain ⟨hs,k,hk,top,htop⟩ := packet7C3_selectedTopCarrier G
  let s := packet7InitialRadius G / 2
  let T := s*L
  letI positivePeriod : Fact (0 < T) := ⟨mul_pos hs hL⟩
  filter_upwards [eventually_ge_atTop (k+2)] with N hN
  let M := (N-k-1).toNat
  have hm : 1 ≤ M := by unfold M; omega
  have he : (M : ℤ)+k+1 = N := by unfold M; omega
  rw [← he]
  let N' : ℤ := (M : ℤ)+k+1
  let P := packet7C3Parameters G
  let b := gmt20NativeUVRadius N'
  let c := packet7InitialRadius G
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N'
  let X := substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N')
  have hV := H T s (mul_pos hs hL) hsK hside top 0 M (Nat.zero_le _) ((g : ℂ)/(P.discriminant : ℂ)) hg
  have hread (r : ℕ) : scalarPart (gmt20NativeRestrictModes b c L (stepLogCoefficient C X r)) =
      (T : ℂ)^2 * (((g : ℂ)/(P.discriminant : ℂ))^r *
        nativeUVC3TopVacuumCoefficient T s (mul_pos hs hL) hs top 0 M r) :=
    packet7C3UVVacuumOrder_eq_topVacuum G g L hL k hs hk top M hm (htop L hL M) r
  have hsum : Summable (fun r => ‖scalarPart (gmt20NativeRestrictModes b c L (stepLogCoefficient C X r))‖) := by
    simp only [hread, norm_mul ((T : ℂ)^2)]
    exact hV.mul_left _
  have hX : scalarPart X = 0 := scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian g L N'
  change scalarPart (gmt20NativeRestrictModes b c L (partialWick C (expTrunc X))) ≠ 0
  exact projectedVacuum_nonzero_of_summable _ C X hX hsum

end TiltedIsing.Impl.Reference
