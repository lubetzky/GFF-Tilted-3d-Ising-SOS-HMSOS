-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
public import TiltedIsing.Impl.Reference.C3WardZeroStopLimit
import TiltedIsing.Impl.Reference.C3AnnularCanonicalVertex
import all TiltedIsing.Impl.Reference.C3AnnularTopMask
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import Mathlib.Tactic

/-! # The UV vacuum guard on the selected C.3 chart

The native vacuum is transported at cofinal cutoffs. The field change
and the nonunit residual upper multiplier both enter the comparison.
-/

public section

open Filter Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardTopVacuum_removeMask (T : ℝ) (hT : 0 < T)
    (t : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))
    let keep (i : Fin m) := nativeUVC3TopCutoff T t M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let D := -nativeUVC3TopBandCovariance T hT t 0 M
    ∀ X : Algebra m, gaussianCovarianceFunctional D
      (ExteriorAlgebra.map (packet7C3FourierMask keep) X) = gaussianCovarianceFunctional D X := by
  classical
  intro m keep D X
  let S := Finset.univ.filter keep
  have hmap : packet7C3FourierMask keep = finiteVolumeActiveModeProjection S := by
    unfold packet7C3FourierMask finiteVolumeActiveModeProjection
    congr 1 <;> funext i j <;>
      by_cases hi : keep i <;> simp [S, hi, Pi.single_apply, eq_comm]
  rw [hmap]
  apply finiteVolumeActiveModeProjection_gaussian
  · intro i hi j
    have hz : ¬ keep i := by simpa [S] using hi
    rw [show D i j = -nativeUVC3TopBandCovariance T hT t 0 M i j from rfl,
      topBand_vanishesRow T hT t M hM i j (not_ne_iff.mp hz), neg_zero]
  · intro j hj i
    have hz : ¬ keep j := by simpa [S] using hj
    rw [show D i j = -nativeUVC3TopBandCovariance T hT t 0 M i j from rfl,
      topBand_vanishesCol T hT t M hM i j (not_ne_iff.mp hz), neg_zero]

private theorem wardNativeVacuum_signedTransport {m n : ℕ} (C : Fin m → ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) (e : Fin m ↪ Fin n) (a : ℂ) (V : Alg m)
    (hC : Matrix.diagonal C = (a*a) • D.submatrix e e) (hV : scalarPart V = 0) :
    let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)).comp (gmt20NativeUVBareColourMap m)
    scalarPart (partialWick C (expTrunc (substitute V))) =
      gaussianCovarianceFunctional (-D) (IsNilpotent.exp (F V)) := by
  intro F
  have hsub : substitute (expTrunc V) = expTrunc (substitute V) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  have hread := partialWick_vacuum_moment C (expTrunc V) 1
  simp only [pow_one, hsub, hC] at hread
  have hfield := signedField_vacuumPullback e a D (gmt20NativeUVBareColourMap m (expTrunc V))
  change gaussianCovarianceFunctional (-D) (F (expTrunc V)) =
    gaussianCovarianceFunctional ((a*a) • D.submatrix e e)
      (gmt20NativeUVBareColourMap m (expTrunc V)) at hfield
  rw [hread, ← hfield, expTrunc_eq_exp hV, (isNilpotent_of_scalarPart_eq_zero hV).map_exp F]

/-- Scalar projection of the exact selected-cutoff change of units. The
original Gaussian before dilation has width s in the transported units. -/
theorem packet7C3WardUVVacuum_eq_transported
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (t : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) t M n) (g : ℂ) :
    let s := packet7InitialRadius G / 2
    let T := s*L
    let hT := mul_pos hs hL
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G) packet7Gaussian g L N) =
      gaussianCovarianceFunctional (-nativeUVC3TopBandCovariance T hT t 0 M)
        (IsNilpotent.exp (referenceDensityTorusInteraction T hT (M+1) (g / (P.discriminant : ℂ))
          (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))) := by
  intro s T hT P N
  let b := gmt20NativeUVRadius N
  let m := irDim b L
  let e := ((irEquiv b L).symm.toEmbedding.trans
    (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans
      (referenceDensityTorusFieldModeEquiv T hT (M+1)).toEmbedding
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let D := nativeUVC3TopBandCovariance T hT t 0 M
  let C := gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
  let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)).comp (gmt20NativeUVBareColourMap m)
  let W := referenceDensityTorusInteraction T hT (M+1) (g / (P.discriminant : ℂ))
    (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))
  let keep i := nativeUVC3TopCutoff T t M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
  let R := ExteriorAlgebra.map (packet7C3FourierMask keep)
  have ha : a * a = ((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹ := by
    dsimp only [a]
    have hs₀ : 0 ≤ s := hs.le
    have hpos : 0 ≤ s ^ 3 * P.sqrtDisc := mul_nonneg (pow_nonneg hs₀ _) P.sqrtDisc_pos.le
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hpos,
      Complex.ofReal_mul, Complex.ofReal_pow]
  have hC : Matrix.diagonal C = (a*a) • D.submatrix e e := by
    rw [ha]
    exact packet7C3_uvCovariance_eq_topSubmatrix G L hL k hs hk t M htop
  have hvertex : F V = R W := packet7C3_bareVertex_eq_maskedTorusInteraction G L hL k hs hk t M htop g
  have hV : scalarPart V = 0 := by
    have h := scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian g L N
    rwa [scalarPart_substitute] at h
  have hW := referenceDensityTorusInteraction_even_zeroScalar T hT (M+1) (g / (P.discriminant : ℂ))
    (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))
  have hnW := grassmannEven_zeroScalar_isNilpotent W hW.1 hW.2
  have h := wardNativeVacuum_signedTransport C D e a V hC hV
  change _ = gaussianCovarianceFunctional (-D) (IsNilpotent.exp (F V)) at h
  rw [hvertex, ← hnW.map_exp R] at h
  change scalarPart (gmt20NativeRestrictModes b (packet7InitialRadius G) L
    (partialWick C (expTrunc (substitute V)))) = gaussianCovarianceFunctional (-D) (IsNilpotent.exp W)
  rw [scalarPart_restrictModes, h]
  exact wardTopVacuum_removeMask T hT t M hM (IsNilpotent.exp W)

/-- For each fixed chart the UV vacuum stays nonzero at every sufficiently
large period and eventually in the original natural cutoff index. The
coupling radius is fixed before the period and the two profiles. -/
theorem packet7C3WardZeroStop_uvGuard_eventually (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    ∃ ε > (0 : ℝ), ∃ L₀ : ℝ, ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ ≤ ε →
      ∀ L ≥ L₀, ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        ∀ᶠ N : ℕ in atTop,
          scalarPart (packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂).1.ordinary ≠ 0 := by
  intro P
  let s := packet7InitialRadius G / 2
  obtain ⟨hs, k, hk, t, ht⟩ := packet7C3_selectedTopCarrier G
  let K : Set ℝ := {s}
  have hpos : K ⊆ Ioi 0 := by
    intro w hw
    rw [show w = s from hw]
    exact hs
  obtain ⟨ε, hε, H⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_singleton hpos
  refine ⟨ε, hε, max 1 s⁻¹, ?_⟩
  intro g hg L hL₀ ω₁ ω₂ Jhat₁ Jhat₂
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left (1 : ℝ) (s⁻¹)).trans hL₀)
  have hside : 1 ≤ s*L := by
    have h := (le_max_right (1 : ℝ) (s⁻¹)).trans hL₀
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  let hT : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  have hw : s ∈ K := rfl
  filter_upwards [eventually_ge_atTop (Int.toNat (k+2))] with N hN
  let M := ((N : ℤ) - k - 1).toNat
  have hN' : k+2 ≤ (N : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast hN)
  have hM : (M : ℤ) = (N : ℤ) - k - 1 := Int.toNat_of_nonneg (by omega)
  have hM' : 1 ≤ M := by omega
  have he : ((N : ℕ) : ℤ) = (M : ℤ)+k+1 := by omega
  change scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G) packet7Gaussian g L N) ≠ 0
  rw [he, packet7C3WardUVVacuum_eq_transported G L hL k hs hk t M hM' (ht L hL M) g]
  exact H ⟨s,hw⟩ (s*L) (mul_pos hs hL) hside t M _ hg

end TiltedIsing.Impl.Reference
