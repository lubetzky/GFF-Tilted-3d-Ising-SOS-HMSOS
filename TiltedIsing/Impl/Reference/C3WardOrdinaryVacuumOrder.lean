-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardTestedCumulant
public import TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import all TiltedIsing.Impl.Reference.C3AnnularVacuumGuard
import all TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import Mathlib.Tactic

/-! # The unmarked C.3 vacuum coefficient at complex coupling -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual unmarked vacuum coefficient is the per-area canonical vacuum
coefficient times the transported area and the canonical coupling power. -/
theorem packet7C3WardUVVacuumOrder_eq_topVacuum
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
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
      ((T : ℂ)^2) * ((g/(P.discriminant : ℂ))^r *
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
  let z : ℂ := g/(P.discriminant : ℂ)
  let F := gaussianCovarianceJointCumulant D (fun _ : Fin r => referenceUV_externalSubstitution J V)
  have h := packet7C3WardTestedCumulant_eq_transported (r := r) (q := 0) G g L hL k hs hk
    top M hM htop Fin.elim0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  have hc : E₀ (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun _ : Fin r => splitAlg X)) =
      z^r • E₀ F := by
    dsimp only at h
    have emptyCases {α : Type} (U : α) (W : Fin 0 → α) (i : Fin (r+0)) :
        Fin.addCases (fun _ : Fin r => U) W i = U := by
      refine Fin.addCases ?_ (fun j => Fin.elim0 j) i
      intro j
      rw [Fin.addCases_left]
    simp only [emptyCases, Fin.prod_univ_zero, mul_one] at h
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

end TiltedIsing.Impl.Reference
