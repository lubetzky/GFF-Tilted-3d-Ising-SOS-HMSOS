-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVJointTaylor
public import TiltedIsing.Impl.RG.UVGaussianTaylor
import TiltedIsing.Impl.RG.UVPhysicalNormalizedLog
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionGaussianJets
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # Taylor readout after the physical finite exterior projection -/

public section

open Filter
open scoped Topology TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open Grassmann TiltedIsing.Impl.Reference TwoBlock

local instance uvProjectedGaussianJointFinite (b : ℕ) :
    FiniteDimensional ℂ (GaussianExternalAlgebra b b) :=
  FirstSourceGaussianBanach.jointFinite b b

noncomputable local instance uvProjectedGaussianExternalTopologicalRing (b : ℕ) :
    IsTopologicalRing (Algebra b) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra b) inferInstance

noncomputable local instance uvProjectedGaussianJointTopologicalRing (b : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra b b) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra b b) inferInstance

noncomputable local instance uvProjectedGaussianJointSMul (b : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra b b) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.jointAlgebra b b).norm_smul_le).continuousSMul

noncomputable local instance uvProjectedGaussianExternalSMul (b : ℕ) :
    ContinuousSMul ℂ (Algebra b) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra b).norm_smul_le).continuousSMul

/-- The finite retained positive-field Taylor coefficient is a labelled
Gaussian cumulant of the linear coupling and source insertions. The
positive-coordinate read removes the scalar normalization term. -/
theorem packet9UV_taylorV2_eq_projectedCumulant_of_linearExponent
    {b d m : ℕ} (hdb : d ≤ b) (C : Fin b → ℂ) (R : Alg b →ₐ[ℂ] Alg d)
    (hR : ∀ U, scalarPart (R (phiEmbed U)) = grassmannScalarPart b U)
    (X : (ℂ × (Fin m → ℂ)) →ₗ[ℂ] Alg b) (hX : ∀ x, scalarPart (X x) = 0)
    (hcomm : ∀ x y, Commute (splitAlg (X x)) (splitAlg (X y)))
    (S : Finset (Fin (4*d))) (hS : S.Nonempty) (r : ℕ) :
    let raw (g : ℂ) (t : Fin m → ℂ) :=
      (basis d).coord S (logNormalized (R (partialWick C (expTrunc (X (g,t))))))
    let w (i : Fin (m+r)) : ℂ × (Fin m → ℂ) :=
      if hi : i.val < r then (1, 0) else (0, Pi.single ⟨i.val-r, by omega⟩ 1)
    taylorV2 r raw = ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ *
      (basis d).coord S (R (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (X (w i)))))) := by
  intro raw w
  let E := ℂ × (Fin m → ℂ)
  let G := Matrix.diagonal C
  let Y : E →L[ℂ] GaussianExternalAlgebra b b :=
    (splitAlg.toLinearMap.comp X).toContinuousLinearMap
  let P := R.comp phiEmbed
  let F : GaussianExternalAlgebra b b →L[ℂ] Algebra b :=
    (externalCovarianceFunctional (d := b) G).toContinuousLinearMap
  let a := grassmannScalarPart b
  let Z (x : E) := F (NormedSpace.exp (Y x))
  let V (x : E) := finiteVolumeConnectedInteraction ((a (Z x))⁻¹ • Z x)
  let Q : Algebra b →L[ℂ] ℂ := (((basis d).coord S).comp P.toLinearMap).toContinuousLinearMap
  have hF1 : F 1 = 1 := by
    change externalCovarianceFunctional G 1 = (1 : Algebra b)
    rw [← externalCovarianceFunctional_doubled]
    simp
  have hZ0 : Z 0 = 1 := by simp [Z, hF1]
  have hZa : AnalyticAt ℂ Z 0 :=
    (F.analyticAt _).comp ((NormedSpace.exp_analytic _).comp (Y.analyticAt 0))
  have ha : a (Z 0) ≠ 0 := (congrArg a hZ0).trans_ne
    ((referenceUV_scalarPart_one b).trans_ne one_ne_zero)
  have hV : AnalyticAt ℂ V 0 := Packet3.normalizedLog_analyticAt hZa ha
  have hnear : ∀ᶠ x : E in 𝓝 0, a (Z x) ≠ 0 :=
    ((a.toContinuousLinearMap.continuous.continuousAt.comp hZa.continuousAt).eventually_ne ha)
  have hw (x : E) : R (partialWick C (expTrunc (X x))) = P (Z x) := by
    have hp : Y x ^ (4*b+2) = 0 := by
      change (splitAlg (X x)) ^ (4*b+2) = 0
      rw [← map_pow, pow_eq_zero_of_scalarPart_eq_zero_of_le (hX x) (by omega), map_zero]
    have hsplit : splitAlg (expTrunc (X x)) = NormedSpace.exp (Y x) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      change _ = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (Y x)^k
      rw [tsum_eq_sum (s := Finset.range (4*b+2))]
      · simp only [expTrunc, map_sum, map_smul, map_pow]
        rfl
      · intro k hk
        rw [pow_eq_zero_of_le (Nat.le_of_not_lt fun h => hk (Finset.mem_range.mpr h)) hp, smul_zero]
    rw [partialWick_eq_external]
    change R (phiEmbed (externalCovarianceFunctional G (splitAlg (expTrunc (X x))))) = _
    rw [hsplit]
    rfl
  have hEq : (fun x : E => raw x.1 x.2) =ᶠ[𝓝 0] Q ∘ V := by
    filter_upwards [hnear] with x hx
    change (basis d).coord S (logNormalized (R (partialWick C (expTrunc (X x))))) = _
    rw [hw x, ← packet9UV_projectedGaussianLog_eq_logNormalized hdb P (Z x) (hR _) hx]
    rfl
  have hRaw : AnalyticAt ℂ (fun x : E => raw x.1 x.2) 0 := ((Q.analyticAt _).comp hV).congr hEq.symm
  have hj :=
    ((hEq.iteratedFDeriv (𝕜 := ℂ) (m+r)).eq_of_nhds)
  have hjQ := Q.iteratedFDeriv_comp_left (hV.contDiffAt (n := (m+r : ℕ))) le_rfl
  have hG := packet9UV_gaussianLog_jointDerivative G (AlgHom.id ℂ (Algebra b))
    Y hcomm (m+r) w
  have hEval :
      iteratedFDeriv ℂ (m+r) (fun x : E => raw x.1 x.2) 0 w =
        Q (gaussianCovarianceJointCumulant G (fun i => Y (w i))) := by
    calc
      _ = iteratedFDeriv ℂ (m+r) (Q ∘ V) 0 w := DFunLike.congr_fun hj w
      _ = Q (iteratedFDeriv ℂ (m+r) V 0 w) := DFunLike.congr_fun hjQ w
      _ = _ := by
        have hC : iteratedFDeriv ℂ (m+r) V 0 w =
            let k := gaussianCovarianceJointCumulant G (fun i => Y (w i))
            k - a k • 1 := by
          simpa only [AlgHom.id_apply, V, Z, F, a, LinearMap.coe_toContinuousLinearMap'] using hG
        rw [hC]
        have hQ1 : Q 1 = 0 := by
          change (basis d).coord S (P 1) = 0
          rw [map_one]
          exact (congrArg ((basis d).coord S) (map_one (algebraMap ℂ (Alg d)))).symm.trans
            (coord_algebraMap_of_nonempty hS 1)
        dsimp only
        simp only [map_sub, map_smul, hQ1, smul_zero, sub_zero]
  exact (taylorV2_eq_jointIteratedFDeriv r raw hRaw).trans
    (congrArg (fun z => ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ * z) hEval)

end TiltedIsing.Impl.RG.Weak51
