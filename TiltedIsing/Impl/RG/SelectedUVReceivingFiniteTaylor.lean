-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalTaylor
import all TiltedIsing.Impl.RG.FiniteWindowJointAnalytic
import all TiltedIsing.Impl.RG.UVJointTaylor
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Finite-cutoff receiving jets on the coupling disc -/

public section

open Filter Metric
open scoped NNReal ENNReal Topology ContDiff

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open FiniteWindow

/-- Nonvanishing of the finite ordinary vacuum on the coupling disc
gives the convergent mixed Taylor series of each nonempty receiving
coordinate. The source profiles are held fixed as the coupling varies. -/
theorem packet8_receivingFiniteMixedTaylor_hasSum
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) {m : ℕ}
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) {R : ℝ≥0} (hR : 0 < R) {g : ℂ} (hg : ‖g‖ < R)
    (hVac : ∀ u ∈ closedBall (0 : ℂ) R,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let W u t := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian u J L N t
    let raw u t := coordV2 S (gmt20NativeRestrictModes c c L (W u t))
    AnalyticAt ℂ (raw g) 0 ∧
      HasSum (fun r => (m.factorial : ℂ) * g^r * taylorV2 r raw)
        (gmt20MixedDerivative (raw g)) := by
  intro c P W raw
  let E := ℂ × (Fin m → ℂ)
  let Z : E → Alg (irDim c L) := fun z => W z.1 z.2
  let F : E → ℂ := fun z => raw z.1 z.2
  have hJoint (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) : AnalyticAt ℂ F (u,0) := by
    let b := gmt20NativeUVRadius N
    let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
    let B (i : Fin m) := gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
    have hVertex (x : ℂ) : gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian x L N =
        x • A := by simp [A, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul]
    have ha : Packet9FiniteWindowAlgCoordsAnalytic (fun z : E => z.1 • A) (u,0) :=
      packet9FiniteWindowCoordsAnalyticSmul ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).analyticAt _)
        (packet9FiniteWindowCoordsAnalyticConst A _)
    have hb : Packet9FiniteWindowAlgCoordsAnalytic (fun z : E => ∑ i, z.2 i • B i) (u,0) := by
      apply packet9FiniteWindowCoordsAnalyticFinsetSum
      intro i _
      exact packet9FiniteWindowCoordsAnalyticSmul
        (((ContinuousLinearMap.proj (R := ℂ) i).comp
          (ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ))).analyticAt _)
        (packet9FiniteWindowCoordsAnalyticConst (B i) _)
    have hsub := packet9FiniteWindowCoordsAnalyticLinearMap substitute.toLinearMap
      (packet9FiniteWindowCoordsAnalyticAdd ha hb)
    have hexp := packet9FiniteWindowCoordsAnalyticExpTrunc hsub
    have hwick := packet9FiniteWindowCoordsAnalyticLinearMap
      (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)) hexp
    have hcoords : Packet9FiniteWindowAlgCoordsAnalytic Z (u,0) := by
      simpa only [Z, W, b, gmt20SignedUVWeight, hVertex, gmt20SignedUVSourceTerm, B,
        AlgHom.toLinearMap_apply] using
        packet9FiniteWindowCoordsAnalyticLinearMap
          (gmt20NativeRestrictModes b c L).toLinearMap hwick
    have hv : scalarPart (Z (u,0)) ≠ 0 := by
      simpa only [Z, W, gmt20SignedUVWeight_zero] using hVac u hu
    have hf (z : E) : F z = (basis _).coord S (logNormalized (Z z)) :=
      packet9UVPositiveField_projectedCoord_eq D z.1 J L N z.2 hS.ne_empty
    rw [show F = _ from funext hf]
    exact packet9FiniteWindowCoordsAnalyticLogNormalized hcoords hv S
  have hgc : g ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hg.le
  have hSource : AnalyticAt ℂ (raw g) 0 := by
    let A : (Fin m → ℂ) →L[ℂ] E := ContinuousLinearMap.inr ℂ ℂ (Fin m → ℂ)
    let B (t : Fin m → ℂ) := (g, (0 : Fin m → ℂ)) + A t
    have hB : AnalyticAt ℂ B 0 := analyticAt_const.fun_add (A.analyticAt 0)
    have hF : AnalyticAt ℂ F (B 0) := by simpa only [B, map_zero, add_zero] using hJoint g hgc
    refine (hF.comp hB).congr (.of_forall fun t => ?_)
    change raw (g + 0) ((0 : Fin m → ℂ) + t) = raw g t
    rw [add_zero, zero_add]
  refine ⟨hSource, ?_⟩
  let f (u : ℂ) := gmt20MixedDerivative (raw u)
  have hdiff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R) := by
    intro u hu
    let v : Fin m → E := fun i => (0, Pi.single i 1)
    let K (z : E) := iteratedFDeriv ℂ m F z v
    have hK : DifferentiableAt ℂ K (u,0) :=
      ((hJoint u hu).contDiffAt (n := ω)).differentiableAt_iteratedFDeriv (by simp)
        |>.continuousMultilinear_apply_const v
    have hB : DifferentiableAt ℂ (fun x : ℂ => (x, (0 : Fin m → ℂ))) u :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have hnear : ∀ᶠ x in 𝓝 u, AnalyticAt ℂ F (x,0) := by
      exact hB.continuousAt.eventually (hJoint u hu).eventually_analyticAt
    exact ((hK.comp u hB).congr_of_eventuallyEq
      (hnear.mono fun x hx => mixedDerivative_slice x hx)).differentiableWithinAt
  have hs := hdiff.hasFPowerSeriesOnBall hR
  have hg' : g ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    simpa only [Metric.eball_coe, mem_ball_zero_iff] using hg
  refine (by simpa only [zero_add] using hs.hasSum_iteratedFDeriv hg' :
    HasSum (fun r => (r.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ r f 0 (fun _ => g))
      (f g)).congr_fun ?_
  intro r
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [show (fun _ : Fin r => g) = fun _ => g • (1 : ℂ) by simp,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, smul_eq_mul]
  change (m.factorial : ℂ) * g^r *
    (((r.factorial : ℂ)*(m.factorial : ℂ))⁻¹ * iteratedDeriv r f 0) = _
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp

end TiltedIsing.Impl.RG.Weak51
