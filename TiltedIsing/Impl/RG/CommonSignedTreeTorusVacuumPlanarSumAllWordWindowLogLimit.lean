-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBasedLogLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowReadoutLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialGerm
import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import Mathlib.Tactic

/-! # Fixed-window based logarithms at all labelled source orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Transfer
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance allWordWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance allWordWindowSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem allWord_windowMoment_iteratedFDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) {Z : X → Algebra n} {x : X}
    (hZ : AnalyticAt ℂ Z x) (m : ℕ) (v : Fin m → X) :
    iteratedFDeriv ℂ m (fun t => gaussianCovarianceFunctional C (Z t)) x v =
      gaussianCovarianceFunctional C (iteratedFDeriv ℂ m Z x v) := by
  let F := (gaussianCovarianceFunctional C).toContinuousLinearMap
  change iteratedFDeriv ℂ m (F ∘ Z) x v = F (iteratedFDeriv ℂ m Z x v)
  have h := F.iteratedFDeriv_comp_left (i := m)
    (hZ.contDiffAt : ContDiffAt ℂ (m : ℕ) Z x) le_rfl
  exact congrArg (fun K : ContinuousMultilinearMap ℂ (fun _ : Fin m => X) ℂ => K v) h

/-- On a fixed spatial window, the based-log difference of the two
cutoffs has the signed Taylor limit at every ordered source length.
Convergence of covariance entries suffices since the exterior input
and all its labelled coefficients are the same on both sides. -/
theorem vacuumPlanarWindow_wordReadout_tendsto_of_covariance
    {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (l : Filter I) (C : I → Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (G : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ j u v, Tendsto (fun i => C i j u v) l (𝓝 (G j u v)))
    (Z : X → Algebra n) (x : X) (hZ : AnalyticAt ℂ Z x)
    (hbase : ∀ j, gaussianCovarianceFunctional (G j) (Z x) ≠ 0)
    (m : ℕ) (v : Fin (m+1) → X) :
    let f (i : I) (j : Fin 2) (t : X) := gaussianCovarianceFunctional (C i j) (Z t)
    let g (j : Fin 2) (t : X) := gaussianCovarianceFunctional (G j) (Z t)
    let read (u : X → ℂ) := ((m+1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (m+1) (fun t => Complex.log (u t / u x)) x v
    Tendsto (fun i => read (f i 1) - read (f i 0)) l (𝓝 (read (g 1) - read (g 0))) := by
  intro f g read
  have hA (M : Matrix (Fin n) (Fin n) ℂ) :
      AnalyticAt ℂ (fun t => gaussianCovarianceFunctional M (Z t)) x :=
    ((gaussianCovarianceFunctional M).toContinuousLinearMap.analyticAt _).comp hZ
  have hRead (j : Fin 2) : Tendsto (fun i => read (f i j)) l (𝓝 (read (g j))) := by
    unfold read
    apply Tendsto.const_mul
    apply allWord_basedLog_iteratedFDeriv_tendsto_of_subwords (fun i => f i j) (g j)
      (Eventually.of_forall fun i => hA (C i j)) (hA (G j)) (hbase j)
    · exact firstBulkGaussian_tendsto_of_covariance _ _ (hC j) (Z x)
    · intro c k
      simpa only [f,g,allWord_windowMoment_iteratedFDeriv _ hZ] using
        firstBulkGaussian_tendsto_of_covariance _ _ (hC j)
          (iteratedFDeriv ℂ (c.partSize k) Z x (v ∘ c.emb k))
  exact (hRead 1).sub (hRead 0)

/-- Absorbing the compensator on the finite sections gives the same
based logarithms through all positive labelled source derivatives.
The spatial count may vary while the original window stays fixed. -/
theorem vacuumPlanarSpatial_wordReadout_tendsto_of_absorbedPairingLimit
    {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (F : Filter I)
    (x₀ : X) (q : ℕ) (v : Fin (q+1) → X)
    {n : ℕ} (m : I → ℕ) (fast : Matrix (Fin n) (Fin n) ℂ)
    (B W : (t : I) → Fin n → Fin (m t) → ℂ)
    (C H J : (t : I) → Matrix (Fin (m t)) (Fin (m t)) ℂ)
    (Z : X → Algebra n) (hZ : AnalyticAt ℂ Z x₀)
    (hEven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x))
    (G : Fin 2 → Matrix (Fin n) (Fin n) ℂ) :
    let C' (t : I) (j : Fin 2) := if j = 0 then C t else C t + H t
    let A t j := 1 + (J t).transpose * C' t j
    let K t j := C' t j * (A t j)⁻¹
    let site t j := fast + Matrix.of (fun i k => ∑ u, ∑ v, B t i u * K t j u v * W t k v)
    let Y t x := finiteVolumeShellMoment fast LinearMap.id
      (firstStepGaussianLinearGeneratorMap (B t) (W t)) (Z x) * bilinearExp (m t) (J t)
    let Q t x := finiteVolumeShellMoment (C t) LinearMap.id LinearMap.id (Y t x)
    let ratio t x := gaussianCovarianceFunctional (H t)
      (IsNilpotent.exp (finiteVolumeConnectedInteraction
        ((grassmannScalarPart (m t) (Q t x))⁻¹ • Q t x)))
    let f (j : Fin 2) (x : X) := gaussianCovarianceFunctional (G j) (Z x)
    let centered (p : X → ℂ) := fun x => Complex.log (p x / p x₀)
    let read (p : X → ℂ) := ((q+1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (q+1) (centered p) x₀ v
    (∀ᶠ t in F, ∀ j, (A t j).det ≠ 0) →
    (∀ j i k, Tendsto (fun t => site t j i k) F (𝓝 (G j i k))) →
    (∀ j, f j x₀ ≠ 0) →
    Tendsto (fun t => read (ratio t)) F (𝓝 (read (f 1) - read (f 0))) := by
  intro C' A K site Y Q ratio f centered read hdet hC hbase
  let P (t : I) (j : Fin 2) (x : X) := gaussianCovarianceFunctional (site t j) (Z x)
  have hA (t : I) (j : Fin 2) : AnalyticAt ℂ (P t j) x₀ :=
    ((gaussianCovarianceFunctional (site t j)).toContinuousLinearMap.analyticAt _).comp hZ
  have hn (j : Fin 2) : ∀ᶠ t in F, P t j x₀ ≠ 0 :=
    (firstBulkGaussian_tendsto_of_covariance (fun t => site t j) (G j)
      (hC j) (Z x₀)).eventually_ne (hbase j)
  have hlim : Tendsto (fun t => read (P t 1) - read (P t 0)) F (𝓝 (read (f 1) - read (f 0))) :=
    vacuumPlanarWindow_wordReadout_tendsto_of_covariance F site G hC Z x₀ hZ hbase q v
  apply hlim.congr'
  filter_upwards [hdet, hn 0, hn 1] with t hd h₀ h₁
  have hN (j : Fin 2) : P t j x₀ ≠ 0 := by fin_cases j <;> assumption
  have he := vacuumPlanarSpatialGerm_eq_absorbed_of_nonzero x₀ fast (B t) (W t)
    (C t) (H t) (J t) Z hEven hd (fun j => (hA t j).continuousAt) hN
  change centered (ratio t) =ᶠ[𝓝 x₀] (fun x => centered (P t 1) x - centered (P t 0) x) at he
  have hAn (j : Fin 2) : ContDiffAt ℂ (q+1 : ℕ) (centered (P t j)) x₀ := by
    have hDiv : AnalyticAt ℂ (fun x => P t j x / P t j x₀) x₀ := (hA t j).div_const
    exact (hDiv.clog (by simpa only [div_self (hN j)] using Complex.one_mem_slitPlane)).contDiffAt
  have hDiff := DFunLike.congr_fun ((he.iteratedFDeriv (𝕜 := ℂ) (q+1)).eq_of_nhds) v
  have hSub :
      iteratedFDeriv ℂ (q+1) (fun x => centered (P t 1) x - centered (P t 0) x) x₀ v =
        iteratedFDeriv ℂ (q+1) (centered (P t 1)) x₀ v -
          iteratedFDeriv ℂ (q+1) (centered (P t 0)) x₀ v :=
    DFunLike.congr_fun (iteratedFDeriv_sub_apply (hAn 1) (hAn 0)) v
  unfold read
  rw [hDiff,hSub,mul_sub]

end TiltedIsing.Impl.RG.Packet3

