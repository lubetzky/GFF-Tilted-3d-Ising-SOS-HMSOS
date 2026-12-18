-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTaylorQuotient
public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
public import TiltedIsing.Impl.Reference.ReceivingSeries
public import TiltedIsing.Impl.RG.DressedReferenceParity
import TiltedIsing.Impl.RG.DressedReferenceScalar
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm

/-! # Taylor coefficients of finite Gaussian moments and the marked quotient -/

public section

open Filter PowerSeries
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock Packet7R1
open TiltedIsing.Impl.Grassmann

noncomputable local instance stagedMomentFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance stagedMomentNormed (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance stagedMomentScalarTower (m : ℕ) :
    IsScalarTower ℂ ℂ (Alg m) where
  smul_assoc r s x := by
    change (algebraMap ℂ (Alg m) (r * s)) * x =
      algebraMap ℂ (Alg m) r * (algebraMap ℂ (Alg m) s * x)
    rw [map_mul, mul_assoc]

noncomputable local instance stagedMomentAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

noncomputable local instance stagedMomentBoundedSMul (m : ℕ) : IsBoundedSMul ℂ (Alg m) :=
  IsBoundedSMul.of_norm_smul_le (firstSourceFiniteAlgebraNormedAlgebra (Alg m)).norm_smul_le

local instance stagedMomentTopAdd (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

noncomputable local instance stagedMomentComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

/-- The Taylor series of the finite Grassmann moment polynomial is its formal
moment series, including the coefficients beyond the nilpotence cutoff. -/
private theorem stagedTaylorSeries_expTrunc_moment_of_term {m : ℕ} (F : Alg m →ₗ[ℂ] Alg m)
    {X : Alg m} (hX : scalarPart X = 0)
    (hTerm : ∀ (n k : ℕ) (v : Alg m),
      iteratedDeriv n (fun z : ℂ => z ^ k • v) 0 =
        (if n = k then (k.factorial : ℂ) else 0) • v) :
    PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) •
      iteratedDeriv n (fun z : ℂ => F (expTrunc (z • X))) 0) =
      firstSourceExternalMomentSeries F X := by
  let b (k : ℕ) := ((k.factorial : ℂ)⁻¹) • F (X ^ k)
  let K := Finset.range (4 * m + 2)
  have hPoly : (fun z : ℂ => F (expTrunc (z • X))) =
      fun z => ∑ k ∈ K, z ^ k • b k := by
    funext z
    simp only [expTrunc, K, b, map_sum, map_smul, smul_pow]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have hDiff (n k : ℕ) : ContDiffAt ℂ n (fun z : ℂ => z ^ k • b k) 0 := by
    have hk : ContDiffAt ℂ n (fun z : ℂ => z ^ k) 0 := contDiffAt_id.pow k
    let A : ℂ →L[ℂ] Alg m := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (b k)
    exact A.contDiff.contDiffAt.comp 0 hk
  ext n
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  have hSum : iteratedDeriv n (fun z : ℂ => ∑ k ∈ K, z ^ k • b k) 0 =
      ∑ k ∈ K, iteratedDeriv n (fun z : ℂ => z ^ k • b k) 0 :=
    iteratedDeriv_fun_sum (fun k _ => hDiff n k)
  rw [hPoly, hSum]
  simp_rw [hTerm]
  by_cases hn : n ∈ K
  · rw [Finset.sum_eq_single n]
    · simp [b, smul_smul, Nat.factorial_ne_zero]
    · intro k _ hk
      simp [Ne.symm hk]
    · exact fun h => (h hn).elim
  · have hLarge : 4 * m + 2 ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    rw [Finset.sum_eq_zero, smul_zero, pow_eq_zero_of_scalarPart_eq_zero_of_le hX (by omega),
      map_zero, smul_zero]
    intro k hk
    have hne : n ≠ k := fun h => hn (h ▸ hk)
    simp [hne]

/-- The normalized Taylor coefficients of the finite integrated moment
are the formal moment coefficients in every order. -/
theorem stagedTaylorSeries_expTrunc_moment {m : ℕ} (F : Alg m →ₗ[ℂ] Alg m)
    {X : Alg m} (hX : scalarPart X = 0) :
    PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) •
      iteratedDeriv n (fun z : ℂ => F (expTrunc (z • X))) 0) =
      firstSourceExternalMomentSeries F X := by
  apply stagedTaylorSeries_expTrunc_moment_of_term F hX
  intro n k v
  let A : ℂ →L[ℂ] Alg m := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have hk : ContDiffAt ℂ n (fun z : ℂ => z ^ k) 0 := contDiffAt_id.pow k
  change iteratedDeriv n (A ∘ fun z : ℂ => z ^ k) 0 = _
  have h := A.iteratedFDeriv_comp_left hk (i := n) le_rfl
  have he : iteratedDeriv n (A ∘ fun z : ℂ => z ^ k) 0 =
      A (iteratedDeriv n (fun z : ℂ => z ^ k) 0) := by
    exact congrArg
      (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ) (Alg m) =>
        M (fun _ => 1)) h
  calc
    _ = A (iteratedDeriv n (fun z : ℂ => z ^ k) 0) := he
    _ = _ := by
      rw [iteratedDeriv_fun_pow_zero]
      simp only [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
      split <;> simp_all

/-- The finite inverse Gaussian moment times its single marked moment. -/
@[expose] noncomputable def stagedGaussianMarkedQuotient {m : ℕ}
    (C : Fin m → ℂ) (X J : Alg m) (z : ℂ) : Alg m :=
  let W := partialWick C (expTrunc (z • X))
  packet9ReferenceOrdinaryInverse W * partialWick C (expTrunc (z • X) * J)

private theorem stagedMoment_analyticAt_smul {m : ℕ} {z : ℂ}
    {f : ℂ → ℂ} {g : ℂ → Alg m} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun v => f v • g v) z := by
  have hMap := ((Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap.analyticAt (f z)).comp hf
  have hEq : ((Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap ∘ f) * g =
      (fun v => f v • g v) := by
    funext v
    simp only [Pi.mul_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Algebra.linearMap_apply, Algebra.smul_def]
  exact hEq ▸ hMap.mul hg

private theorem stagedMomentExp_analyticAt {m : ℕ} (X : Alg m) (z : ℂ) :
    AnalyticAt ℂ (fun v : ℂ => expTrunc (v • X)) z := by
  unfold expTrunc
  apply Finset.analyticAt_fun_sum
  intro k _
  exact stagedMoment_analyticAt_smul analyticAt_const
    ((stagedMoment_analyticAt_smul analyticAt_id analyticAt_const).pow k)

/-- The marked Gaussian quotient is analytic wherever its scalar vacuum is nonzero. -/
theorem stagedGaussianMarkedQuotient_analyticAt {m : ℕ}
    (C : Fin m → ℂ) (X J : Alg m) (z : ℂ)
    (hz : scalarPart (partialWick C (expTrunc (z • X))) ≠ 0) :
    AnalyticAt ℂ (stagedGaussianMarkedQuotient C X J) z := by
  let W (v : ℂ) := partialWick C (expTrunc (v • X))
  let S (v : ℂ) := scalarPart (W v)
  have hW : AnalyticAt ℂ W z :=
    ((partialWick C).toContinuousLinearMap.analyticAt _).comp (stagedMomentExp_analyticAt X z)
  have hS : AnalyticAt ℂ S z :=
    ((scalarPart (m := m)).toContinuousLinearMap.analyticAt _).comp hW
  have hInv : AnalyticAt ℂ (fun v => (S v)⁻¹) z := hS.inv hz
  have hBody : AnalyticAt ℂ (fun v => 1 - (S v)⁻¹ • W v) z :=
    analyticAt_const.sub (stagedMoment_analyticAt_smul hInv hW)
  have hM : AnalyticAt ℂ (fun v : ℂ => partialWick C (expTrunc (v • X) * J)) z :=
    ((partialWick C).toContinuousLinearMap.analyticAt _).comp
      ((stagedMomentExp_analyticAt X z).mul analyticAt_const)
  exact (stagedMoment_analyticAt_smul hInv (Finset.analyticAt_fun_sum _ fun k _ => hBody.pow k)).mul hM

/-- The local analytic quotient has exactly the formal marked coefficients
at the origin. The nilpotence cutoff supplies both moment Taylor series. -/
theorem stagedGaussianMarkedQuotient_taylor {m : ℕ}
    (C : Fin m → ℂ) (X J : Alg m) (hX : scalarPart X = 0) (n : ℕ) :
    iteratedDeriv n (stagedGaussianMarkedQuotient C X J) 0 =
      (n.factorial : ℂ) • coeff n (markedStepLogSeries (partialWick C) X J) := by
  let W (z : ℂ) := partialWick C (expTrunc (z • X))
  let M (z : ℂ) := partialWick C (expTrunc (z • X) * J)
  let Q := stagedGaussianMarkedQuotient C X J
  have hOne : W 0 = 1 := by simp [W, expTrunc_zero, partialWick_one]
  have hV : scalarPart (W 0) ≠ 0 := by simp [hOne, scalarPart_one]
  have hW : AnalyticAt ℂ W 0 :=
    ((partialWick C).toContinuousLinearMap.analyticAt _).comp (stagedMomentExp_analyticAt X 0)
  have hVac : ∀ᶠ z in 𝓝 (0 : ℂ), scalarPart (W z) ≠ 0 :=
    ((scalarPart (m := m)).toContinuousLinearMap.continuous.continuousAt.comp hW.continuousAt).eventually_ne hV
  have hProd : W * Q =ᶠ[𝓝 (0 : ℂ)] M := by
    filter_upwards [hVac] with z hz
    have hc : Commute (W z) (packet9ReferenceOrdinaryInverse (W z)) := by
      unfold packet9ReferenceOrdinaryInverse
      apply Commute.smul_right
      apply Commute.sum_right
      intro k _
      exact ((Commute.one_right (W z)).sub_right ((Commute.refl (W z)).smul_right _)).pow_right k
    rw [Pi.mul_apply]
    change W z * (packet9ReferenceOrdinaryInverse (W z) * M z) = M z
    rw [← mul_assoc, hc.eq, packet9ReferenceOrdinaryInverse_mul_of_nonzero (W z) hz, one_mul]
  have hQ := stagedGaussianMarkedQuotient_analyticAt C X J 0 hV
  have h := stagedTaylorSeries_eq_invOfUnit_mul hW hQ hOne hProd
  have hWSeries := stagedTaylorSeries_expTrunc_moment (partialWick C) hX
  have hMSeries := stagedTaylorSeries_expTrunc_moment
    ((partialWick C).comp (LinearMap.mulRight ℂ J)) hX
  change PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n Q 0) =
    (PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n W 0)).invOfUnit 1 *
      PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n M 0) at h
  change PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n W 0) = _ at hWSeries
  change PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • iteratedDeriv n M 0) = _ at hMSeries
  rw [hWSeries, hMSeries, ← markedStepMomentSeries, ← markedStepLogSeries] at h
  have hn := congrArg (coeff n) h
  rw [PowerSeries.coeff_mk] at hn
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he := congrArg (fun x : Alg m => (n.factorial : ℂ) • x) hn
  simpa only [smul_smul, mul_inv_cancel₀ hf, one_smul] using he

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
