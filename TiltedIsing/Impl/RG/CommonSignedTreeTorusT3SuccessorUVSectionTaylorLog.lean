-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFormalLog
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Taylor evaluation of the normalized finite logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann PowerSeries
open scoped ContDiff FirstSourceGaussianBanach Topology

noncomputable local instance sectionTaylorTopologicalRing (d : ℕ) : IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance sectionTaylorContinuousSMul (d : ℕ) : ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

private noncomputable def sectionTaylor {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (f : ℂ → B) : PowerSeries B :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0

private theorem sectionTaylor_mul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {f g : ℂ → B} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    sectionTaylor (fun z => f z * g z) = sectionTaylor f * sectionTaylor g := by
  ext n
  simp only [sectionTaylor, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n-i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hscale : (n.factorial : ℂ)⁻¹ * (n.choose i : ℂ) =
      (i.factorial : ℂ)⁻¹ * ((n-i).factorial : ℂ)⁻¹ := by
    field_simp [Nat.factorial_ne_zero]
    exact hchoose
  have hcast : (n.choose i : B) = algebraMap ℂ B (n.choose i : ℂ) := by simp
  rw [hcast, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, smul_smul]
  rw [hscale]
  exact mul_smul_mul_comm _ _ _ _

private theorem sectionTaylor_one {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] :
    sectionTaylor (fun _ => (1 : B)) = 1 := by
  ext n
  by_cases hn : n = 0 <;> simp [sectionTaylor, PowerSeries.coeff_one, iteratedDeriv_const, hn]

private theorem sectionTaylor_pow {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {f : ℂ → B} (hf : AnalyticAt ℂ f 0) (r : ℕ) :
    sectionTaylor (fun z => f z ^ r) = sectionTaylor f ^ r := by
  induction r with
  | zero => simpa only [pow_zero] using sectionTaylor_one (B := B)
  | succ r ih =>
    simp only [pow_succ, sectionTaylor_mul (hf.fun_pow r) hf, ih]

private theorem sectionTaylor_map {B B' : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedRing B'] [NormedAlgebra ℂ B'] [CompleteSpace B] (π : B →ₐ[ℂ] B') (hπ : Continuous π)
    {f : ℂ → B} (hf : AnalyticAt ℂ f 0) :
    sectionTaylor (fun z => π (f z)) = PowerSeries.map π.toRingHom (sectionTaylor f) := by
  let P : B →L[ℂ] B' := ⟨π.toLinearMap, hπ⟩
  ext n
  simp only [sectionTaylor, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  have hD := P.iteratedFDeriv_comp_left
    (show ContDiffAt ℂ (n : ℕ∞ω) f 0 from hf.contDiffAt) (i := n) le_rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg ((n.factorial : ℂ)⁻¹ • ·)
    (congrArg (fun M : (ℂ [×n]→L[ℂ] B') => M (fun _ => 1)) hD)

private theorem sectionTaylor_connected {n : ℕ} {f : ℂ → Algebra n}
    (hf : AnalyticAt ℂ f 0) :
    sectionTaylor (fun z => finiteVolumeConnectedInteraction (f z)) =
      ∑ r ∈ (Finset.range ((Finset.univ : Finset (Finset (Fin (2*n)))).card + 1)).erase 0,
        (((-1 : ℂ) ^ (r-1)) / (r : ℂ)) • (sectionTaylor f - 1)^r := by
  let S := (Finset.range ((Finset.univ : Finset (Finset (Fin (2*n)))).card + 1)).erase 0
  let c (r : ℕ) := (((-1 : ℂ) ^ (r-1)) / (r : ℂ))
  let h (z : ℂ) := f z - 1
  have hh : AnalyticAt ℂ h 0 := hf.sub analyticAt_const
  have hSub : sectionTaylor h = sectionTaylor f - 1 := by
    calc
      _ = sectionTaylor f - sectionTaylor (fun _ : ℂ => (1 : Algebra n)) := by
        ext k
        simp only [sectionTaylor, map_sub, PowerSeries.coeff_mk, h]
        have hD := iteratedDeriv_fun_sub (n := k) (x := (0 : ℂ))
          (f := f) (g := fun _ : ℂ => (1 : Algebra n)) hf.contDiffAt contDiffAt_const
        exact (congrArg (fun v : Algebra n => (k.factorial : ℂ)⁻¹ • v) hD).trans
          (smul_sub _ _ _)
      _ = _ := congrArg (sectionTaylor f - ·) (sectionTaylor_one (B := Algebra n))
  change sectionTaylor (fun z => ∑ r ∈ S, c r • h z ^ r) = ∑ r ∈ S, c r • (sectionTaylor f - 1)^r
  rw [← hSub]
  ext k
  simp only [sectionTaylor, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_smul]
  let row (r : ℕ) (z : ℂ) := c r • h z ^ r
  have hRow (r : ℕ) : AnalyticAt ℂ (row r) 0 := by
    apply ((analyticAt_const (v := algebraMap ℂ (Algebra n) (c r))).fun_mul
      (hh.fun_pow r)).congr (Eventually.of_forall fun z => ?_)
    change algebraMap ℂ (Algebra n) (c r) * h z ^ r = c r • h z ^ r
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hDeriv := iteratedDeriv_fun_sum (I := S) (f := row) (n := k) (x := (0 : ℂ))
    (fun r _ => (hRow r).contDiffAt)
  calc
    _ = (k.factorial : ℂ)⁻¹ • ∑ r ∈ S, iteratedDeriv k (row r) 0 :=
      congrArg (fun v : Algebra n => (k.factorial : ℂ)⁻¹ • v) hDeriv
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro r _
      have hPow := congrArg (PowerSeries.coeff k) (sectionTaylor_pow hh r)
      simp only [sectionTaylor, PowerSeries.coeff_mk] at hPow
      let b : Algebra n := algebraMap ℂ (Algebra n) (c r)
      have hb (x : Algebra n) : b * x = c r • x := by
        change algebraMap ℂ (Algebra n) (c r) * x = c r • x
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hScale : iteratedDeriv k (row r) 0 = c r • iteratedDeriv k (fun z => h z ^ r) 0 := by
        have hrow : row r = (b * (fun z : ℂ => h z ^ r) ·) := funext fun z => (hb _).symm
        calc
          _ = iteratedDeriv k (b * (fun z : ℂ => h z ^ r) ·) 0 :=
            congrArg (fun g : ℂ → Algebra n => iteratedDeriv k g 0) hrow
          _ = b * iteratedDeriv k (fun z => h z ^ r) 0 :=
            iteratedDeriv_const_mul b (hh.fun_pow r).contDiffAt
          _ = _ := hb _
      calc
        _ = (k.factorial : ℂ)⁻¹ • (c r • iteratedDeriv k (fun z => h z ^ r) 0) :=
          congrArg (fun v : Algebra n => (k.factorial : ℂ)⁻¹ • v) hScale
        _ = c r • ((k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun z => h z ^ r) 0) := by
          rw [smul_smul, smul_smul]
          exact congrArg (fun a : ℂ => a • iteratedDeriv k (fun z => h z ^ r) 0)
            (mul_comm (k.factorial : ℂ)⁻¹ (c r))
        _ = _ := congrArg (c r • ·) hPow

/-- Along an analytic activity line based at the unit, removing the
augmentation before taking the finite exterior logarithm gives exactly
the centered formal connected coefficients. Each derivative is divided
by its activity factorial. -/
theorem uvSection_normalizedLog_radialTaylor
    {n : ℕ} (Z : ℂ → Algebra n) (hZ : AnalyticAt ℂ Z 0) (hZ₀ : Z 0 = 1)
    (k : ℕ) :
    let a := grassmannScalarPart n
    let f := PowerSeries.mk (fun j => (j.factorial : ℂ)⁻¹ • iteratedDeriv j Z 0)
    let c := firstSourceOrdinaryLogCoefficient f k
    (k.factorial : ℂ)⁻¹ • iteratedDeriv k
      (fun z => finiteVolumeConnectedInteraction ((a (Z z))⁻¹ • Z z)) 0 =
      c - a c • 1 := by
  intro a f c
  let ε : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  let π : Algebra n →ₐ[ℂ] Algebra n := (Algebra.ofId ℂ (Algebra n)).comp ε
  have hπ (v w : Algebra n) : Commute (π v) w := by
    change Commute (algebraMap ℂ (Algebra n) (ε v)) w
    exact Algebra.commutes _ _
  have hπ' (Y : Algebra n) : π Y = a Y • 1 := by
    change algebraMap ℂ (Algebra n) (ε Y) = a Y • 1
    rw [Algebra.algebraMap_eq_smul_one]
    change ε Y • (1 : Algebra n) = grassmannScalarPart n Y • 1
    rw [grassmannScalarPart_eq_augmentation]
    rfl
  let L := firstSourceOrdinaryLogSeries f
  let M := PowerSeries.map π.toRingHom L
  let N := vacuumPlanarSpatial_activityExp (-M) * f
  let U (z : ℂ) := (a (Z z))⁻¹ • Z z
  have hf : PowerSeries.coeff 0 f = 1 := by
    simp only [f, PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero, hZ₀]
  have ha : AnalyticAt ℂ (fun z => a (Z z)) 0 := (a.toContinuousLinearMap.analyticAt _).comp hZ
  have ha₀ : a (Z 0) = 1 := by rw [hZ₀]; exact referenceUV_scalarPart_one n
  let scalar : ℂ →L[ℂ] Algebra n := (Algebra.linearMap ℂ (Algebra n)).toContinuousLinearMap
  have hU : AnalyticAt ℂ U 0 := by
    have h := ((scalar.analyticAt _).comp (ha.inv (ha₀.trans_ne one_ne_zero))).fun_mul hZ
    apply h.congr (Eventually.of_forall fun z => ?_)
    change algebraMap ℂ (Algebra n) (a (Z z))⁻¹ * Z z = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hAnalyticπ : AnalyticAt ℂ (fun z => π (Z z)) 0 :=
    (π.toLinearMap.toContinuousLinearMap.analyticAt _).comp hZ
  have hGerm : (fun z => π (Z z) * U z) =ᶠ[𝓝 0] Z := by
    filter_upwards [ha.continuousAt.eventually_ne (ha₀.trans_ne one_ne_zero)] with z hz
    change π (Z z) * ((a (Z z))⁻¹ • Z z) = Z z
    rw [hπ', smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hTaylorProduct : PowerSeries.map π.toRingHom f * sectionTaylor U = f := by
    have hMap : sectionTaylor (fun z => π (Z z)) = PowerSeries.map π.toRingHom f :=
      sectionTaylor_map π π.toLinearMap.continuous_of_finiteDimensional hZ
    calc
      _ = sectionTaylor (fun z => π (Z z)) * sectionTaylor U :=
        congrArg (· * sectionTaylor U) hMap.symm
      _ = sectionTaylor (fun z => π (Z z) * U z) := (sectionTaylor_mul hAnalyticπ hU).symm
      _ = f := by
        ext j
        simp only [sectionTaylor, f, PowerSeries.coeff_mk, hGerm.iteratedDeriv_eq]
        rfl
  have hFormal := physicalActivity_centeredLog_eq_normalized π hπ f hf
  change PowerSeries.coeff 0 N = 1 ∧ firstSourceOrdinaryLogSeries N = L - M at hFormal
  have hFProduct : PowerSeries.map π.toRingHom f * N = f := by
    have hExp : vacuumPlanarSpatial_activityExp (L - M) = N := by
      rw [← hFormal.2, vacuumPlanarSpatial_activityExp_logSeries N hFormal.1]
    exact (congrArg (PowerSeries.map π.toRingHom f * ·) hExp).symm.trans
      (vacuumPlanarSpatial_activityExp_centered_factor π hπ f hf)
  let s := PowerSeries.map π.toRingHom f
  have hs : PowerSeries.constantCoeff s = (1 : Units (Algebra n)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, hf, map_one]
    rfl
  have hTU : sectionTaylor U = N := by
    have hInv := PowerSeries.invOfUnit_mul s 1 hs
    calc
      _ = (PowerSeries.invOfUnit s 1 * s) * sectionTaylor U := by rw [hInv, one_mul]
      _ = (PowerSeries.invOfUnit s 1 * s) * N := by rw [mul_assoc, mul_assoc, hTaylorProduct, hFProduct]
      _ = _ := by rw [hInv, one_mul]
  have hLog := sectionTaylor_connected hU
  rw [hTU, ← uvSection_formalConnected_eq_centeredOrders f hf] at hLog
  have hCoeff := congrArg (PowerSeries.coeff k) hLog
  change PowerSeries.coeff k (sectionTaylor (fun z => finiteVolumeConnectedInteraction (U z))) =
    PowerSeries.coeff k (L - M) at hCoeff
  rw [map_sub, show M = PowerSeries.map π.toRingHom L from rfl, PowerSeries.coeff_map] at hCoeff
  simp only [sectionTaylor, L, firstSourceOrdinaryLogSeries, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hCoeff
  change (k.factorial : ℂ)⁻¹ • iteratedDeriv k (fun z => finiteVolumeConnectedInteraction (U z)) 0 =
    c - π c at hCoeff
  rw [hπ'] at hCoeff
  exact hCoeff

end TiltedIsing.Impl.RG.Packet3
