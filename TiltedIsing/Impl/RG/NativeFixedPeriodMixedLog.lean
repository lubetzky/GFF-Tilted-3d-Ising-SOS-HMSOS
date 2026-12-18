-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.NativeFixedPeriodFiniteLogCalculus
import TiltedIsing.Impl.RG.GaussianUVYStep1MarkedReadouts
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-! # Mixed logarithms of finite affine source partitions -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

private theorem packet9_logOnePlus_taylor (m : ℕ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      (fun z : ℂ => Complex.log (1 + z)) =ᶠ[𝓝 0]
        fun z => (∑ r ∈ (Finset.range (m + 1)).erase 0,
          (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) * z ^ r) + R z * z ^ (m + 1) := by
  let f : ℂ → ℂ := fun z => Complex.log (1 + z)
  have ha : AnalyticAt ℂ f 0 := hasFPowerSeriesAt_clog_one_add.analyticAt
  obtain ⟨R, hR, hEq⟩ := ha.exists_eventuallyEq_sum_add_pow_mul (m + 1)
  refine ⟨R, hR, hEq.mono fun z hz => ?_⟩
  have hzero : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  rw [← Finset.sum_erase_add _ _ hzero] at hz
  simp only [iteratedDeriv_zero, f, pow_zero, add_zero, Complex.log_one, mul_zero,
    smul_eq_mul, mul_comm (z ^ (m + 1))] at hz
  dsimp only
  rw [hz]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp hr).1
  rw [iteratedDeriv_comp_const_add]
  simp only [add_zero, iteratedDeriv_succ_log Complex.one_mem_slitPlane,
    one_zpow, mul_one, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [show (s.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero s]

private theorem packet9_filterMap_product
    {A : Type*} [CommMonoid A] {ι : Type*} [DecidableEq ι]
    {m : ℕ} (owner : Fin m → ι) (j : ι) (a : Fin m → A) :
    ((sourceAllocatedDirections owner a j)).prod =
      ∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => owner i = j), a i := by
  classical
  rw [Finset.prod_filter]
  rw [← List.prod_ofFn]
  induction m with
  | zero => simp [sourceAllocatedDirections]
  | succ m ih =>
    have htail := ih (Fin.tail owner) (Fin.tail a)
    simp only [sourceAllocatedDirections, Fin.tail] at htail
    by_cases hj : owner 0 = j <;>
      simp [sourceAllocatedDirections, List.ofFn_succ, hj, htail] <;> rfl

/-- For a finite affine exponential, block derivatives in distinct source
coordinates give the normalized moments of the corresponding insertions.
The mixed logarithm is their terminal labeled coefficient. -/
theorem packet9_mixedAffineExpLog_eq_terminalCoefficient
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {m : ℕ} (hm : 0 < m) (E : A →L[ℂ] ℂ) (V : A) (F : (Fin m → ℂ) →L[ℂ] A)
    (hZ : E (NormedSpace.exp V) ≠ 0) :
    let Z := E (NormedSpace.exp V)
    let M := fun S : Finset (Fin m) =>
      E (NormedSpace.exp V * ∏ i ∈ S, F (Pi.single i 1))
    iteratedFDeriv ℂ m (fun t => Complex.log (E (NormedSpace.exp (V + F t)) / Z)) 0
        (fun i : Fin m => Pi.single i 1) = referenceTorus_terminalCoefficient M Z := by
  classical
  dsimp only
  let Z := E (NormedSpace.exp V)
  let v : Fin m → (Fin m → ℂ) := fun i => Pi.single i 1
  let p : (Fin m → ℂ) → ℂ := fun t => E (NormedSpace.exp (V + F t))
  let h : (Fin m → ℂ) → ℂ := fun t => p t / Z - 1
  have hp (x : Fin m → ℂ) : AnalyticAt ℂ p x :=
    (E.analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
      (analyticAt_const.add (F.analyticAt x)))
  have hh (x : Fin m → ℂ) : AnalyticAt ℂ h x :=
    ((hp x).div_const (c := Z)).sub analyticAt_const
  have h0 : h 0 = 0 := by simp [h, p, Z, hZ]
  have hlog : (fun t => Complex.log (E (NormedSpace.exp (V + F t)) / Z)) =
      fun t => Complex.log (1 + h t) := by
    funext t
    congr 1
    change p t / Z = 1 + (p t / Z - 1)
    ring
  rw [hlog]
  obtain ⟨R, hR, hTaylor⟩ := packet9_logOnePlus_taylor m
  have htend : Tendsto h (𝓝 0) (𝓝 0) := h0 ▸ (hh 0).continuousAt
  have hRa : AnalyticAt ℂ (fun x => R (h x)) 0 :=
    (show AnalyticAt ℂ R (h 0) by rw [h0]; exact hR).comp (hh 0)
  refine packet9_finiteMixedLog_eq_terminalCoefficient_of_blockReadout
    m hm h (fun x => R (h x)) _ Z hZ (hh 0) hRa h0
    (hTaylor.comp_tendsto htend) v ?_
  intro r _ owner howner
  have hblock (j : Fin r) :
      Z * sourceDirectionalDerivative (sourceAllocatedDirections owner v j) h 0 =
        E (NormedSpace.exp V *
          ∏ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => owner i = j), F (v i)) := by
    let ds := sourceAllocatedDirections owner v j
    have hds : ds ≠ [] := by
      obtain ⟨i, hi⟩ := howner j
      intro hempty
      have hmem : v i ∈ ds := List.mem_filterMap.mpr
        ⟨(owner i, v i), List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [hi]⟩
      simp [hempty] at hmem
    have hj : 0 < ds.length := List.length_pos_iff_ne_nil.mpr hds
    let w : Fin ds.length → (Fin m → ℂ) := ds.get
    have hw : List.ofFn w = ds := List.ofFn_getElem
    change Z * sourceDirectionalDerivative ds h 0 = _
    rw [← hw, sourceDirectionalDerivative_ofFn (hh 0)]
    have hs : h = Z⁻¹ • p - fun _ => (1 : ℂ) := by
      funext x
      simp [h, div_eq_mul_inv, mul_comm]
    rw [hs, iteratedFDeriv_sub_apply
      (((hp 0).const_smul (c := Z⁻¹)).contDiffAt) analyticAt_const.contDiffAt,
      iteratedFDeriv_const_smul_apply ((hp 0).contDiffAt)]
    have hc : iteratedFDeriv ℂ ds.length (fun _ : Fin m → ℂ => (1 : ℂ)) 0 = 0 := by
      rw [iteratedFDeriv_const_of_ne hj.ne']
      rfl
    simp only [hc, sub_zero, smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
    change iteratedFDeriv ℂ ds.length (fun t => E (NormedSpace.exp (V + F t))) 0 w = _
    rw [P8Consult.affineExp, map_zero, add_zero, ← List.prod_ofFn]
    change E (NormedSpace.exp V * (List.ofFn ((F : _ → _) ∘ w)).prod) = _
    rw [← List.map_ofFn, hw]
    have hmap : ds.map F = sourceAllocatedDirections owner (fun i => F (v i)) j := by
      simp only [ds, sourceAllocatedDirections, List.map_filterMap]
      have hlist :
          (List.ofFn fun i => (owner i, F (v i))) =
            (List.ofFn fun i => (owner i, v i)).map (fun p => (p.1, F p.2)) := by
        simp only [List.map_ofFn, Function.comp_def]
      rw [hlist, List.filterMap_map]
      congr 1
      funext a
      by_cases hi : a.1 = j <;> simp [hi]
    rw [hmap, packet9_filterMap_product]
  calc
    _ = ∏ j : Fin r, Z * sourceDirectionalDerivative (sourceAllocatedDirections owner v j) h 0 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := Finset.prod_congr rfl fun j _ => hblock j

end TiltedIsing.Impl.RG.Weak51
