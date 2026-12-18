-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.FreeCurrents
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Individual free-current cycles

Analytic infrastructure for the per-cycle assertion in the proof of Lemma 5.55 [`lem:reference-density-gaussian`],
§5.7.3 [`sec:height-gaussianity`]. Deleting any edge of a full cycle gives independent
relative coordinates, together with one absolute position coordinate.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set

namespace TiltedIsing.Impl.Height

/-- Coordinates of the spanning path obtained by deleting the edge at `a` from `σ`.
The deleted edge is replaced by the absolute position of its initial vertex.
This is the anchored-coordinate construction of §5.7.3 [`sec:height-gaussianity`]. -/
noncomputable def freeCycleTreeMap {m : ℕ} (σ : Equiv.Perm (Fin m))
    (a : Fin m) : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun x i := if i = a then x a else x i - x (σ i)
  map_add' x y := by
    ext i
    by_cases hi : i = a <;> simp [hi] <;> ring
  map_smul' r x := by
    ext i
    by_cases hi : i = a <;> simp [hi, smul_sub]

/-- A full cycle has no fixed vertex. -/
theorem freeCycle_no_fixed {m : ℕ} (σ : Equiv.Perm (Fin m))
    (hfull : σ.support = Finset.univ) (i : Fin m) : σ i ≠ i := by
  have hi : i ∈ σ.support := hfull ▸ Finset.mem_univ i
  exact Equiv.Perm.mem_support.mp hi

/-- Removing one edge from a full cycle leaves independent relative coordinates.
No choice of ordering of the cycle is needed. -/
theorem freeCycleTreeMap_injective {m : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) (a : Fin m) :
    Function.Injective (freeCycleTreeMap σ a) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have hx0 : freeCycleTreeMap σ a x = 0 := hx
  have ha : x a = 0 := by
    simpa [freeCycleTreeMap] using congrFun hx0 a
  have he (i : Fin m) (hi : i ≠ a) : x i - x (σ i) = 0 := by
    simpa [freeCycleTreeMap, hi] using congrFun hx0 i
  have hsum : (∑ i, (x i - x (σ i))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ x, sub_self]
  have hea : x a - x (σ a) = 0 := by
    have hz : (∑ i ∈ Finset.univ.erase a, (x i - x (σ i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact he i (Finset.ne_of_mem_erase hi)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hz, add_zero] at hsum
    exact hsum
  have hall (i : Fin m) : x (σ i) = x i := by
    apply (sub_eq_zero.mp _).symm
    by_cases hi : i = a
    · simpa [hi] using hea
    · exact he i hi
  have hpow (n : ℕ) : x ((σ ^ n) a) = 0 := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      simpa [pow_succ', Equiv.Perm.mul_apply, hall] using ih
  ext i
  obtain ⟨n, hn⟩ := hσ.exists_pow_eq (freeCycle_no_fixed σ hfull a)
    (freeCycle_no_fixed σ hfull i)
  simpa [hn] using hpow n

/-- The real-linear coordinate isomorphism obtained by anchoring one vertex and deleting
one cycle edge (§5.7.3 [`sec:height-gaussianity`]). -/
noncomputable def freeCycleTreeEquiv {m : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) (a : Fin m) :
    (Fin m → ℂ) ≃ₗ[ℝ] (Fin m → ℂ) :=
  LinearEquiv.ofBijective (freeCycleTreeMap σ a)
    ⟨freeCycleTreeMap_injective σ hσ hfull a,
      LinearMap.injective_iff_surjective.mp (freeCycleTreeMap_injective σ hσ hfull a)⟩

/-- Invertible real-linear changes of all position coordinates preserve local
integrability. Haar uniqueness accounts for the Jacobian, which need not be one. -/
theorem freeCycle_locallyIntegrable_comp_equiv {m : ℕ}
    {f : (Fin m → ℂ) → ℝ} (hf : LocallyIntegrable f volume)
    (e : (Fin m → ℂ) ≃ₗ[ℝ] (Fin m → ℂ)) :
    LocallyIntegrable (fun x => f (e x)) volume := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  let e' := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hint := hf (e '' K) (hK.image e.toContinuousLinearEquiv.continuous)
  letI : (volume.map e).IsAddHaarMeasure :=
    e.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have hint' : IntegrableOn f (e '' K) (volume.map e) := by
    rw [Measure.isAddLeftInvariant_eq_smul (volume.map e) volume]
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact hint.smul_measure_nnreal
  have h := (integrableOn_map_equiv e').mp hint'
  have heK : e ⁻¹' (e '' K) = K := e.injective.preimage_image K
  simpa [e', Function.comp_def, heK] using h

/-- Products of one-coordinate locally integrable functions remain locally integrable
on the full position space. -/
theorem freeCycle_locallyIntegrable_coordinate_prod {m : ℕ} (f : Fin m → ℂ → ℝ)
    (hf : ∀ i, LocallyIntegrable (f i) volume) :
    LocallyIntegrable (fun x : Fin m → ℂ => ∏ i, f i (x i)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let s : Fin m → Set ℂ := fun i => (fun x : Fin m → ℂ => x i) '' K
  have hs (i : Fin m) : IsCompact (s i) := hK.image (continuous_apply i)
  have hfi (i : Fin m) : Integrable (f i) (volume.restrict (s i)) :=
    (hf i).integrableOn_isCompact (hs i)
  have hprod := Integrable.fintype_prod hfi
  rw [← Measure.restrict_pi_pi] at hprod
  change IntegrableOn (fun x : Fin m → ℂ => ∏ i, f i (x i)) (Set.univ.pi s) _ at hprod
  exact hprod.mono_set (by
    intro x hx
    exact fun i _ => ⟨x, hx, rfl⟩)

/-- The truncated singularity used by Young/Hölder in §5.7.3 [`sec:height-gaussianity`] is integrable
to every power strictly below the real dimension two. This statement uses the power
itself, before truncation, and therefore also gives its local integrability. -/
theorem freeCycle_locallyIntegrable_norm_rpow (q : ℝ) (hq : q < 2) :
    LocallyIntegrable (fun z : ℂ => ‖z‖ ^ (-q)) volume := by
  apply locallyIntegrable_of_norm_le_rpow (by simp) (C := 1) (α := q)
  · simpa using hq
  · filter_upwards with z
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  · exact ((measurable_norm.pow measurable_const)).aestronglyMeasurable

/-- Every spanning path obtained from a full cycle has an integrable product of inverse
distance powers of order less than two. This handles all partial collisions of that path. -/
theorem freeCycleTree_locallyIntegrable {m : ℕ} (σ : Equiv.Perm (Fin m))
    (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) (a : Fin m)
    (q : ℝ) (hq : q < 2) :
    LocallyIntegrable (fun x : Fin m → ℂ =>
      ∏ i, if i = a then 1 else ‖x i - x (σ i)‖ ^ (-q)) volume := by
  classical
  let f : Fin m → ℂ → ℝ := fun i z => if i = a then 1 else ‖z‖ ^ (-q)
  have hf (i : Fin m) : LocallyIntegrable (f i) volume := by
    by_cases hi : i = a
    · simpa [f, hi] using (continuous_const.locallyIntegrable :
        LocallyIntegrable (fun _ : ℂ => (1 : ℝ)) volume)
    · simpa [f, hi] using freeCycle_locallyIntegrable_norm_rpow q hq
  have h := freeCycle_locallyIntegrable_comp_equiv
    (freeCycle_locallyIntegrable_coordinate_prod f hf) (freeCycleTreeEquiv σ hσ hfull a)
  convert h using 1
  ext x
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = a <;> simp [f, freeCycleTreeEquiv, freeCycleTreeMap, hi]

/-- The cycle envelope is bounded by the arithmetic mean of the spanning-path
envelopes at exponent `m/(m-1)`. This is the finite-dimensional Hölder estimate
underlying the Young/Hölder argument at §5.7.3 [`sec:height-gaussianity`]. -/
theorem freeCycle_envelope_le_tree_sum {m : ℕ} (hm : 3 ≤ m)
    (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∏ i, (r i)⁻¹) ≤
      ∑ a : Fin m, (1 / (m : ℝ)) *
        ∏ i : Fin m, if i = a then 1 else (r i) ^ (-(m : ℝ) / (m - 1 : ℝ)) := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1 : (m - 1 : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let T : Fin m → ℝ := fun a =>
    ∏ i : Fin m, if i = a then 1 else (r i) ^ (-(m : ℝ) / (m - 1 : ℝ))
  have hT (a : Fin m) : 0 ≤ T a := by
    dsimp only [T]
    apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (hr i) _
  have hgeom := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin m => 1 / (m : ℝ)) T (by
      intros
      exact one_div_nonneg.mpr (Nat.cast_nonneg m))
    (by simp [hm0]) (by intro i _; exact hT i)
  have hterm (a : Fin m) : T a ^ (1 / (m : ℝ)) =
      ∏ i : Fin m, if i = a then 1 else (r i) ^ (-1 / (m - 1 : ℝ)) := by
    change (∏ i : Fin m, if i = a then 1 else
      (r i) ^ (-(m : ℝ) / (m - 1 : ℝ))) ^ (1 / (m : ℝ)) = _
    rw [← Real.finsetProd_rpow _ _ (by
      intro i _
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (hr i) _)]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = a
    · simp [hi]
    · simp only [hi, ↓reduceIte, ← Real.rpow_mul (hr i)]
      congr 1
      field_simp
  have hgeomprod : (∏ a : Fin m, T a ^ (1 / (m : ℝ))) = ∏ i, (r i)⁻¹ := by
    simp_rw [hterm]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    have hprod : (∏ a : Fin m, if i = a then (1 : ℝ)
        else (r i) ^ (-1 / (m - 1 : ℝ))) =
        ((r i) ^ (-1 / (m - 1 : ℝ))) ^ (m - 1) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [ite_true, mul_one]
      rw [Finset.prod_congr rfl (fun a ha =>
        if_neg (Finset.ne_of_mem_erase ha).symm)]
      simp
    rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (hr i)]
    have hexp : -1 / (m - 1 : ℝ) * ((m - 1 : ℕ) : ℝ) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      field_simp
    rw [hexp, Real.rpow_neg_one]
  rw [hgeomprod] at hgeom
  exact hgeom

/-- The absolute cycle envelope from §5.7.3 [`sec:height-gaussianity`], on the full position carrier.
Reciprocals have their usual totalized value on collision diagonals. -/
noncomputable def freeDensityCycleEnvelope {m : ℕ} (x : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) : ℝ := ∏ i, ‖x i - x (σ i)‖⁻¹

/-- Per-cycle local integrability of the inverse-distance envelope. In particular this
estimate holds in neighbourhoods of simultaneous and partial collisions. -/
theorem freeDensityCycleEnvelope_locallyIntegrable {m : ℕ} (hm : 3 ≤ m)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) :
    LocallyIntegrable (fun x : Fin m → ℂ => freeDensityCycleEnvelope x σ) volume := by
  classical
  let q : ℝ := (m : ℝ) / (m - 1 : ℝ)
  have hq : q < 2 := by
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < m - 1)).mpr
    linarith
  let T : Fin m → (Fin m → ℂ) → ℝ := fun a x =>
    (1 / (m : ℝ)) * ∏ i, if i = a then 1 else ‖x i - x (σ i)‖ ^ (-q)
  have hT (a : Fin m) : LocallyIntegrable (T a) volume := by
    have heq : T a = (1 / (m : ℝ)) • (fun x : Fin m → ℂ =>
        ∏ i, if i = a then 1 else ‖x i - x (σ i)‖ ^ (-q)) := by
      funext x
      rfl
    rw [heq]
    exact (freeCycleTree_locallyIntegrable σ hσ hfull a q hq).smul (1 / (m : ℝ))
  have hsum := locallyIntegrable_finsetSum Finset.univ (fun a _ => hT a)
  apply hsum.mono
  · exact (Finset.measurable_fun_prod _ (fun i _ =>
      ((measurable_pi_apply i).sub (measurable_pi_apply (σ i))).norm.inv)).aestronglyMeasurable
  · filter_upwards with x
    have henv : 0 ≤ freeDensityCycleEnvelope x σ := by
      exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (norm_nonneg _))
    have hsum0 : 0 ≤ ∑ a, T a x := by
      apply Finset.sum_nonneg
      intro a _
      apply mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m))
      apply Finset.prod_nonneg
      intro i _
      split_ifs <;> positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg henv, abs_of_nonneg hsum0]
    simpa [freeDensityCycleEnvelope, T, q, neg_div] using
      freeCycle_envelope_le_tree_sum hm (fun i => ‖x i - x (σ i)‖)
        (fun i => norm_nonneg _)

/-- Per-cycle local integrability in adapted complex coordinates, §5.7.3 [`sec:height-gaussianity`].
The proof controls each summand before taking the connected-cycle sum. -/
theorem freeDensityCycle_locallyIntegrable {m : ℕ} (hm : 3 ≤ m)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) :
    LocallyIntegrable (fun x : Fin m → ℂ => freeDensityCycle x σ) volume := by
  apply (freeDensityCycleEnvelope_locallyIntegrable hm σ hσ hfull).mono
  · exact (Finset.measurable_fun_prod _ (fun i _ =>
      ((measurable_pi_apply i).sub (measurable_pi_apply (σ i))).inv)).aestronglyMeasurable
  · filter_upwards with x
    simp [freeDensityCycle, freeDensityCycleEnvelope, norm_prod, norm_inv,
      Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg
        (fun i _ => inv_nonneg.mpr (norm_nonneg (x i - x (σ i)))))]

/-- Local integrability transports from adapted complex positions back to physical
Euclidean positions under every real-linear adapted coordinate isomorphism. -/
theorem freeCycle_locallyIntegrable_comp_adapted {m : ℕ}
    {f : (Fin m → ℂ) → ℂ} (hf : LocallyIntegrable f volume)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ) :
    LocallyIntegrable (fun x : Fin m → EuclideanSpace ℝ (Fin 2) =>
      f (fun i => L (x i))) volume := by
  let e : (Fin m → EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin m → ℂ) :=
    LinearEquiv.piCongrRight (fun _ => L)
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  let e' := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hint := hf (e '' K) (hK.image e.toContinuousLinearEquiv.continuous)
  letI : (volume.map e).IsAddHaarMeasure :=
    e.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  have hint' : IntegrableOn f (e '' K) (volume.map e) := by
    rw [Measure.isAddLeftInvariant_eq_smul (volume.map e) volume]
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact hint.smul_measure_nnreal
  have h := (integrableOn_map_equiv e').mp hint'
  have heK : e ⁻¹' (e '' K) = K := e.injective.preimage_image K
  change IntegrableOn (fun x => f (e x)) (e ⁻¹' (e '' K)) volume at h
  rw [heK] at h
  exact h

/-- Part A of the free-currents collision estimate (§5.7.3 [`sec:height-gaussianity`]), for every
adapted real-linear isomorphism and every full cycle, on the physical Euclidean carrier. -/
theorem freeDensityCycle_adapted_locallyIntegrable {m : ℕ} (hm : 3 ≤ m)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ) :
    LocallyIntegrable (fun x : Fin m → EuclideanSpace ℝ (Fin 2) =>
      ∏ i, (L (x i) - L (x (σ i)))⁻¹) volume :=
  freeCycle_locallyIntegrable_comp_adapted
    (freeDensityCycle_locallyIntegrable hm σ hσ hfull) L

/-- Each individual free-cycle distribution is a finite Bochner integral on continuous
compactly supported tests. This is a consequence of the per-cycle estimate, including at
the collision diagonals, rather than a convention for a summed representative. -/
theorem freeDensityCycle_test_integrable {m : ℕ} (hm : 3 ≤ m)
    (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) (hfull : σ.support = Finset.univ)
    (φ : (Fin m → ℂ) → ℂ) (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x => freeDensityCycle x σ * φ x) volume := by
  simpa only [smul_eq_mul] using
    (freeDensityCycle_locallyIntegrable hm σ hσ hfull).integrable_smul_right_of_hasCompactSupport
      hφ hcφ

end TiltedIsing.Impl.Height
