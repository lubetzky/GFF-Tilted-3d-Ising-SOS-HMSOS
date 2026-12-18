-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityCentered
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.Grassmann.ExpAdd
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation

/-! # Exterior log-order bounds from scalar log-order bounds on a finite grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann
open scoped FirstSourceGaussianBanach

private theorem coeff_mul_norm_le {B : Type*} [NormedRing B]
    (f g : PowerSeries B) (M N : PowerSeries ℝ)
    (hf : ∀ d, ‖PowerSeries.coeff d f‖ ≤ PowerSeries.coeff d M)
    (hg : ∀ d, ‖PowerSeries.coeff d g‖ ≤ PowerSeries.coeff d N)
    (d : ℕ) : ‖PowerSeries.coeff d (f*g)‖ ≤ PowerSeries.coeff d (M*N) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  exact (norm_mul_le _ _).trans (mul_le_mul (hf _) (hg _) (norm_nonneg _)
    ((norm_nonneg _).trans (hf _)))

private theorem coeff_pow_norm_le {B : Type*} [NormedRing B] [NormOneClass B]
    (f : PowerSeries B) (M : PowerSeries ℝ)
    (hf : ∀ d, ‖PowerSeries.coeff d f‖ ≤ PowerSeries.coeff d M)
    (k d : ℕ) : ‖PowerSeries.coeff d (f^k)‖ ≤ PowerSeries.coeff d (M^k) := by
  induction k generalizing d with
  | zero => by_cases hd : d = 0 <;> simp [hd, PowerSeries.coeff_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeff_mul_norm_le _ _ _ _ ih hf d

private theorem activityExp_injective_of_zero {B : Type*} [Ring B] [Algebra ℂ B]
    {f g : PowerSeries B} (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0)
    (h : vacuumPlanarSpatial_activityExp f = vacuumPlanarSpatial_activityExp g) : f = g := by
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d; exact hf.trans hg.symm
    have hCoeff := congrArg (PowerSeries.coeff d) h
    simp only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk] at hCoeff
    have hOne : (1 : ℕ) ∈ Finset.range (d+1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_erase_add _ _ hOne, ← Finset.sum_erase_add _ _ hOne] at hCoeff
    have hOther (r : ℕ) (hr : r ≠ 1) :
        PowerSeries.coeff d (f^r) = PowerSeries.coeff d (g^r) := by
      cases r with
      | zero => simp
      | succ r =>
        have hr' : 0 < r := by omega
        rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rcases p with ⟨i,j⟩
        have hij : i + j = d :=
          (Finset.HasAntidiagonal.mem_antidiagonal (A := ℕ) (n := d) (a := (i,j))).mp hp
        by_cases hi : i = 0
        · simp [hi, hf, hg]
        by_cases hj : j = 0
        · rw [hj, vacuumPlanarSpatial_activityCoeff_pow_eq_zero f hf 0 r hr',
            vacuumPlanarSpatial_activityCoeff_pow_eq_zero g hg 0 r hr', mul_zero, mul_zero]
        rw [ih i (by omega)]
        exact congrArg (PowerSeries.coeff i g * ·)
          (firstSource_power_coeff_congr f g j (fun k hk => ih k (by omega)) r j le_rfl)
    have hErase :
        (∑ r ∈ (Finset.range (d+1)).erase 1, ((r.factorial : ℂ)⁻¹) •
          PowerSeries.coeff d (f^r)) =
        ∑ r ∈ (Finset.range (d+1)).erase 1, ((r.factorial : ℂ)⁻¹) • PowerSeries.coeff d (g^r) :=
      Finset.sum_congr rfl fun r hr => congrArg (_ • ·) (hOther r (Finset.mem_erase.mp hr).1)
    rw [hErase] at hCoeff
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] using
      add_left_cancel hCoeff

private theorem coeff_pow_eq_zero_of_augmentation {n : ℕ} (f : PowerSeries (Algebra n))
    (hf : ∀ d, ExteriorAlgebra.algebraMapInv (PowerSeries.coeff d f) = 0) :
    f^(2*n+1) = 0 := by
  open Reference.ExteriorNilpotent in
  have hMem (r d : ℕ) :
      PowerSeries.coeff d (f^r) ∈ augmentationFiltration ℂ (GeneratorSpace n) r := by
    induction r generalizing d with
    | zero =>
      by_cases hd : d = 0
      · simpa [hd, PowerSeries.coeff_one] using
          (one_mem_augmentationFiltration_zero (K := ℂ) (M := GeneratorSpace n))
      · simp [PowerSeries.coeff_one, hd]
    | succ r ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      apply Submodule.sum_mem
      intro p _
      exact augmentationFiltration_mul_le r 1
        (Submodule.mul_mem_mul (ih p.1) (mem_augmentationFiltration_one (hf p.2)))
  open Reference.ExteriorNilpotent in
  have hBot : augmentationFiltration ℂ (GeneratorSpace n) (2*n+1) = ⊥ := by
    apply augmentationFiltration_eq_bot
    simp [GeneratorSpace]
  ext d
  simpa only [map_zero, hBot, Submodule.mem_bot] using hMem (2*n+1) d

private theorem logSeries_eq_finite_of_nilpotent {B : Type*} [Ring B] [Algebra ℂ B]
    (f : PowerSeries B) (hf : PowerSeries.coeff 0 f = 1) {k : ℕ} (hk : (f-1)^k = 0) :
    firstSourceOrdinaryLogSeries f =
      ∑ r ∈ (Finset.range k).erase 0, (((-1 : ℂ)^(r-1))/(r : ℂ)) • (f-1)^r := by
  ext d
  simp only [firstSourceOrdinaryLogSeries, firstSourceOrdinaryLogCoefficient, map_sum,
    PowerSeries.coeff_mk, PowerSeries.coeff_smul]
  rcases le_total (d+1) k with h | h
  · apply Finset.sum_subset (Finset.erase_subset_erase 0 (Finset.range_subset_range.mpr h))
    intro r _ hr
    by_cases hr₀ : r = 0
    · subst r; simp
    have hdr : d < r := by simp [hr₀] at hr; omega
    rw [firstSource_normalized_high_power f hf d r hdr, smul_zero]
  · symm
    apply Finset.sum_subset (Finset.erase_subset_erase 0 (Finset.range_subset_range.mpr h))
    intro r _ hr
    by_cases hr₀ : r = 0
    · subst r; simp
    have hkr : k ≤ r := by simpa [hr₀] using hr
    rw [pow_eq_zero_of_le hkr hk, map_zero, smul_zero]

private theorem summable_norm_exp_products (S : PowerSeries ℝ)
    (hS : Summable (fun d => ‖PowerSeries.coeff d S‖)) :
    Summable (fun p : ℕ × ℕ => ‖PowerSeries.coeff p.1 (S^p.2)‖ / (p.2.factorial : ℝ)) := by
  let φ := PowerSeries.map Complex.ofRealHom
  have hφ (d r : ℕ) : ‖PowerSeries.coeff d ((φ S)^r)‖ =
      ‖PowerSeries.coeff d (S^r)‖ := by
    rw [← map_pow, PowerSeries.coeff_map]
    exact Complex.norm_real _
  have h := firstSourceBanachSeries_exp_absolute (φ S) (by
    refine hS.congr fun d => ?_
    rw [show φ S = PowerSeries.map Complex.ofRealHom S from rfl, PowerSeries.coeff_map]
    exact (Complex.norm_real _).symm)
  refine ((Equiv.prodComm ℕ ℕ).summable_iff.mpr h).congr fun p => ?_
  change ‖((p.2.factorial : ℂ)⁻¹) • PowerSeries.coeff p.1 ((φ S)^p.2)‖ = _
  rw [norm_smul, norm_inv, Complex.norm_natCast, hφ, div_eq_inv_mul]

private theorem norm_coeff_exp_le {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    (f : PowerSeries B) (S : PowerSeries ℝ)
    (hS : Summable (fun d => ‖PowerSeries.coeff d S‖))
    (hf : ∀ d, ‖PowerSeries.coeff d f‖ ≤ PowerSeries.coeff d S)
    (d : ℕ) :
    ‖PowerSeries.coeff d (vacuumPlanarSpatial_activityExp f)‖ ≤
      ∑' r : ℕ, ‖PowerSeries.coeff d (S^r)‖ / (r.factorial : ℝ) := by
  have hs := (summable_norm_exp_products S hS).prod_factor d
  rw [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans
    (hs.sum_le_tsum _ (fun _ _ => by positivity)))
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((coeff_pow_norm_le f S hf r d).trans (le_abs_self _))
    (by positivity)

private theorem sum_coeff_mul {M N : PowerSeries ℝ}
    (hM : Summable (fun d => ‖PowerSeries.coeff d M‖))
    (hN : Summable (fun d => ‖PowerSeries.coeff d N‖)) :
    Summable (fun d => ‖PowerSeries.coeff d (M*N)‖) := by
  simpa only [PowerSeries.coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hM hN

private theorem activityExp_map {B D : Type*} [Ring B] [Algebra ℂ B]
    [Ring D] [Algebra ℂ D] (a : B →ₐ[ℂ] D) (f : PowerSeries B) :
    PowerSeries.map a.toRingHom (vacuumPlanarSpatial_activityExp f) =
      vacuumPlanarSpatial_activityExp (PowerSeries.map a.toRingHom f) := by
  ext d
  simp only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  change ((r.factorial : ℂ)⁻¹) • a (PowerSeries.coeff d (f^r)) =
    ((r.factorial : ℂ)⁻¹) • PowerSeries.coeff d ((PowerSeries.map a.toRingHom f)^r)
  rw [← (PowerSeries.map a.toRingHom).map_pow, PowerSeries.coeff_map]
  rfl

private theorem activityExp_zero (B : Type*) [Ring B] [Algebra ℂ B] :
    vacuumPlanarSpatial_activityExp (0 : PowerSeries B) = 1 := by
  ext d
  rw [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    rw [zero_pow hr, map_zero, smul_zero]
  · simp

private theorem normalLogOrders_of_centralScalar
    {I B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    (a : B →ₐ[ℂ] ℂ) (k : ℕ)
    (hNilp : ∀ p : PowerSeries B, (∀ d, a (PowerSeries.coeff d p) = 0) → p^k = 0)
    (f : I → PowerSeries B) (hf : ∀ i, PowerSeries.coeff 0 (f i) = 1)
    (M S : ℕ → ℝ) (hM : Summable M) (hS : Summable S)
    (hMn : ∀ d, 0 ≤ M d) (hSn : ∀ d, 0 ≤ S d)
    (hMoment : ∀ i d, ‖PowerSeries.coeff d (f i)‖ ≤ M d)
    (hScalar : ∀ i d, ‖a (firstSourceOrdinaryLogCoefficient (f i) d)‖ ≤ S d) :
    ∃ J : ℕ → ℝ, Summable J ∧ ∀ i d, ‖firstSourceOrdinaryLogCoefficient (f i) d‖ ≤ J d := by
  let ms := PowerSeries.mk M
  let ss := PowerSeries.mk S
  have hms : Summable (fun d => ‖PowerSeries.coeff d ms‖) := by
    simpa only [ms, PowerSeries.coeff_mk, Real.norm_of_nonneg (hMn _)] using hM
  have hss : Summable (fun d => ‖PowerSeries.coeff d ss‖) := by
    simpa only [ss, PowerSeries.coeff_mk, Real.norm_of_nonneg (hSn _)] using hS
  let e d := ∑' r : ℕ, ‖PowerSeries.coeff d (ss^r)‖ / (r.factorial : ℝ)
  let es := PowerSeries.mk e
  have he : Summable e :=
    ((summable_prod_of_nonneg (fun _ => by positivity)).mp (summable_norm_exp_products ss hss)).2
  have hen (d : ℕ) : 0 ≤ e d := tsum_nonneg fun _ => by positivity
  have hes : Summable (fun d => ‖PowerSeries.coeff d es‖) := by
    simpa only [es, PowerSeries.coeff_mk, Real.norm_of_nonneg (hen _)] using he
  let idb : PowerSeries ℝ := 1
  have hidb (d : ℕ) : 0 ≤ PowerSeries.coeff d idb := by
    by_cases hd : d = 0 <;> simp [idb, PowerSeries.coeff_one, hd]
  have hOne : Summable (fun d => ‖PowerSeries.coeff d idb‖) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro d hd
    have hn : d ≠ 0 := by simpa using hd
    simp [idb, PowerSeries.coeff_one, hn]
  let qs := es*ms+idb
  have hqsum : Summable (fun d => ‖PowerSeries.coeff d qs‖) := by
    apply ((sum_coeff_mul hes hms).add hOne).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro d
    rw [show qs = es*ms+idb from rfl, map_add]
    exact norm_add_le _ _
  let K := (Finset.range k).erase 0
  let c (r : ℕ) : ℂ := ((-1 : ℂ)^(r-1))/(r : ℂ)
  let bound d := S d + ∑ r ∈ K, ‖c r‖ * ‖PowerSeries.coeff d (qs^r)‖
  refine ⟨bound, hS.add (summable_sum fun r _ =>
    ((firstSourceBanachSeries_pow qs hqsum r).1.mul_left ‖c r‖)), ?_⟩
  intro i d
  let b : ℂ →ₐ[ℂ] B := Algebra.ofId ℂ (B)
  let π := b.comp a
  let L := firstSourceOrdinaryLogSeries (f i)
  let J := PowerSeries.map π.toRingHom L
  let P := L-J
  have hπ (x y : B) : Commute (π x) y := by
    change Commute (algebraMap ℂ (B) (a x)) y
    exact Algebra.commutes _ _
  have hJ₀ : PowerSeries.coeff 0 J = 0 := by simp [J, L, PowerSeries.coeff_map]
  have hNegJ₀ : PowerSeries.coeff 0 (-J) = 0 := by rw [map_neg, hJ₀, neg_zero]
  have hP₀ : PowerSeries.coeff 0 P = 0 := by
    rw [show P = L-J from rfl, map_sub, hJ₀, sub_zero]
    exact firstSourceOrdinaryLogSeries_zero _
  have hC : Commute (-J) J := (Commute.refl J).neg_left
  let Y := vacuumPlanarSpatial_activityExp (-J) * f i
  have hInv : vacuumPlanarSpatial_activityExp (-J) * vacuumPlanarSpatial_activityExp J = 1 := by
    rw [← vacuumPlanarSpatial_activityExp_add _ _ hNegJ₀ hJ₀ hC, neg_add_cancel, activityExp_zero]
  have hMap : vacuumPlanarSpatial_activityExp J = PowerSeries.map π.toRingHom (f i) := by
    rw [show J = PowerSeries.map π.toRingHom L from rfl, ← activityExp_map,
      vacuumPlanarSpatial_activityExp_logSeries _ (hf i)]
  have hY : vacuumPlanarSpatial_activityExp P = Y := by
    change vacuumPlanarSpatial_activityExp P = vacuumPlanarSpatial_activityExp (-J) * f i
    conv_rhs => rw [← vacuumPlanarSpatial_activityExp_centered_factor π hπ (f i) (hf i)]
    change _ = vacuumPlanarSpatial_activityExp (-J) *
      (PowerSeries.map π.toRingHom (f i) * vacuumPlanarSpatial_activityExp P)
    rw [← hMap, ← mul_assoc, hInv, one_mul]
  have hY₀ : PowerSeries.coeff 0 Y = 1 := by
    rw [← hY]
    simp [vacuumPlanarSpatial_activityExp]
  have hPa (k : ℕ) : a (PowerSeries.coeff k P) = 0 := by
    simp [P, J, π, b, PowerSeries.coeff_map]
  have hAugY : PowerSeries.map a.toRingHom Y = 1 := by
    rw [← hY]
    have hPmap : PowerSeries.map a.toRingHom P = 0 := by
      ext r
      simpa only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero] using hPa r
    rw [activityExp_map, hPmap, activityExp_zero]
  have hNil : (Y-1)^k = 0 := by
    apply hNilp
    intro k
    have h : PowerSeries.map a.toRingHom (Y-1) = 0 := by rw [map_sub, hAugY, map_one, sub_self]
    change a (PowerSeries.coeff k (Y-1)) = 0
    have hh := congrArg (PowerSeries.coeff k) h
    rw [PowerSeries.coeff_map, map_zero] at hh
    exact hh
  have hLog : firstSourceOrdinaryLogSeries Y = P :=
    activityExp_injective_of_zero (firstSourceOrdinaryLogSeries_zero _) hP₀
      ((vacuumPlanarSpatial_activityExp_logSeries Y hY₀).trans hY.symm)
  have hJbound (k : ℕ) : ‖PowerSeries.coeff k J‖ ≤ S k := by
    have hc : PowerSeries.coeff k J =
        a (firstSourceOrdinaryLogCoefficient (f i) k) • 1 := by
      rw [show J = PowerSeries.map π.toRingHom L from rfl, PowerSeries.coeff_map]
      change algebraMap ℂ (B) (a (PowerSeries.coeff k L)) = _
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [L, firstSourceOrdinaryLogSeries, PowerSeries.coeff_mk]
    rw [hc]
    exact (norm_smul_le _ _).trans (by rw [norm_one, mul_one]; exact hScalar i k)
  have hE (k : ℕ) : ‖PowerSeries.coeff k (vacuumPlanarSpatial_activityExp (-J))‖ ≤
      PowerSeries.coeff k es := by
    simpa only [es, PowerSeries.coeff_mk] using norm_coeff_exp_le (B := B) (-J) ss hss
      (fun r => by simpa only [map_neg, norm_neg, ss, PowerSeries.coeff_mk] using hJbound r) k
  have hQ (k : ℕ) : ‖PowerSeries.coeff k (Y-1)‖ ≤ PowerSeries.coeff k qs := by
    rw [show qs = es*ms+idb from rfl, map_sub, map_add]
    exact (norm_sub_le _ _).trans (add_le_add
      (coeff_mul_norm_le (B := B) _ _ _ _ hE
        (fun r => by simpa only [ms, PowerSeries.coeff_mk] using hMoment i r) k)
      (by
        by_cases hk : k = 0 <;> simp only [idb, PowerSeries.coeff_one, hk, ite_true, ite_false,
          norm_zero, norm_one, le_refl]))
  have hPbound : ‖PowerSeries.coeff d P‖ ≤ ∑ r ∈ K, ‖c r‖ * ‖PowerSeries.coeff d (qs^r)‖ := by
    rw [← hLog, logSeries_eq_finite_of_nilpotent Y hY₀ hNil, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [PowerSeries.coeff_smul]
    exact (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((coeff_pow_norm_le (B := B) _ _ hQ r d).trans (le_abs_self _))
        (norm_nonneg _))
  have hL : L = J+P := by dsimp [P]; abel
  have hd : firstSourceOrdinaryLogCoefficient (f i) d = PowerSeries.coeff d L := by
    simp only [L, firstSourceOrdinaryLogSeries, PowerSeries.coeff_mk]
  rw [hd]
  rw [hL, map_add]
  exact (norm_add_le _ _).trans (add_le_add (hJbound d) hPbound)

/-- A scalar log-order envelope controls the inverse scalar moment.
The normalized augmentation-free remainder is nilpotent, so its log is a
finite combination of absolutely summable Cauchy products. The envelope
for the full log retains every original formal order on the fixed grid. -/
theorem normalLogOrders_of_scalar
    {I : Type*} {n : ℕ} (f : I → PowerSeries (Algebra n))
    (hf : ∀ i, PowerSeries.coeff 0 (f i) = 1)
    (M S : ℕ → ℝ) (hM : Summable M) (hS : Summable S)
    (hMn : ∀ d, 0 ≤ M d) (hSn : ∀ d, 0 ≤ S d)
    (hMoment : ∀ i d, ‖PowerSeries.coeff d (f i)‖ ≤ M d)
    (hScalar : ∀ i d, ‖grassmannScalarPart n (firstSourceOrdinaryLogCoefficient (f i) d)‖ ≤ S d) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ i d, ‖firstSourceOrdinaryLogCoefficient (f i) d‖ ≤ B d := by
  let a : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hS' (i : I) (d : ℕ) : ‖a (firstSourceOrdinaryLogCoefficient (f i) d)‖ ≤ S d := by
    rw [grassmannScalarPart_eq_augmentation] at hScalar
    exact hScalar i d
  exact @normalLogOrders_of_centralScalar I (Algebra n)
    (FirstSourceGaussianBanach.externalRing n) (FirstSourceGaussianBanach.externalOne n)
    (FirstSourceGaussianBanach.externalAlgebra n) a (2*n+1)
    coeff_pow_eq_zero_of_augmentation f hf M S hM hS hMn hSn hMoment hS'

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
