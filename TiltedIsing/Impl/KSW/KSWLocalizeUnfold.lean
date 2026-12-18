-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWGridAPI
public import TiltedIsing.Impl.KSW.KSWNodeData

/-! # KSW Lemma 6.3, S2a: counting lattice points in a skew period box

For an integer matrix `E` with `det E = N > 0` and `d : ℝ²`, the set of `k ∈ ℤ²` with
`(E k)_i + d_i ∈ (0, N]` for `i = 0, 1` has exactly `N` elements (a fundamental domain of the
sublattice `adj E ℤ²`, `ℤ²/adj E ℤ²` having `N` elements). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

/-- The set of lattice vectors `k` with `(E k)_i + d_i ∈ (0, N]` (`i = 0, 1`). -/
def kswSkewSet (E : PeriodMatrix) (d : I2 → ℝ) : Set (I2 → ℤ) :=
  {k | ∀ i, (((E *ᵥ k) i : ℤ) : ℝ) + d i ∈ Set.Ioc (0 : ℝ) (E.det : ℝ)}

theorem ksw_skewSet_injective {E : PeriodMatrix} (hE : 0 < E.det) (d : I2 → ℝ) :
    Function.Injective (fun s : kswSkewSet E d => (QuotientAddGroup.mk s.1 :
      (I2 → ℤ) ⧸ kswKerSub E)) := by
  rintro ⟨k, hk⟩ ⟨k', hk'⟩ h
  simp only at h
  have hmem : -k + k' ∈ kswKerSub E := (QuotientAddGroup.eq).1 h
  rw [mem_kswKerSub hE.ne'] at hmem
  have h0 : ∀ i, (E *ᵥ (k' - k)) i = 0 := by
    intro i
    have hd := hmem i
    have e : -k + k' = k' - k := by abel
    rw [e] at hd
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have a1 := hk i
    have a2 := hk' i
    have hsub : (E *ᵥ (k' - k)) i = (E *ᵥ k') i - (E *ᵥ k) i := by
      rw [Matrix.mulVec_sub]; rfl
    rw [hsub]
    refine (Int.cast_lt (R := ℝ)).1 ?_
    rw [Int.cast_abs, Int.cast_sub, abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hz : E *ᵥ (k' - k) = 0 := funext h0
  have : E.det • (k' - k) = 0 := by
    have := congrArg (fun w => E.adjugate *ᵥ w) hz
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  have hk0 : k' - k = 0 := by
    rcases smul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hE.ne'
    · exact h1
  exact Subtype.ext (sub_eq_zero.1 hk0).symm

theorem ksw_skewSet_surjective {E : PeriodMatrix} (hE : 0 < E.det) (d : I2 → ℝ) :
    Function.Surjective (fun s : kswSkewSet E d => (QuotientAddGroup.mk s.1 :
      (I2 → ℤ) ⧸ kswKerSub E)) := by
  intro q
  obtain ⟨k0, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hN : (0 : ℝ) < (E.det : ℝ) := by exact_mod_cast hE
  set m : I2 → ℤ := fun i =>
    1 - ⌈(((E *ᵥ k0) i : ℤ) + d i) / (E.det : ℝ)⌉ with hm
  have hmem : E.adjugate *ᵥ m ∈ kswKerSub E := ⟨m, rfl⟩
  refine ⟨⟨k0 + E.adjugate *ᵥ m, ?_⟩, ?_⟩
  · intro i
    have e : (E *ᵥ (k0 + E.adjugate *ᵥ m)) i = (E *ᵥ k0) i + E.det * m i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp
    rw [e]
    set t : ℝ := (((E *ᵥ k0) i : ℤ) + d i) / (E.det : ℝ) with ht
    have h1 := Int.ceil_lt_add_one t
    have h2 := Int.le_ceil t
    have key : (((E *ᵥ k0) i : ℤ) : ℝ) + d i = (E.det : ℝ) * t := by
      rw [ht]; field_simp
    have hmi : (m i : ℝ) = 1 - (⌈t⌉ : ℝ) := by simp [hm, ht]
    rw [Int.cast_add, Int.cast_mul, hmi]
    constructor
    · nlinarith
    · nlinarith
  · simp only
    refine (QuotientAddGroup.eq).2 ?_
    have e : -(k0 + E.adjugate *ᵥ m) + k0 = -(E.adjugate *ᵥ m) := by abel
    rw [e]
    exact (kswKerSub E).neg_mem hmem

theorem ksw_skewSet_ncard {E : PeriodMatrix} (hE : 0 < E.det) (d : I2 → ℝ) :
    (kswSkewSet E d).Finite ∧ (kswSkewSet E d).ncard = E.det.natAbs := by
  have hc : Nat.card (kswSkewSet E d) = E.det.natAbs := by
    rw [Nat.card_congr (Equiv.ofBijective _ ⟨ksw_skewSet_injective hE d,
      ksw_skewSet_surjective hE d⟩)]
    exact kswKerSub_index hE.ne'
  have hpos : 0 < E.det.natAbs := Int.natAbs_pos.mpr hE.ne'
  refine ⟨?_, hc⟩
  exact Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (by omega))

/-! ### Unfolding the skew period box -/

open MeasureTheory

/-- The skew box `{x | E x - c ∈ (0, N]²}` (`N = det E`), a fundamental domain of `E⁻¹ N ℤ²`. -/
def kswPara (E : PeriodMatrix) (c : I2 → ℝ) : Set (I2 → ℝ) :=
  {x | ∀ i, (realPeriod E *ᵥ x) i - c i ∈ Set.Ioc (0 : ℝ) (E.det : ℝ)}

/-- The half-open unit box `(0, 1]²`. -/
def kswUnitBox : Set (I2 → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}

theorem ksw_realPeriod_lat (E : PeriodMatrix) (k : I2 → ℤ) :
    realPeriod E *ᵥ kswLat k = kswLat (E *ᵥ k) := by
  ext i
  simp [Matrix.mulVec, dotProduct, kswLat, realPeriod]

theorem ksw_mem_para_add_lat (E : PeriodMatrix) (c x : I2 → ℝ) (k : I2 → ℤ) :
    x + kswLat k ∈ kswPara E c ↔ k ∈ kswSkewSet E (realPeriod E *ᵥ x - c) := by
  have e : ∀ i, (realPeriod E *ᵥ (x + kswLat k)) i - c i =
      (((E *ᵥ k) i : ℤ) : ℝ) + (realPeriod E *ᵥ x - c) i := by
    intro i
    rw [Matrix.mulVec_add, ksw_realPeriod_lat]
    simp only [Pi.add_apply, Pi.sub_apply, kswLat]
    ring
  unfold kswPara kswSkewSet
  simp only [Set.mem_setOf_eq, e]

theorem ksw_unitBox_measurable : MeasurableSet kswUnitBox := by
  have : kswUnitBox = Set.pi Set.univ (fun _ => Set.Ioc (0 : ℝ) 1) := by
    ext x; simp [kswUnitBox]
  rw [this]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

theorem ksw_para_measurable (E : PeriodMatrix) (c : I2 → ℝ) : MeasurableSet (kswPara E c) := by
  have : kswPara E c = ⋂ i, (fun x : I2 → ℝ => (realPeriod E *ᵥ x) i - c i) ⁻¹'
      Set.Ioc (0 : ℝ) (E.det : ℝ) := by
    ext x; simp [kswPara]
  rw [this]
  refine MeasurableSet.iInter (fun i => ?_)
  refine measurableSet_Ioc.preimage ?_
  have : Continuous fun x : I2 → ℝ => (realPeriod E *ᵥ x) i - c i :=
    ((continuous_apply i).comp
      (Continuous.matrix_mulVec continuous_const continuous_id)).sub continuous_const
  exact this.measurable

theorem ksw_unitBox_subset : kswUnitBox ⊆ Set.Icc (0 : I2 → ℝ) 1 := by
  intro x hx
  exact ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩

theorem ksw_para_subset_compact {E : PeriodMatrix} (hE : 0 < E.det) (c : I2 → ℝ) :
    ∃ K : Set (I2 → ℝ), IsCompact K ∧ kswPara E c ⊆ K := by
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  refine ⟨(fun u => (realPeriod E)⁻¹ *ᵥ u) ''
    Set.pi Set.univ (fun i => Set.Icc (c i) (c i + (E.det : ℝ))), ?_, ?_⟩
  · refine (isCompact_univ_pi (fun _ => isCompact_Icc)).image ?_
    exact Continuous.matrix_mulVec continuous_const continuous_id
  · intro x hx
    refine ⟨realPeriod E *ᵥ x, fun i _ => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, ?_⟩
    simp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

theorem ksw_unitBox_exists (x : I2 → ℝ) : ∃ k : I2 → ℤ, x - kswLat k ∈ kswUnitBox := by
  refine ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
  simp only [Pi.sub_apply, kswLat, Int.cast_sub, Int.cast_one]
  have h1 := Int.ceil_lt_add_one (x i)
  have h2 := Int.le_ceil (x i)
  constructor <;> linarith

theorem ksw_unitBox_unique {x : I2 → ℝ} {k k' : I2 → ℤ} (h : x - kswLat k ∈ kswUnitBox)
    (h' : x - kswLat k' ∈ kswUnitBox) : k = k' := by
  funext i
  have a := h i
  have b := h' i
  simp only [Pi.sub_apply, kswLat] at a b
  have h1 : ((k i : ℤ) : ℝ) < (k' i : ℝ) + 1 := by linarith [a.1, b.2]
  have h2 : ((k' i : ℤ) : ℝ) < (k i : ℝ) + 1 := by linarith [a.2, b.1]
  have h1' : k i < k' i + 1 := by exact_mod_cast h1
  have h2' : k' i < k i + 1 := by exact_mod_cast h2
  omega

/-- Unfolding: for a `ℤ²`-periodic locally integrable `f`, the integral over the skew box
`{x | E x - c ∈ (0, N]²}` is `N` times the integral over the unit box. -/
theorem ksw_unfold {E : PeriodMatrix} (hE : 0 < E.det) (c : I2 → ℝ) {f : (I2 → ℝ) → ℝ}
    (hper : ∀ x k, f (x + kswLat k) = f x) (hf : LocallyIntegrable f volume) :
    ∫ x in kswPara E c, f x = (E.det : ℝ) * ∫ x in kswUnitBox, f x := by
  set R := kswPara E c with hR
  set Q := kswUnitBox with hQ
  have hQm : MeasurableSet Q := ksw_unitBox_measurable
  have hRm : MeasurableSet R := ksw_para_measurable E c
  set T : (I2 → ℤ) → Set (I2 → ℝ) := fun k => {x | x - kswLat k ∈ Q} with hT
  have hTm : ∀ k, MeasurableSet (T k) := fun k =>
    hQm.preimage (measurable_id.sub_const _)
  have hTd : Pairwise (Function.onFun Disjoint fun k => R ∩ T k) := by
    intro k k' hkk'
    refine Set.disjoint_left.2 ?_
    rintro x ⟨_, hx⟩ ⟨_, hx'⟩
    exact hkk' (ksw_unitBox_unique hx hx')
  have hTc : (⋃ k, R ∩ T k) = R := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨k, hk, _⟩; exact hk
    · intro hx
      obtain ⟨k, hk⟩ := ksw_unitBox_exists x
      exact ⟨k, hx, hk⟩
  obtain ⟨K, hKc, hRK⟩ := ksw_para_subset_compact hE c
  have hfR : IntegrableOn f R volume := (hf.integrableOn_isCompact hKc).mono_set hRK
  have hfQ : IntegrableOn f Q volume :=
    (hf.integrableOn_isCompact (isCompact_Icc (a := (0 : I2 → ℝ)) (b := 1))).mono_set
      ksw_unitBox_subset
  have hsum := hasSum_integral_iUnion (f := f) (μ := volume) (fun k => hRm.inter (hTm k)) hTd
    (by rw [hTc]; exact hfR)
  rw [hTc] at hsum
  -- shift each piece back to the unit box
  have hshift : ∀ k : I2 → ℤ, ∫ x in R ∩ T k, f x =
      ∫ y, (Q ∩ {y | y + kswLat k ∈ R}).indicator f y := by
    intro k
    rw [← integral_indicator (hRm.inter (hTm k))]
    rw [← integral_add_right_eq_self (fun x => (R ∩ T k).indicator f x) (kswLat k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq, hT, add_sub_cancel_right,
      hper]
    by_cases h1 : y ∈ Q <;> by_cases h2 : y + kswLat k ∈ R <;> simp [h1, h2]
  -- finitely many nonempty pieces
  have hfin : Set.Finite {k : I2 → ℤ | (R ∩ T k).Nonempty} := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
    set M : ℤ := ⌈C + 1⌉ with hM
    refine (Set.finite_Icc (fun _ : I2 => -M) (fun _ => M)).subset ?_
    rintro k ⟨x, hxR, hxT⟩
    have hx := hC x (hRK hxR)
    have hxi : ∀ i, |x i| ≤ C := fun i => (norm_le_pi_norm x i).trans (by simpa using hx)
    have hk : ∀ i, |(k i : ℝ)| ≤ C + 1 := by
      intro i
      have a := hxT i
      simp only [Pi.sub_apply, kswLat] at a
      have := abs_le.1 (hxi i)
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    have hM' : C + 1 ≤ (M : ℝ) := Int.le_ceil _
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := abs_le.1 (hk i)
      have h4 : ((-M : ℤ) : ℝ) ≤ (k i : ℝ) := by push_cast; linarith [this.1]
      exact_mod_cast h4
    · have := abs_le.1 (hk i)
      have h4 : (k i : ℝ) ≤ (M : ℝ) := by linarith [this.2]
      exact_mod_cast h4
  set K0 := hfin.toFinset with hK0
  have hzero : ∀ k ∉ K0, ∫ x in R ∩ T k, f x = 0 := by
    intro k hk
    have : R ∩ T k = ∅ := by
      by_contra hne
      exact hk (hfin.mem_toFinset.2 (Set.nonempty_iff_ne_empty.2 hne))
    rw [this]; simp
  have h1 : ∫ x in R, f x = ∑ k ∈ K0, ∫ x in R ∩ T k, f x := by
    rw [← hsum.tsum_eq, tsum_eq_sum hzero]
  have hgint : ∀ k : I2 → ℤ, Integrable ((Q ∩ {y | y + kswLat k ∈ R}).indicator f) volume := by
    intro k
    have hm : MeasurableSet (Q ∩ {y | y + kswLat k ∈ R}) :=
      hQm.inter (hRm.preimage (measurable_id.add_const _))
    exact (integrable_indicator_iff hm).2 (hfQ.mono_set Set.inter_subset_left)
  have hN : ((E.det.natAbs : ℕ) : ℝ) = (E.det : ℝ) := by
    rw [← Int.cast_natCast]
    exact congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hE.le)
  rw [h1, Finset.sum_congr rfl (fun k _ => hshift k),
    ← integral_finsetSum _ (fun k _ => hgint k), ← integral_indicator hQm,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Q
  · set d : I2 → ℝ := realPeriod E *ᵥ y - c with hd
    obtain ⟨hS, hcard⟩ := ksw_skewSet_ncard hE d
    have hfil : K0.filter (fun k => y + kswLat k ∈ R) = hS.toFinset := by
      ext k
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      constructor
      · exact fun h => (ksw_mem_para_add_lat E c y k).1 h.2
      · intro h
        have hm := (ksw_mem_para_add_lat E c y k).2 h
        refine ⟨hfin.mem_toFinset.2 ⟨y + kswLat k, hm, ?_⟩, hm⟩
        show y + kswLat k - kswLat k ∈ Q
        rwa [add_sub_cancel_right]
    have hc : (K0.filter (fun k => y + kswLat k ∈ R)).card = E.det.natAbs := by
      rw [hfil, ← Set.ncard_eq_toFinset_card _ hS, hcard]
    have : ∀ k, (Q ∩ {y | y + kswLat k ∈ R}).indicator f y =
        if y + kswLat k ∈ R then f y else 0 := by
      intro k
      by_cases h2 : y + kswLat k ∈ R <;> simp [Set.indicator, hy, h2]
    simp only [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, hc, hN, Set.indicator_of_mem hy]
  · simp [Set.indicator, hy]

end

end TiltedIsing.KSWDraft

