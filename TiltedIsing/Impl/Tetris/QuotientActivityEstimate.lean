-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientCorrectCountGlobal
import TiltedIsing.Impl.Tetris.Activities

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A fixed-support quotient modification is uniquely sorted by its exact excess. -/
noncomputable def quotientDefectEnergyEquiv (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :
    {s : QuotientOneStepFiber Q h //
      quotientFiberDefectSupport Q h s = (D : Set (TransverseQuotientSites Q))} ≃
      Σ E : ℕ, QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E where
  toFun s := ⟨quotientFiberExcess Q h s.1, ⟨s.1, s.2, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.1⟩
  left_inv s := by
    apply Subtype.ext
    rfl
  right_inv p := by
    rcases p with ⟨E, s⟩
    rcases s with ⟨σ, hsupp, hex⟩
    cases hex
    rfl

/-- The quotient defect activity splits into the finite excess fibers. -/
theorem quotientDefectActivity_eq_energyTsum (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :
    quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) =
      ∑' E : ℕ,
        (Nat.card (QuotientDefectPreimages Q h
          (D : Set (TransverseQuotientSites Q)) E) : ENNReal) *
          ENNReal.ofReal (Real.exp (-β * (E : ℝ))) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  rw [quotientDefectActivity]
  calc
    _ = ∑' p : Σ E : ℕ,
        QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E,
        ENNReal.ofReal (Real.exp (-β * (p.1 : ℝ))) := by
      exact (quotientDefectEnergyEquiv Q h D).tsum_eq
        (fun p => ENNReal.ofReal (Real.exp (-β * (p.1 : ℝ))))
    _ = ∑' E : ℕ, ∑' s : QuotientDefectPreimages Q h
        (D : Set (TransverseQuotientSites Q)) E,
        ENNReal.ofReal (Real.exp (-β * (E : ℝ))) := by
      symm
      rw [← ENNReal.tsum_sigma]
    _ = ∑' E : ℕ,
        (Nat.card (QuotientDefectPreimages Q h
          (D : Set (TransverseQuotientSites Q)) E) : ENNReal) *
          ENNReal.ofReal (Real.exp (-β * (E : ℝ))) := by
      apply tsum_congr
      intro E
      letI : Finite (QuotientDefectPreimages Q h
          (D : Set (TransverseQuotientSites Q)) E) := quotientDefectPreimages_finite Q h D E
      letI : Fintype (QuotientDefectPreimages Q h
          (D : Set (TransverseQuotientSites Q)) E) := Fintype.ofFinite _
      rw [tsum_fintype]
      simp [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul]

/-- Excess fibers below the support minimum are empty. -/
theorem quotientPreimageCount_zero_of_small (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (hsmall : E < 2 * D.card) :
    Nat.card (QuotientDefectPreimages Q h (D : Set _) E) = 0 := by
  classical
  haveI : IsEmpty (QuotientDefectPreimages Q h (D : Set _) E) := ⟨fun s => by
    have hmin := quotientFiberExcess_ge_two_card Q h s.1
    have hsupport : quotientFiberDefectSupportFinset Q h s.1 = D := by
      apply Finset.coe_injective
      simpa [quotientFiberDefectSupportFinset] using s.2.1
    rw [hsupport, s.2.2] at hmin
    omega⟩
  simp

private theorem quotientChoose_mul_pow_le_one_add_pow (a k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (Nat.choose (a + k) k : ℝ) * t ^ k ≤ (1 + t) ^ (a + k) := by
  let f : ℕ → ℝ := fun m => t ^ m * 1 ^ (a + k - m) * (Nat.choose (a + k) m : ℝ)
  have hbinom := add_pow t (1 : ℝ) (a + k)
  have hmem : k ∈ Finset.range (a + k + 1) := by
    apply Finset.mem_range.mpr
    omega
  have hnonneg : ∀ m ∈ Finset.range (a + k + 1), 0 ≤ f m := by
    intro m hm
    dsimp [f]
    positivity
  have hsingle := Finset.single_le_sum hnonneg hmem
  have hsum : (∑ m ∈ Finset.range (a + k + 1), f m) = (t + 1) ^ (a + k) := by
    simpa [f, one_pow] using hbinom.symm
  have hterm : f k = (Nat.choose (a + k) k : ℝ) * t ^ k := by
    dsimp [f]
    rw [Nat.add_sub_cancel_right, one_pow]
    ring
  calc
    (Nat.choose (a + k) k : ℝ) * t ^ k = f k := hterm.symm
    _ ≤ ∑ m ∈ Finset.range (a + k + 1), f m := hsingle
    _ = (t + 1) ^ (a + k) := hsum
    _ = (1 + t) ^ (a + k) := by rw [add_comm]

private theorem quotientWeightedBinomialBound (β : ℝ) (a E : ℕ) (hβ : 320 ≤ β) :
    (2 : ℝ) ^ (64 * E) * (Nat.choose (2 * a + 16 * E) (16 * E) : ℝ) *
        Real.exp (-β * (E : ℝ)) ≤
      Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) := by
  let t : ℝ := Real.exp (-β / 64)
  let N : ℕ := 2 * a + 16 * E
  let K : ℕ := 16 * E
  have hβpos : 0 < β := by linarith
  have htpos : 0 < t := by
    change 0 < Real.exp (-β / 64)
    exact Real.exp_pos _
  have ht0 : 0 ≤ t := htpos.le
  have htlt : t < 1 := by
    dsimp [t]
    apply Real.exp_lt_one_iff.mpr
    linarith
  have htle : t ≤ 1 := htlt.le
  have hchoose0 := quotientChoose_mul_pow_le_one_add_pow (2 * a) (16 * E) t ht0
  have hchoose : (Nat.choose (2 * a + 16 * E) (16 * E) : ℝ) ≤
      (1 + t) ^ N / t ^ K := by
    apply (le_div_iff₀ (pow_pos htpos K)).2
    simpa [N, K] using hchoose0
  have hbase : 1 + t ≤ Real.exp t := by
    nlinarith [Real.add_one_le_exp t]
  have hpow : (1 + t) ^ N ≤ Real.exp (t * (N : ℝ)) := by
    calc
      (1 + t) ^ N ≤ (Real.exp t) ^ N :=
        pow_le_pow_left₀ (by positivity) hbase N
      _ = Real.exp ((N : ℝ) * t) := by rw [← Real.exp_nat_mul t N]
      _ = Real.exp (t * (N : ℝ)) := by congr 1 <;> ring
  have h2base : (2 : ℝ) ≤ Real.exp 1 := by
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have h2pow : (2 : ℝ) ^ (64 * E) ≤ Real.exp (64 * (E : ℝ)) := by
    calc
      (2 : ℝ) ^ (64 * E) ≤ (Real.exp 1) ^ (64 * E) :=
        pow_le_pow_left₀ (by norm_num) h2base _
      _ = Real.exp (64 * (E : ℝ)) := by
        rw [← Real.exp_nat_mul (1 : ℝ) (64 * E)]
        congr 1
        push_cast
        ring
  have htinv : (t ^ K)⁻¹ = Real.exp (β * (E : ℝ) / 4) := by
    dsimp [t, K]
    rw [← Real.exp_nat_mul (-β / 64) (16 * E)]
    have harg : ((16 * E : ℕ) : ℝ) * (-β / 64) = -(β * (E : ℝ) / 4) := by
      push_cast
      ring
    rw [harg]
    simp only [Real.exp_neg, inv_inv]
  have hdiv : (1 + t) ^ N / t ^ K ≤
      Real.exp (t * (N : ℝ)) * Real.exp (β * (E : ℝ) / 4) := by
    rw [div_eq_mul_inv, htinv]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hE0 : 0 ≤ (E : ℝ) := by positivity
  have harg : 64 * (E : ℝ) + t * (N : ℝ) + β * (E : ℝ) / 4 -
      β * (E : ℝ) ≤ 2 * t * (a : ℝ) - β * (E : ℝ) / 2 := by
    have hN : (N : ℝ) = 2 * (a : ℝ) + 16 * (E : ℝ) := by simp [N]
    rw [hN]
    nlinarith [mul_le_mul_of_nonneg_right htle hE0]
  calc
    (2 : ℝ) ^ (64 * E) * (Nat.choose (2 * a + 16 * E) (16 * E) : ℝ) *
        Real.exp (-β * (E : ℝ)) ≤
      (2 : ℝ) ^ (64 * E) * ((1 + t) ^ N / t ^ K) *
        Real.exp (-β * (E : ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hchoose (by positivity)) (by positivity)
    _ ≤ (2 : ℝ) ^ (64 * E) *
        (Real.exp (t * (N : ℝ)) * Real.exp (β * (E : ℝ) / 4)) *
        Real.exp (-β * (E : ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity)
    _ ≤ Real.exp (64 * (E : ℝ)) *
        (Real.exp (t * (N : ℝ)) * Real.exp (β * (E : ℝ) / 4)) *
        Real.exp (-β * (E : ℝ)) := by
          calc
            _ = (2 : ℝ) ^ (64 * E) *
                ((Real.exp (t * (N : ℝ)) * Real.exp (β * (E : ℝ) / 4)) *
                  Real.exp (-β * (E : ℝ))) := by ring
            _ ≤ Real.exp (64 * (E : ℝ)) *
                ((Real.exp (t * (N : ℝ)) * Real.exp (β * (E : ℝ) / 4)) *
                  Real.exp (-β * (E : ℝ))) :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
            _ = _ := by ring
    _ = Real.exp (64 * (E : ℝ) + t * (N : ℝ) + β * (E : ℝ) / 4 -
          β * (E : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> ring
    _ ≤ Real.exp (2 * t * (a : ℝ) - β * (E : ℝ) / 2) :=
      Real.exp_le_exp.mpr harg

private theorem quotientExponentialActivityTail (β : ℝ) (a d : ℕ) (hβ : 320 ≤ β) :
    Summable (fun E : ℕ => if 2 * d ≤ E then
      Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) else 0) ∧
    (∑' E : ℕ, if 2 * d ≤ E then
      Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) else 0) ≤
      2 * Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (d : ℝ)) := by
  let m : ℕ := 2 * d
  let q : ℝ := Real.exp (-β / 2)
  let C : ℝ := Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (d : ℝ))
  let g : ℕ → ℝ := fun E => if m ≤ E then C * q ^ (E - m) else 0
  have hβpos : 0 < β := by linarith
  have hqpos : 0 < q := by
    change 0 < Real.exp (-β / 2)
    exact Real.exp_pos _
  have hq0 : 0 ≤ q := hqpos.le
  have hqle : q ≤ 1 / 2 := by
    dsimp [q]
    calc
      Real.exp (-β / 2) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
      _ ≤ (2 : ℝ)⁻¹ := by
        apply inv_anti₀ (by norm_num)
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      _ = 1 / 2 := by norm_num
  have hq1 : q < 1 := hqle.trans_lt (by norm_num)
  have hC : 0 ≤ C := by positivity [C]
  have hgeom : Summable (fun E : ℕ => q ^ E) :=
    summable_geometric_of_lt_one hq0 hq1
  have hgeomMul : Summable (fun E : ℕ => C * (q ^ m)⁻¹ * q ^ E) :=
    hgeom.mul_left (C * (q ^ m)⁻¹)
  have hgdom (E : ℕ) : 0 ≤ g E ∧ g E ≤ C * (q ^ m)⁻¹ * q ^ E := by
    by_cases hE : m ≤ E
    · simp only [g, if_pos hE]
      constructor
      · positivity
      · have hpow : q ^ (E - m) = q ^ E * (q ^ m)⁻¹ := by
          have hmul : q ^ (E - m) * q ^ m = q ^ E := by
            rw [← pow_add, Nat.sub_add_cancel hE]
          calc
            q ^ (E - m) = q ^ (E - m) * (q ^ m * (q ^ m)⁻¹) := by
              rw [mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne')]
              simp
            _ = (q ^ (E - m) * q ^ m) * (q ^ m)⁻¹ := by ring
            _ = q ^ E * (q ^ m)⁻¹ := by rw [hmul]
        rw [hpow]
        calc
          C * (q ^ E * (q ^ m)⁻¹) = C * (q ^ m)⁻¹ * q ^ E := by ring
          _ ≤ C * (q ^ m)⁻¹ * q ^ E := le_rfl
    · simp [g, hE]
      positivity
  have hgSummable : Summable g :=
    Summable.of_nonneg_of_le (fun E => (hgdom E).1) (fun E => (hgdom E).2) hgeomMul
  have hgPrefix : (∑ E ∈ Finset.range m, g E) = 0 := by
    apply Finset.sum_eq_zero
    intro E hE
    have hEm : E < m := Finset.mem_range.mp hE
    simp [g, Nat.not_le_of_gt hEm]
  have hgShift (E : ℕ) : g (E + m) = C * q ^ E := by
    simp [g, Nat.le_add_left, Nat.add_sub_cancel_left]
  have hgShiftSum : (∑' E : ℕ, g (E + m)) = C * (1 - q)⁻¹ := by
    calc
      (∑' E : ℕ, g (E + m)) = ∑' E : ℕ, C * q ^ E := by
        congr 1
        funext E
        exact hgShift E
      _ = C * ∑' E : ℕ, q ^ E := tsum_mul_left
      _ = C * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
  have hgSum : (∑' E : ℕ, g E) = C * (1 - q)⁻¹ := by
    calc
      (∑' E : ℕ, g E) = (∑ E ∈ Finset.range m, g E) +
          ∑' E : ℕ, g (E + m) := (hgSummable.sum_add_tsum_nat_add m).symm
      _ = C * (1 - q)⁻¹ := by rw [hgPrefix, zero_add, hgShiftSum]
  have hden : (1 : ℝ) / 2 ≤ 1 - q := by linarith
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden
  have hgsumBound : (∑' E : ℕ, g E) ≤ 2 * C := by
    rw [hgSum]
    calc
      C * (1 - q)⁻¹ ≤ C * 2 := mul_le_mul_of_nonneg_left hinv hC
      _ = 2 * C := by ring
  have hfg (E : ℕ) :
      (if 2 * d ≤ E then
        Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) else 0) = g E := by
    by_cases hE : 2 * d ≤ E
    · have hmE : m ≤ E := by simpa [m] using hE
      have hdecomp : (E : ℝ) = (m : ℝ) + ((E - m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hmE).symm
      have hm : (m : ℝ) = 2 * (d : ℝ) := by simp [m]
      simp only [if_pos hE, g, if_pos hmE]
      dsimp [C, q]
      rw [← Real.exp_nat_mul (-β / 2) (E - m)]
      rw [← Real.exp_add]
      congr 1
      rw [hdecomp, hm]
      ring
    · have hmE : ¬ m ≤ E := by simpa [m] using hE
      simp [g, hE, hmE]
  have hfgSummable : Summable (fun E : ℕ =>
      if 2 * d ≤ E then
        Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) else 0) := by
    apply hgSummable.congr
    intro E
    exact (hfg E).symm
  refine ⟨hfgSummable, ?_⟩
  calc
    (∑' E : ℕ, if 2 * d ≤ E then
        Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) else 0) =
      ∑' E : ℕ, g E := by
        congr 1
        funext E
        exact hfg E
    _ ≤ 2 * C := hgsumBound

/-- The fixed-support activity estimate does not require the support to be connected. This
stronger estimate is used to sum over the finite set of all quotient supports when proving
finiteness of the unrestricted fiber (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientActivities_allSupports :
    ∃ β₀ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)),
      β₀ ≤ β →
        quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) ≤
          ENNReal.ofReal
            (2 * Real.exp (2 * Real.exp (-β / 64) *
              (quotientReferenceArrowCount Q h D : ℝ) - β * (D.card : ℝ))) := by
  refine ⟨320, ?_⟩
  intro β Q h D hβ
  let a : ℕ := quotientReferenceArrowCount Q h D
  let f : ℕ → ℝ := fun E =>
    (Nat.card (QuotientDefectPreimages Q h (D : Set _) E) : ℝ) *
      Real.exp (-β * (E : ℝ))
  let g : ℕ → ℝ := fun E => if 2 * D.card ≤ E then
    Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) else 0
  have hterm (E : ℕ) : f E ≤ g E := by
    by_cases hE : 2 * D.card ≤ E
    · have hcount := quotientPreimageCount_le Q h D E hE
      have hcountNat : Nat.card (QuotientDefectPreimages Q h (D : Set _) E) ≤
          2 ^ (64 * E) * Nat.choose (2 * a + 16 * E) (16 * E) := by
        calc
          _ ≤ 2 ^ (53 * E) * Nat.choose (2 * a + 16 * E) (16 * E) := by
            simpa [a] using hcount
          _ ≤ 2 ^ (64 * E) * Nat.choose (2 * a + 16 * E) (16 * E) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      have hcountR : (Nat.card (QuotientDefectPreimages Q h (D : Set _) E) : ℝ) ≤
          (2 : ℝ) ^ (64 * E) *
            (Nat.choose (2 * a + 16 * E) (16 * E) : ℝ) := by
        exact_mod_cast hcountNat
      have hweight := quotientWeightedBinomialBound β a E hβ
      dsimp [f, g]
      rw [if_pos hE]
      calc
        (Nat.card (QuotientDefectPreimages Q h (D : Set _) E) : ℝ) *
            Real.exp (-β * (E : ℝ)) ≤
          (2 : ℝ) ^ (64 * E) *
            (Nat.choose (2 * a + 16 * E) (16 * E) : ℝ) *
              Real.exp (-β * (E : ℝ)) :=
          mul_le_mul_of_nonneg_right hcountR (by positivity)
        _ ≤ Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (E : ℝ) / 2) := by
          simpa [a] using hweight
    · have hsmall : E < 2 * D.card := by omega
      have hcount := quotientPreimageCount_zero_of_small Q h D E hsmall
      simp [f, g, hE, hcount]
  have htail := quotientExponentialActivityTail β a D.card hβ
  have hfsummable : Summable f := by
    apply Summable.of_nonneg_of_le (fun E => by positivity [f]) hterm
    simpa [g] using htail.1
  have hactivity : quotientDefectActivity β Q h (D : Set _) =
      ENNReal.ofReal (∑' E : ℕ, f E) := by
    calc
      quotientDefectActivity β Q h (D : Set _) =
          ∑' E : ℕ,
            (Nat.card (QuotientDefectPreimages Q h (D : Set _) E) : ENNReal) *
              ENNReal.ofReal (Real.exp (-β * (E : ℝ))) :=
        quotientDefectActivity_eq_energyTsum β Q h D
      _ = ∑' E : ℕ, ENNReal.ofReal (f E) := by
        apply tsum_congr
        intro E
        simp [f, ENNReal.ofReal_mul, Real.exp_nonneg]
      _ = ENNReal.ofReal (∑' E : ℕ, f E) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun E => by positivity [f]) hfsummable).symm
  have hreal : (∑' E : ℕ, f E) ≤
      2 * Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (D.card : ℝ)) := by
    calc
      (∑' E : ℕ, f E) ≤ ∑' E : ℕ, g E := hfsummable.tsum_le_tsum hterm htail.1
      _ ≤ 2 * Real.exp (2 * Real.exp (-β / 64) * (a : ℝ) - β * (D.card : ℝ)) := by
        simpa [g, a] using htail.2
  rw [hactivity]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The source `cor:activities` bound for connected nonempty quotient defect supports. -/
theorem quotientActivities :
    ∃ β₀ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)),
      β₀ ≤ β → D.Nonempty →
        ((quotientSupportGraph Q).induce (D : Set (TransverseQuotientSites Q))).Connected →
        quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) ≤
          ENNReal.ofReal
            (2 * Real.exp (2 * Real.exp (-β / 64) *
              (quotientReferenceArrowCount Q h D : ℝ) - β * (D.card : ℝ))) := by
  obtain ⟨β₀, hall⟩ := quotientActivities_allSupports
  refine ⟨β₀, ?_⟩
  intro β Q h D hβ _ _
  exact hall β Q h D hβ

end TiltedIsing.Impl.Tetris

end
