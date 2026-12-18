-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.KSWGrid

/-! # KSW grid API

Cardinality of the character grid, invariance under translation by `E⁻¹ w`, and node shift. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

/-- Index of the image of an injective integer `2×2` matrix is `|det|`. -/
theorem kswGrid_card_quot_range (A : Matrix I2 I2 ℤ) (hA : A.det ≠ 0) :
    Nat.card ((I2 → ℤ) ⧸ (LinearMap.range (Matrix.toLin' A)).toAddSubgroup) = A.det.natAbs := by
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [Matrix.toLin'_apply] at hv
    have h1 : A.det • v = 0 := by
      have := congrArg (fun w => A.adjugate *ᵥ w) hv
      simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    rcases smul_eq_zero.mp h1 with h | h
    · exact absurd h hA
    · exact h
  let e : (I2 → ℤ) ≃ₗ[ℤ] LinearMap.range (Matrix.toLin' A) :=
    LinearEquiv.ofInjective (Matrix.toLin' A) hinj
  have h := Submodule.natAbs_det_equiv (LinearMap.range (Matrix.toLin' A)) e.toAddEquiv
  have hc : ((LinearMap.range (Matrix.toLin' A)).subtype ∘ₗ
      (e.toAddEquiv : (I2 → ℤ) →+ _).toIntLinearMap) = Matrix.toLin' A := by
    ext v; rfl
  rw [hc, LinearMap.det_toLin'] at h
  exact h.symm

/-- The kernel subgroup `{v | E v ∈ det E · ℤ²}`, written as the image of the adjugate. -/
def kswKerSub (E : PeriodMatrix) : AddSubgroup (I2 → ℤ) :=
  (LinearMap.range (Matrix.toLin' E.adjugate)).toAddSubgroup

/-- The subgroup `det E · ℤ²`. -/
def kswScaleSub (E : PeriodMatrix) : AddSubgroup (I2 → ℤ) :=
  (LinearMap.range (Matrix.toLin' (E.det • (1 : Matrix I2 I2 ℤ)))).toAddSubgroup

theorem kswScaleSub_le (E : PeriodMatrix) : kswScaleSub E ≤ kswKerSub E := by
  rintro v ⟨w, rfl⟩
  refine ⟨E *ᵥ w, ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec]

theorem mem_kswScaleSub {E : PeriodMatrix} {v : I2 → ℤ} :
    v ∈ kswScaleSub E ↔ ∀ i, E.det ∣ v i := by
  constructor
  · rintro ⟨w, rfl⟩ i
    simp [Matrix.toLin'_apply]
  · intro h
    refine ⟨fun i => v i / E.det, ?_⟩
    ext i
    simp only [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul]
    exact Int.mul_ediv_cancel' (h i)

theorem mem_kswKerSub {E : PeriodMatrix} (hE : E.det ≠ 0) {v : I2 → ℤ} :
    v ∈ kswKerSub E ↔ ∀ i, E.det ∣ (E *ᵥ v) i := by
  constructor
  · rintro ⟨w, rfl⟩ i
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    let w : I2 → ℤ := fun i => (E *ᵥ v) i / E.det
    have hw : E *ᵥ v = E.det • w := by
      ext i
      exact (Int.mul_ediv_cancel' (h i)).symm
    refine ⟨w, ?_⟩
    have h2 : E.det • (E.adjugate *ᵥ w) = E.det • v := by
      rw [← Matrix.mulVec_smul, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    exact smul_right_injective _ hE h2

theorem kswKerSub_index {E : PeriodMatrix} (hE : E.det ≠ 0) :
    (kswKerSub E).index = E.det.natAbs := by
  rw [kswKerSub, AddSubgroup.index, kswGrid_card_quot_range]
  · simp [Matrix.det_adjugate]
  · simpa [Matrix.det_adjugate] using hE

theorem kswScaleSub_index {E : PeriodMatrix} (hE : E.det ≠ 0) :
    (kswScaleSub E).index = E.det.natAbs ^ 2 := by
  have hdet : (E.det • (1 : Matrix I2 I2 ℤ)).det = E.det ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one]; simp
  rw [kswScaleSub, AddSubgroup.index, kswGrid_card_quot_range, hdet]
  · simp [Int.natAbs_pow]
  · rw [hdet]; exact pow_ne_zero _ hE

theorem kswScaleSub_relIndex {E : PeriodMatrix} (hE : E.det ≠ 0) :
    (kswScaleSub E).relIndex (kswKerSub E) = E.det.natAbs := by
  have h := AddSubgroup.relIndex_mul_index (kswScaleSub_le E)
  rw [kswKerSub_index hE, kswScaleSub_index hE] at h
  have hd : 0 < E.det.natAbs := Int.natAbs_pos.mpr hE
  nlinarith

/-- Residue vector of a pair in `Fin d × Fin d`. -/
def kswVec {d : ℕ} (t : Fin d × Fin d) : I2 → ℤ := ![((t.1 : ℕ) : ℤ), ((t.2 : ℕ) : ℤ)]

/-- The residues `t ∈ ℤ²/dℤ²` with `E t ≡ 0` (mod `d`), as in `characterGrid`. -/
def kswResidues (E : PeriodMatrix) : Finset (Fin E.det.natAbs × Fin E.det.natAbs) :=
  (Finset.univ : Finset (Fin E.det.natAbs × Fin E.det.natAbs)).filter fun t =>
    (E.det.natAbs : ℤ) ∣ E 0 0 * (t.1 : ℤ) + E 0 1 * (t.2 : ℤ) ∧
      (E.det.natAbs : ℤ) ∣ E 1 0 * (t.1 : ℤ) + E 1 1 * (t.2 : ℤ)

theorem mem_kswResidues_iff {E : PeriodMatrix} (hE : 0 < E.det)
    (t : Fin E.det.natAbs × Fin E.det.natAbs) :
    t ∈ kswResidues E ↔ kswVec t ∈ kswKerSub E := by
  have hd' : (E.det.natAbs : ℤ) = E.det := Int.natAbs_of_nonneg hE.le
  rw [mem_kswKerSub hE.ne', kswResidues, Finset.mem_filter, Fin.forall_fin_two, hd']
  simp only [Finset.mem_univ, true_and, kswVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem kswGrid_nat_eq_of_dvd {E : PeriodMatrix} (hE : 0 < E.det) {x y : ℕ}
    (hx : x < E.det.natAbs) (hy : y < E.det.natAbs) (hxy : E.det ∣ (-(x : ℤ) + y)) :
    x = y := by
  have hd' : (E.det.natAbs : ℤ) = E.det := Int.natAbs_of_nonneg hE.le
  have h1 : ((y : ℤ) - x) % E.det = 0 := by
    have := Int.emod_eq_zero_of_dvd hxy
    rwa [neg_add_eq_sub] at this
  have h3 : (y : ℤ) % E.det = (x : ℤ) % E.det :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr h1
  have hx' : (x : ℤ) < E.det := by rw [← hd']; exact_mod_cast hx
  have hy' : (y : ℤ) < E.det := by rw [← hd']; exact_mod_cast hy
  rw [Int.emod_eq_of_lt (by positivity) hy', Int.emod_eq_of_lt (by positivity) hx'] at h3
  exact_mod_cast h3.symm

theorem kswGrid_card_residues {E : PeriodMatrix} (hE : 0 < E.det) :
    (kswResidues E).card = E.det.natAbs := by
  have hd0 : 0 < E.det.natAbs := Int.natAbs_pos.mpr hE.ne'
  have hd' : (E.det.natAbs : ℤ) = E.det := Int.natAbs_of_nonneg hE.le
  let Kg := kswKerSub E
  let Q := Kg ⧸ (kswScaleSub E).addSubgroupOf Kg
  have hQ : Nat.card Q = E.det.natAbs := by
    have := kswScaleSub_relIndex hE.ne'
    rwa [AddSubgroup.relIndex, AddSubgroup.index] at this
  let Φ : (kswResidues E) → Q := fun t =>
    QuotientAddGroup.mk ⟨kswVec t.1, (mem_kswResidues_iff hE t.1).mp t.2⟩
  have hbij : Function.Bijective Φ := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have h := QuotientAddGroup.eq.mp hab
      rw [AddSubgroup.mem_addSubgroupOf, mem_kswScaleSub] at h
      have h0 := h 0
      have h1 := h 1
      simp only [kswVec, Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, AddSubgroup.coe_add, AddSubgroup.coe_neg] at h0 h1
      refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · exact kswGrid_nat_eq_of_dvd hE a.1.isLt b.1.isLt h0
      · exact kswGrid_nat_eq_of_dvd hE a.2.isLt b.2.isLt h1
    · intro q
      obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hd' : (E.det.natAbs : ℤ) = E.det := Int.natAbs_of_nonneg hE.le
      have hr (i : I2) : (k.1 i % E.det).toNat < E.det.natAbs := by
        have h0 := Int.emod_nonneg (k.1 i) hE.ne'
        have h1 := Int.emod_lt_of_pos (k.1 i) hE
        omega
      have hrc (i : I2) : (((k.1 i % E.det).toNat : ℕ) : ℤ) = k.1 i % E.det :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hE.ne')
      let t : Fin E.det.natAbs × Fin E.det.natAbs := (⟨_, hr 0⟩, ⟨_, hr 1⟩)
      have hvec : kswVec t = k.1 - fun i => E.det * (k.1 i / E.det) := by
        ext i
        fin_cases i
        · have := Int.emod_add_mul_ediv (k.1 0) E.det
          simp only [kswVec, t, hrc, Pi.sub_apply, Fin.zero_eta, Matrix.cons_val_zero]
          linarith
        · have := Int.emod_add_mul_ediv (k.1 1) E.det
          simp only [kswVec, t, hrc, Pi.sub_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith
      have hsc : (fun i => E.det * (k.1 i / E.det)) ∈ kswScaleSub E :=
        mem_kswScaleSub.mpr fun i => dvd_mul_right _ _
      have hmem : kswVec t ∈ kswKerSub E := by
        rw [hvec]; exact sub_mem k.2 (kswScaleSub_le E hsc)
      refine ⟨⟨t, (mem_kswResidues_iff hE t).mpr hmem⟩, ?_⟩
      refine QuotientAddGroup.eq.mpr ?_
      rw [AddSubgroup.mem_addSubgroupOf, mem_kswScaleSub]
      intro i
      have : (-(⟨kswVec t, hmem⟩ : Kg) + k : Kg).1 = fun i => E.det * (k.1 i / E.det) := by
        ext j; simp [hvec]
      rw [this]; exact dvd_mul_right _ _
  have := Nat.card_eq_of_bijective Φ hbij
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  omega


theorem kswPhase_eq_iff {x y : ℝ} : phase x = phase y ↔ ∃ k : ℤ, x = y + k := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro h
    have : ((x : ℂ)) = (y : ℂ) + k := by
      apply mul_left_cancel₀ hpi
      linear_combination h
    exact_mod_cast this
  · intro h
    have : ((x : ℂ)) = (y : ℂ) + k := by exact_mod_cast h
    rw [this]; ring

theorem kswGrid_card {E : PeriodMatrix} (hE : 0 < E.det) (χ : TorusPoint) :
    (characterGrid E χ).card = E.det.natAbs := by
  have hd' : (E.det.natAbs : ℤ) = E.det := Int.natAbs_of_nonneg hE.le
  have hd0 : 0 < E.det.natAbs := Int.natAbs_pos.mpr hE.ne'
  have hdr : (0 : ℝ) < E.det.natAbs := by exact_mod_cast hd0
  have hdR : ((E.det.natAbs : ℕ) : ℝ) = (E.det : ℝ) := by rw [← Int.cast_natCast, hd']
  rw [← kswGrid_card_residues hE]
  unfold characterGrid
  refine Finset.card_image_of_injective _ ?_ |>.trans ?_
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨k1, hk1⟩ := kswPhase_eq_iff.mp h.1
    obtain ⟨k2, hk2⟩ := kswPhase_eq_iff.mp h.2
    have e1 : ((a1 : ℕ) : ℤ) = (b1 : ℕ) + E.det * k1 := by
      have : ((a1 : ℕ) : ℝ) = (b1 : ℕ) + E.det.natAbs * k1 := by
        field_simp at hk1 ⊢; linarith
      rw [hdR] at this
      exact_mod_cast this
    have e2 : ((a2 : ℕ) : ℤ) = (b2 : ℕ) + E.det * k2 := by
      have : ((a2 : ℕ) : ℝ) = (b2 : ℕ) + E.det.natAbs * k2 := by
        field_simp at hk2 ⊢; linarith
      rw [hdR] at this
      exact_mod_cast this
    have f1 := kswGrid_nat_eq_of_dvd hE b1.isLt a1.isLt ⟨k1, by linarith⟩
    have f2 := kswGrid_nat_eq_of_dvd hE b2.isLt a2.isLt ⟨k2, by linarith⟩
    exact Prod.ext (Fin.ext f1.symm) (Fin.ext f2.symm)
  · rfl

theorem kswPhase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kswPhase_intCast (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I)
    by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem kswPhase_zpow (x : ℝ) (n : ℤ) : phase x ^ n = phase ((n : ℝ) * x) := by
  unfold phase
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem kswPeriods_chart (E : PeriodMatrix) (x : I2 → ℝ) :
    periods E (torusChart x) = torusChart (realPeriod E *ᵥ x) := by
  have h (a b : ℤ) (u v : ℝ) : phase u ^ a * phase v ^ b = phase (a * u + b * v) := by
    rw [kswPhase_zpow, kswPhase_zpow, kswPhase_add]
  ext
  · simpa [periods, torusChart, realPeriod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h (E 0 0) (E 0 1) (x 0) (x 1)
  · simpa [periods, torusChart, realPeriod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      h (E 1 0) (E 1 1) (x 0) (x 1)

theorem kswPeriods_mul (E : PeriodMatrix) (p q : TorusPoint) :
    periods E (p * q) = periods E p * periods E q := by
  ext <;> simp [periods, mul_zpow] <;> ring

theorem kswPeriods_div (E : PeriodMatrix) (p q : TorusPoint) :
    periods E (p / q) = periods E p / periods E q := by
  ext <;> simp [periods, div_zpow] <;> ring

theorem kswUnit_mul {p q : TorusPoint} (hp : unitTorus p) (hq : unitTorus q) :
    unitTorus (p * q) := by
  simp [unitTorus, hp.1, hp.2, hq.1, hq.2]

theorem kswUnit_div {p q : TorusPoint} (hp : unitTorus p) (hq : unitTorus q) :
    unitTorus (p / q) := by
  simp [unitTorus, hp.1, hp.2, hq.1, hq.2]

theorem kswTorusChart_unit (x : I2 → ℝ) : unitTorus (torusChart x) := by
  simp [unitTorus, torusChart, phase, Complex.norm_exp]

theorem kswUnit_ne_zero {p : TorusPoint} (hp : unitTorus p) : p.1 ≠ 0 ∧ p.2 ≠ 0 :=
  ⟨norm_ne_zero_iff.mp (by rw [hp.1]; exact one_ne_zero),
    norm_ne_zero_iff.mp (by rw [hp.2]; exact one_ne_zero)⟩

theorem kswPeriods_unit (E : PeriodMatrix) {p : TorusPoint} (hp : unitTorus p) :
    unitTorus (periods E p) := by
  simp [unitTorus, periods, hp.1, hp.2]

/-- Translation of a torus point by the chart point `v`. -/
def kswTranslate (v : I2 → ℝ) (p : TorusPoint) : TorusPoint := p * torusChart v

/-- The translation vector `E⁻¹ w` for `w ∈ ℤ²`. -/
def kswTransVec (E : PeriodMatrix) (w : I2 → ℤ) : I2 → ℝ :=
  (realPeriod E)⁻¹ *ᵥ fun i => (w i : ℝ)

theorem kswRealPeriod_det (E : PeriodMatrix) : (realPeriod E).det = (E.det : ℝ) := by
  simp [realPeriod, Matrix.det_fin_two]

theorem kswPeriods_translate {E : PeriodMatrix} (hE : 0 < E.det) (w : I2 → ℤ) (p : TorusPoint) :
    periods E (kswTranslate (kswTransVec E w) p) = periods E p := by
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  have hM : realPeriod E *ᵥ kswTransVec E w = fun i => (w i : ℝ) := by
    rw [kswTransVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [kswTranslate, kswPeriods_mul, kswPeriods_chart, hM]
  have : torusChart (fun i => (w i : ℝ)) = 1 :=
    Prod.ext (kswPhase_intCast (w 0)) (kswPhase_intCast (w 1))
  rw [this, mul_one]

theorem kswTranslate_injective (v : I2 → ℝ) : Function.Injective (kswTranslate v) := by
  intro p q h
  have hu := kswUnit_ne_zero (kswTorusChart_unit v)
  unfold kswTranslate at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (mul_right_cancel₀ hu.1 h1) (mul_right_cancel₀ hu.2 h2)

/-- Translation by `E⁻¹ w` (`w ∈ ℤ²`) maps the character grid into itself. -/
theorem kswTranslate_mem_characterGrid {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) (w : I2 → ℤ) {p : TorusPoint} (hp : p ∈ characterGrid E χ) :
    kswTranslate (kswTransVec E w) p ∈ characterGrid E χ := by
  rw [mem_characterGrid_iff hE hχ] at hp ⊢
  exact ⟨kswUnit_mul hp.1 (kswTorusChart_unit _), by rw [kswPeriods_translate hE, hp.2]⟩

/-- Translation by `E⁻¹ w` permutes the character grid. -/
theorem kswTranslate_image_characterGrid {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) (w : I2 → ℤ) :
    (characterGrid E χ).image (kswTranslate (kswTransVec E w)) = characterGrid E χ := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact kswTranslate_mem_characterGrid hE hχ w hp
  · rw [Finset.card_image_of_injective _ (kswTranslate_injective _)]

/-- Products over the character grid are invariant under translation by `E⁻¹ w`. -/
theorem kswProd_translate_characterGrid {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) (w : I2 → ℤ) {M : Type*} [CommMonoid M] (f : TorusPoint → M) :
    ∏ p ∈ characterGrid E χ, f (kswTranslate (kswTransVec E w) p) =
      ∏ p ∈ characterGrid E χ, f p := by
  have := Finset.prod_image (s := characterGrid E χ) (f := f)
    (g := kswTranslate (kswTransVec E w)) (fun _ _ _ _ h => kswTranslate_injective _ h)
  rw [kswTranslate_image_characterGrid hE hχ] at this
  exact this.symm

/-- Node shift: the grid for the node-relative character is the grid divided by the node. -/
theorem kswCharacterGrid_nodeRatio {E : PeriodMatrix} (hE : 0 < E.det) {χ z : TorusPoint}
    (hχ : unitTorus χ) (hz : unitTorus z) :
    characterGrid E (nodeRatio E χ z) = (characterGrid E χ).image (fun q => q / z) := by
  have hnr : nodeRatio E χ z = χ / periods E z := rfl
  have hnu : unitTorus (nodeRatio E χ z) := by rw [hnr]; exact kswUnit_div hχ (kswPeriods_unit E hz)
  have hzz := kswUnit_ne_zero hz
  ext p
  rw [mem_characterGrid_iff hE hnu, Finset.mem_image]
  constructor
  · rintro ⟨hp, hper⟩
    refine ⟨p * z, ?_, ?_⟩
    · rw [mem_characterGrid_iff hE hχ]
      refine ⟨kswUnit_mul hp hz, ?_⟩
      rw [kswPeriods_mul, hper, hnr]
      have hpz := kswUnit_ne_zero (kswPeriods_unit E hz)
      ext
      · exact div_mul_cancel₀ _ hpz.1
      · exact div_mul_cancel₀ _ hpz.2
    · ext
      · exact mul_div_cancel_right₀ _ hzz.1
      · exact mul_div_cancel_right₀ _ hzz.2
  · rintro ⟨q, hq, rfl⟩
    rw [mem_characterGrid_iff hE hχ] at hq
    exact ⟨kswUnit_div hq.1 hz, by rw [kswPeriods_div, hq.2, hnr]⟩

/-- Products over the node-relative grid. -/
theorem kswProd_characterGrid_nodeRatio {E : PeriodMatrix} (hE : 0 < E.det) {χ z : TorusPoint}
    (hχ : unitTorus χ) (hz : unitTorus z) {M : Type*} [CommMonoid M] (f : TorusPoint → M) :
    ∏ p ∈ characterGrid E (nodeRatio E χ z), f p = ∏ q ∈ characterGrid E χ, f (q / z) := by
  have hzz := kswUnit_ne_zero hz
  rw [kswCharacterGrid_nodeRatio hE hχ hz]
  refine Finset.prod_image fun a _ b _ h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext ((div_left_inj' hzz.1).mp h1) ((div_left_inj' hzz.2).mp h2)

end

end TiltedIsing.KSWDraft

end
