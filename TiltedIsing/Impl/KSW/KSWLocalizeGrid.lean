-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWGridAPI
public import TiltedIsing.Impl.KSW.KSWNodeData
public import TiltedIsing.Impl.KSW.KSWWellShapedAPI

/-! # KSW Lemma 6.3, S1: the grid product as a rectangular sum

For `E` with `det E = d > 0` and `χ` on the unit torus, the `d²` points
`chart(E⁻¹(c + (i,j)))`, `0 ≤ i,j < d`, with `c = (phaseCoord χ₁, phaseCoord χ₂)`, cover each
point of `characterGrid E χ` exactly `d` times. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

theorem ksw_chart_add (x y : I2 → ℝ) : torusChart (x + y) = torusChart x * torusChart y := by
  unfold torusChart
  ext <;> simp [ksw_phase_add]

/-- The grid point `chart(E⁻¹(c + v))`, `c` the chart coordinates of `χ`, `v ∈ ℤ²`. -/
def kswGridF (E : PeriodMatrix) (χ : TorusPoint) (v : I2 → ℤ) : TorusPoint :=
  torusChart ((realPeriod E)⁻¹ *ᵥ (kswNodeCoord χ + kswLat v))

theorem kswGridF_add {E : PeriodMatrix} (χ : TorusPoint) (v w : I2 → ℤ) :
    kswGridF E χ (v + w) = kswTranslate (kswTransVec E w) (kswGridF E χ v) := by
  unfold kswGridF kswTranslate kswTransVec
  rw [← ksw_chart_add, ksw_lat_add, ← Matrix.mulVec_add, ← add_assoc]
  rfl

theorem kswGridF_scale {E : PeriodMatrix} (hE : 0 < E.det) (χ : TorusPoint) (v e : I2 → ℤ) :
    kswGridF E χ (v + fun i => E.det * e i) = kswGridF E χ v := by
  have hd : (E.det : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  set k : I2 → ℤ := ![E 1 1 * e 0 - E 0 1 * e 1, -(E 1 0 * e 0) + E 0 0 * e 1] with hk
  have h : (realPeriod E)⁻¹ *ᵥ kswLat (fun i => E.det * e i) = kswLat k := by
    ext i
    fin_cases i
    · simp [kswRealPeriod_inv hE, kswAdj, kswLat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hk]
      field_simp
      ring
    · simp [kswRealPeriod_inv hE, kswAdj, kswLat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hk]
      field_simp
  unfold kswGridF
  rw [ksw_lat_add, ← add_assoc, Matrix.mulVec_add, h]
  exact ksw_torusChart_add_lat _ _

theorem kswGridF_mem {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint} (hχ : unitTorus χ)
    (v : I2 → ℤ) : kswGridF E χ v ∈ characterGrid E χ := by
  rw [mem_characterGrid_iff hE hχ]
  refine ⟨ksw_torusChart_unit _, ?_⟩
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  unfold kswGridF
  rw [kswPeriods_chart, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    ksw_torusChart_add_lat]
  exact ksw_torusChart_nodeCoord hχ

theorem kswGrid_related {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint} (hχ : unitTorus χ)
    {p p' : TorusPoint} (hp : p ∈ characterGrid E χ) (hp' : p' ∈ characterGrid E χ) :
    ∃ w : I2 → ℤ, p' = kswTranslate (kswTransVec E w) p := by
  rw [mem_characterGrid_iff hE hχ] at hp hp'
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  have hpz := kswUnit_ne_zero hp.1
  have hχz := kswUnit_ne_zero hχ
  set q : TorusPoint := p' / p with hq
  have hqu : unitTorus q := kswUnit_div hp'.1 hp.1
  have hper : periods E q = 1 := by
    rw [hq, kswPeriods_div, hp.2, hp'.2]
    ext
    · exact div_self hχz.1
    · exact div_self hχz.2
  have h1 : torusChart (realPeriod E *ᵥ kswNodeCoord q) = torusChart 0 := by
    rw [← kswPeriods_chart, ksw_torusChart_nodeCoord hqu, hper]
    unfold torusChart
    ext <;> simp [phase]
  obtain ⟨k, hk⟩ := ksw_torusChart_eq_iff.1 h1
  refine ⟨k, ?_⟩
  have hx : kswNodeCoord q = kswTransVec E k := by
    unfold kswTransVec
    have : (fun i => (k i : ℝ)) = realPeriod E *ᵥ kswNodeCoord q := by
      rw [hk]; ext i; simp [kswLat]
    rw [this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  unfold kswTranslate
  rw [← hx, ksw_torusChart_nodeCoord hqu, hq]
  ext
  · simp only [Prod.fst_mul, Prod.fst_div]; field_simp [hpz.1]
  · simp only [Prod.snd_mul, Prod.snd_div]; field_simp [hpz.2]

/-! ### Counting fibers -/

section Count

variable {E : PeriodMatrix} (hE : 0 < E.det)

/-- Integer representative vector of a residue pair. -/
def kswVecZ (d : ℕ) [NeZero d] (a : ZMod d × ZMod d) : I2 → ℤ := ![(a.1.val : ℤ), (a.2.val : ℤ)]

/-- Residue pair of an integer vector. -/
def kswCastZ (d : ℕ) (v : I2 → ℤ) : ZMod d × ZMod d := ((v 0 : ZMod d), (v 1 : ZMod d))

theorem kswCastZ_add (d : ℕ) (v w : I2 → ℤ) :
    kswCastZ d (v + w) = kswCastZ d v + kswCastZ d w := by
  simp [kswCastZ, Prod.ext_iff]

theorem kswCastZ_vecZ (d : ℕ) [NeZero d] (a : ZMod d × ZMod d) : kswCastZ d (kswVecZ d a) = a := by
  simp [kswCastZ, kswVecZ]

include hE in
theorem kswGridF_cast (χ : TorusPoint) (v : I2 → ℤ) :
    haveI : NeZero E.det.natAbs := ⟨(Int.natAbs_pos.mpr hE.ne').ne'⟩
    kswGridF E χ v = kswGridF E χ (kswVecZ E.det.natAbs (kswCastZ E.det.natAbs v)) := by
  haveI : NeZero E.det.natAbs := ⟨(Int.natAbs_pos.mpr hE.ne').ne'⟩
  have hd' : (E.det.natAbs : ℤ) = E.det := Int.natAbs_of_nonneg hE.le
  have hdiv : ∀ i, E.det ∣ v i - kswVecZ E.det.natAbs (kswCastZ E.det.natAbs v) i := by
    intro i
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (kswVecZ E.det.natAbs (kswCastZ E.det.natAbs v) i) (v i) E.det.natAbs).1 (by
        fin_cases i <;> simp [kswVecZ, kswCastZ])
    rw [hd'] at h
    exact h
  choose e he using hdiv
  have : v = kswVecZ E.det.natAbs (kswCastZ E.det.natAbs v) + fun i => E.det * e i := by
    ext i; have := he i; simp only [Pi.add_apply]; linarith
  conv_lhs => rw [this]
  exact kswGridF_scale hE χ _ e

end Count

section Count2

variable {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint} (hχ : unitTorus χ)

/-- The grid point attached to a residue pair. -/
def kswGridA (E : PeriodMatrix) (χ : TorusPoint) [NeZero E.det.natAbs]
    (a : ZMod E.det.natAbs × ZMod E.det.natAbs) : TorusPoint :=
  kswGridF E χ (kswVecZ _ a)

include hE in
theorem kswGridA_add [NeZero E.det.natAbs] (a : ZMod E.det.natAbs × ZMod E.det.natAbs)
    (w : I2 → ℤ) :
    kswGridA E χ (a + kswCastZ _ w) = kswTranslate (kswTransVec E w) (kswGridA E χ a) := by
  unfold kswGridA
  have h1 := kswGridF_cast hE χ (kswVecZ _ a + w)
  rw [kswCastZ_add, kswCastZ_vecZ] at h1
  rw [← h1, kswGridF_add]

/-- The fiber of `kswGridA` over `p`. -/
def kswFiber (E : PeriodMatrix) (χ : TorusPoint) [NeZero E.det.natAbs] (p : TorusPoint) :
    Finset (ZMod E.det.natAbs × ZMod E.det.natAbs) :=
  Finset.univ.filter fun a => kswGridA E χ a = p

include hE in
theorem kswFiber_card_translate [NeZero E.det.natAbs] (p : TorusPoint) (w : I2 → ℤ) :
    (kswFiber E χ (kswTranslate (kswTransVec E w) p)).card = (kswFiber E χ p).card := by
  symm
  refine Finset.card_bij (fun a _ => a + kswCastZ _ w) ?_ ?_ ?_
  · intro a ha
    simp only [kswFiber, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [kswGridA_add hE, ha]
  · intro a _ b _ h
    exact add_right_cancel h
  · intro b hb
    refine ⟨b - kswCastZ _ w, ?_, by simp⟩
    simp only [kswFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have := kswGridA_add hE (χ := χ) (b - kswCastZ _ w) w
    rw [sub_add_cancel] at this
    rw [this] at hb
    exact kswTranslate_injective _ hb

include hE hχ in
theorem kswFiber_card [NeZero E.det.natAbs] {p : TorusPoint} (hp : p ∈ characterGrid E χ) :
    (kswFiber E χ p).card = E.det.natAbs := by
  have hmaps : ∀ a ∈ (Finset.univ : Finset (ZMod E.det.natAbs × ZMod E.det.natAbs)),
      kswGridA E χ a ∈ characterGrid E χ := fun a _ => kswGridF_mem hE hχ _
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  set p0 := kswGridA E χ 0 with hp0
  have hp0g : p0 ∈ characterGrid E χ := hmaps 0 (Finset.mem_univ _)
  have hconst : ∀ q ∈ characterGrid E χ, (kswFiber E χ q).card = (kswFiber E χ p0).card := by
    intro q hq
    obtain ⟨w, rfl⟩ := kswGrid_related hE hχ hp0g hq
    exact kswFiber_card_translate hE p0 w
  have hsum2 : ∑ q ∈ characterGrid E χ, (kswFiber E χ q).card =
      E.det.natAbs * (kswFiber E χ p0).card := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, kswGrid_card hE, smul_eq_mul]
  have hcard : (Finset.univ : Finset (ZMod E.det.natAbs × ZMod E.det.natAbs)).card =
      E.det.natAbs * E.det.natAbs := by
    simp [Finset.card_univ, ZMod.card]
  have hd0 : 0 < E.det.natAbs := Int.natAbs_pos.mpr hE.ne'
  have h2 : E.det.natAbs * E.det.natAbs = E.det.natAbs * (kswFiber E χ p0).card := by
    rw [← hcard, hsum]; exact hsum2
  have h3 := Nat.eq_of_mul_eq_mul_left hd0 h2
  rw [hconst p hp, ← h3]

include hE hχ in
theorem kswGridA_sum [NeZero E.det.natAbs] (G : TorusPoint → ℝ) :
    ∑ a : ZMod E.det.natAbs × ZMod E.det.natAbs, G (kswGridA E χ a) =
      (E.det.natAbs : ℝ) * ∑ p ∈ characterGrid E χ, G p := by
  have hmaps : ∀ a ∈ (Finset.univ : Finset (ZMod E.det.natAbs × ZMod E.det.natAbs)),
      kswGridA E χ a ∈ characterGrid E χ := fun a _ => kswGridF_mem hE hχ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have : ∀ a ∈ Finset.univ.filter (fun a => kswGridA E χ a = p), G (kswGridA E χ a) = G p := by
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have := kswFiber_card hE hχ hp
  simp only [kswFiber] at this
  rw [this]

end Count2

/-- (S1, grid to rectangular sum) `det E · log ∏_{grid} P = ∑_{i,j<|det E|} log P(chart(E⁻¹(c+(i,j))))`
for `c = (phaseCoord χ₁, phaseCoord χ₂)`, when `P > 0` on the grid. -/
theorem ksw_loc_grid_sum {P : TorusPoint → ℝ} {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) (hP : ∀ p ∈ characterGrid E χ, 0 < P p) :
    (E.det : ℝ) * Real.log (∏ p ∈ characterGrid E χ, P p) =
      ∑ i : Fin E.det.natAbs, ∑ j : Fin E.det.natAbs,
        Real.log (P (torusChart ((realPeriod E)⁻¹ *ᵥ
          ![phaseCoord χ.1 + (i : ℕ), phaseCoord χ.2 + (j : ℕ)]))) := by
  haveI : NeZero E.det.natAbs := ⟨(Int.natAbs_pos.mpr hE.ne').ne'⟩
  have hdR : ((E.det.natAbs : ℕ) : ℝ) = (E.det : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hE.le]
  rw [Real.log_prod (fun p hp => (hP p hp).ne'), ← hdR,
    ← kswGridA_sum hE hχ (fun p => Real.log (P p))]
  -- identify the summand
  have hpt : ∀ t : Fin E.det.natAbs × Fin E.det.natAbs,
      torusChart ((realPeriod E)⁻¹ *ᵥ
          ![phaseCoord χ.1 + ((t.1 : ℕ) : ℝ), phaseCoord χ.2 + ((t.2 : ℕ) : ℝ)]) =
        kswGridA E χ (((t.1 : ℕ) : ZMod E.det.natAbs), ((t.2 : ℕ) : ZMod E.det.natAbs)) := by
    intro t
    have h1 : torusChart ((realPeriod E)⁻¹ *ᵥ
          ![phaseCoord χ.1 + ((t.1 : ℕ) : ℝ), phaseCoord χ.2 + ((t.2 : ℕ) : ℝ)]) =
        kswGridF E χ (kswVec t) := by
      unfold kswGridF
      congr 2
      ext i; fin_cases i <;> simp [kswNodeCoord, kswLat, kswVec]
    rw [h1, kswGridF_cast hE χ (kswVec t)]
    unfold kswGridA
    congr 2
    simp [kswCastZ, kswVec]
  have hφ : Function.Bijective (fun i : Fin E.det.natAbs => ((i : ℕ) : ZMod E.det.natAbs)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by simp [ZMod.card]⟩
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at this
    exact Fin.ext this
  let e : Fin E.det.natAbs ≃ ZMod E.det.natAbs := Equiv.ofBijective _ hφ
  rw [← Fintype.sum_prod_type' (f := fun i j : Fin E.det.natAbs => Real.log (P (torusChart
    ((realPeriod E)⁻¹ *ᵥ ![phaseCoord χ.1 + (i : ℕ), phaseCoord χ.2 + (j : ℕ)]))))]
  simp only [hpt]
  exact (Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun _ => rfl)).symm

end

end TiltedIsing.KSWDraft
