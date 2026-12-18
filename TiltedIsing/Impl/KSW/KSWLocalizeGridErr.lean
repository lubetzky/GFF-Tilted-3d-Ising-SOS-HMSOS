-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeErr
public import TiltedIsing.Impl.KSW.KSWLocalizeGrid

/-! # KSW Lemma 6.3: the grid reduction

`log ∏_{grid} P − 2 det(E) bulk P = ∑_{p ∈ grid} kswErr (phaseCoord p)`, from the periodicity of the
Simpson weights (`ksw_sum_simp2` for the translation action on the grid), the grid sum
`ksw_loc_grid_sum`-type reindexing (`kswGridA_sum`) and the bulk identity `ksw_loc_bulk`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

/-- Simpson part of `kswErr`. -/
def kswSimpPart (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (x : I2 → ℝ) : ℝ :=
  kswSimp2 (fun r s => Real.log (P (torusChart (x + kswF E n (r, s))))) 0 0 (1 / (n : ℝ))

/-- Cell-mean part of `kswErr`. -/
def kswAvgPart (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (x : I2 → ℝ) : ℝ :=
  kswCellAvg2 (fun r s => Real.log (P (torusChart (x + kswF E n (r, s))))) 0 0 (1 / (n : ℝ))

theorem kswErr_eq_parts (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (x : I2 → ℝ) :
    kswErr P E n x = kswSimpPart P E n x - kswAvgPart P E n x := rfl

theorem kswParts_fun_periodic (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (x : I2 → ℝ)
    (k : I2 → ℤ) : (fun r s => Real.log (P (torusChart (x + kswLat k + kswF E n (r, s))))) =
      fun r s => Real.log (P (torusChart (x + kswF E n (r, s)))) := by
  funext r s
  rw [add_right_comm]
  exact congrArg Real.log (ksw_chart_periodic P _ k)

theorem kswAvgPart_chart_eq (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) {x y : I2 → ℝ}
    (h : torusChart x = torusChart y) : kswAvgPart P E n x = kswAvgPart P E n y := by
  obtain ⟨k, hk⟩ := ksw_torusChart_eq_iff.1 h
  unfold kswAvgPart
  rw [hk, kswParts_fun_periodic]

theorem kswSimpPart_shift (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (X Y : ℝ) :
    kswSimpPart P E n (kswF E n (X, Y)) =
      kswSimp2 (fun r s => Real.log (P (torusChart (kswF E n (r, s))))) X Y (1 / (n : ℝ)) := by
  unfold kswSimpPart
  rw [ksw_simp2_shift _ X Y]
  congr 1
  funext r s
  rw [← kswF_add]

theorem kswAvgPart_shift (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (X Y : ℝ) :
    kswAvgPart P E n (kswF E n (X, Y)) =
      kswCellAvg2 (fun r s => Real.log (P (torusChart (kswF E n (r, s))))) X Y (1 / (n : ℝ)) := by
  unfold kswAvgPart
  rw [ksw_cellAvg2_shift _ X Y]
  congr 1
  funext r s
  rw [← kswF_add]

theorem kswF_of_vec {E : PeriodMatrix} (hE : 0 < E.det) {n : ℕ} (hn : 0 < n) (u : I2 → ℝ) :
    kswF E n (u 0 / n, u 1 / n) = (realPeriod E)⁻¹ *ᵥ u := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (![u 0 / n, u 1 / n] : I2 → ℝ) = (n : ℝ)⁻¹ • u := by
    ext i; fin_cases i <;> simp [div_eq_inv_mul]
  unfold kswF
  simp only
  rw [e, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn', one_smul]

/-- The grid point `chart(E⁻¹(c + (i,j)))` as `kswGridA`. -/
theorem kswGridA_eq_chart {E : PeriodMatrix} (hE : 0 < E.det) (χ : TorusPoint)
    [NeZero E.det.natAbs] (i j : Fin E.det.natAbs) :
    torusChart ((realPeriod E)⁻¹ *ᵥ
        ![phaseCoord χ.1 + ((i : ℕ) : ℝ), phaseCoord χ.2 + ((j : ℕ) : ℝ)]) =
      kswGridA E χ (((i : ℕ) : ZMod E.det.natAbs), ((j : ℕ) : ZMod E.det.natAbs)) := by
  have h1 : torusChart ((realPeriod E)⁻¹ *ᵥ
        ![phaseCoord χ.1 + ((i : ℕ) : ℝ), phaseCoord χ.2 + ((j : ℕ) : ℝ)]) =
      kswGridF E χ (kswVec (i, j)) := by
    unfold kswGridF
    congr 2
    ext k; fin_cases k <;> simp [kswNodeCoord, kswLat, kswVec]
  rw [h1, kswGridF_cast hE χ (kswVec (i, j))]
  unfold kswGridA
  congr 2
  simp [kswCastZ, kswVec]

/-- Averages: `∑_{p ∈ grid} avgPart(x_p) = det · 2 bulk`. -/
theorem ksw_grid_avg (hS : KSWHyp P zeros H) {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ characterGrid E χ, kswAvgPart P E n ![phaseCoord p.1, phaseCoord p.2] =
      (E.det : ℝ) * (2 * bulk P) := by
  haveI : NeZero E.det.natAbs := ⟨(Int.natAbs_pos.mpr hE.ne').ne'⟩
  have hNR := ksw_cast_natAbs hE
  have hd0 : (E.det : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  set Gav : TorusPoint → ℝ := fun p => kswAvgPart P E n ![phaseCoord p.1, phaseCoord p.2] with hGav
  have hsum := kswGridA_sum hE hχ Gav
  have hbulk := ksw_loc_bulk hS hE hn (phaseCoord χ.1, phaseCoord χ.2)
  have hφ : Function.Bijective (fun i : Fin E.det.natAbs => ((i : ℕ) : ZMod E.det.natAbs)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by simp [ZMod.card]⟩
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at this
    exact Fin.ext this
  let e : Fin E.det.natAbs ≃ ZMod E.det.natAbs := Equiv.ofBijective _ hφ
  have hterm : ∀ i j : Fin E.det.natAbs,
      Gav (kswGridA E χ (((i : ℕ) : ZMod E.det.natAbs), ((j : ℕ) : ZMod E.det.natAbs))) =
        kswCellAvg2 (fun r s => Real.log (P (torusChart (kswF E n (r, s)))))
          ((phaseCoord χ.1 + ((i : ℕ) : ℝ)) / n) ((phaseCoord χ.2 + ((j : ℕ) : ℝ)) / n)
          (1 / (n : ℝ)) := by
    intro i j
    rw [← kswGridA_eq_chart hE χ i j]
    simp only [hGav]
    have hu := ksw_torusChart_nodeCoord (kswTorusChart_unit
      ((realPeriod E)⁻¹ *ᵥ ![phaseCoord χ.1 + ((i : ℕ) : ℝ), phaseCoord χ.2 + ((j : ℕ) : ℝ)]))
    rw [kswAvgPart_chart_eq P E n (y := (realPeriod E)⁻¹ *ᵥ
      ![phaseCoord χ.1 + ((i : ℕ) : ℝ), phaseCoord χ.2 + ((j : ℕ) : ℝ)])
      (by rw [show (![phaseCoord (torusChart _).1, phaseCoord (torusChart _).2] : I2 → ℝ) =
        kswNodeCoord (torusChart _) from rfl]; exact hu)]
    have := kswF_of_vec hE hn (![phaseCoord χ.1 + ((i : ℕ) : ℝ), phaseCoord χ.2 + ((j : ℕ) : ℝ)])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [← this, kswAvgPart_shift]
  have hsum2 : ∑ a : ZMod E.det.natAbs × ZMod E.det.natAbs, Gav (kswGridA E χ a) =
      ∑ i : Fin E.det.natAbs, ∑ j : Fin E.det.natAbs,
        kswCellAvg2 (fun r s => Real.log (P (torusChart (kswF E n (r, s)))))
          ((phaseCoord χ.1 + ((i : ℕ) : ℝ)) / n) ((phaseCoord χ.2 + ((j : ℕ) : ℝ)) / n)
          (1 / (n : ℝ)) := by
    rw [← Fintype.sum_equiv (Equiv.prodCongr e e) (fun t => Gav (kswGridA E χ
      (((t.1 : ℕ) : ZMod E.det.natAbs), ((t.2 : ℕ) : ZMod E.det.natAbs)))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
  rw [hsum2, hbulk, hNR] at hsum
  have : (E.det : ℝ) * ((E.det : ℝ) * (2 * bulk P)) =
      (E.det : ℝ) * ∑ p ∈ characterGrid E χ, Gav p := by
    rw [← hsum]; ring
  exact (mul_left_cancel₀ hd0 this).symm

theorem kswF_int {E : PeriodMatrix} (hE : 0 < E.det) {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    kswF E n ((a : ℝ) / n, (b : ℝ) / n) = kswTransVec E ![a, b] := by
  have := kswF_of_vec hE hn (fun i => ((![a, b] i : ℤ) : ℝ))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this]
  unfold kswTransVec
  congr 2

/-- Simpson part: `∑_{p ∈ grid} simpPart(x_p) = ∑_{p ∈ grid} log P p`. -/
theorem ksw_grid_simp {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ characterGrid E χ, kswSimpPart P E n (kswNodeCoord p) =
      ∑ p ∈ characterGrid E χ, Real.log (P p) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  set g : ℝ → ℝ → ℝ := fun r s => Real.log (P (torusChart (kswF E n (r, s)))) with hg
  set X : TorusPoint → ℝ := fun p => (realPeriod E *ᵥ kswNodeCoord p) 0 / n with hX
  set Y : TorusPoint → ℝ := fun p => (realPeriod E *ᵥ kswNodeCoord p) 1 / n with hY
  have hFXY : ∀ p, kswF E n (X p, Y p) = kswNodeCoord p := by
    intro p
    have := kswF_of_vec hE hn (realPeriod E *ᵥ kswNodeCoord p)
    simp only [hX, hY]
    rw [this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hsimp : ∀ p, kswSimpPart P E n (kswNodeCoord p) =
      kswSimp2 g (X p) (Y p) (1 / (n : ℝ)) := by
    intro p
    have := kswSimpPart_shift P E n (X p) (Y p)
    rw [hFXY p] at this
    exact this
  have hd : ∀ d : ℝ, (d = -(1 / (n : ℝ)) ∨ d = 0 ∨ d = 1 / (n : ℝ)) → ∃ a : ℤ, d = (a : ℝ) / n := by
    rintro d (h | h | h)
    · exact ⟨-1, by rw [h]; push_cast; ring⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  rw [Finset.sum_congr rfl fun p _ => hsimp p]
  have key := ksw_sum_simp2 (characterGrid E χ) X Y g (1 / (n : ℝ)) (by
    intro d₁ d₂ h1 h2
    obtain ⟨a, rfl⟩ := hd d₁ h1
    obtain ⟨b, rfl⟩ := hd d₂ h2
    refine ⟨kswTranslate (kswTransVec E ![a, b]), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      exact kswTranslate_mem_characterGrid hE hχ _ hp
    · intro p _ q _ h
      exact kswTranslate_injective _ h
    · intro q hq
      have := kswTranslate_image_characterGrid hE hχ ![a, b]
      rw [← this] at hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
      exact ⟨p, hp, hpq⟩
    · intro p hp
      have hpu : unitTorus p := ((mem_characterGrid_iff hE hχ).1 hp).1
      have hq := kswTranslate_mem_characterGrid hE hχ ![a, b] hp
      have hqu : unitTorus (kswTranslate (kswTransVec E ![a, b]) p) :=
        ((mem_characterGrid_iff hE hχ).1 hq).1
      simp only [hg]
      have e1 : kswF E n (X p + (a : ℝ) / n, Y p + (b : ℝ) / n) =
          kswNodeCoord p + kswTransVec E ![a, b] := by
        rw [kswF_add E n (X p, Y p) ((a : ℝ) / n, (b : ℝ) / n)]
        rw [hFXY p, kswF_int hE hn]
      have e2 := hFXY (kswTranslate (kswTransVec E ![a, b]) p)
      rw [e1, e2, ksw_chart_add, ksw_torusChart_nodeCoord hpu,
        ksw_torusChart_nodeCoord hqu]
      rfl)
  rw [key]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpu : unitTorus p := ((mem_characterGrid_iff hE hχ).1 hp).1
  simp only [hg]
  rw [hFXY p, ksw_torusChart_nodeCoord hpu]

/-- (R1) Grid reduction. -/
theorem ksw_grid_err (hS : KSWHyp P zeros H) {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) {n : ℕ} (hn : 0 < n) (hP : ∀ p ∈ characterGrid E χ, 0 < P p) :
    Real.log (∏ p ∈ characterGrid E χ, P p) - 2 * (E.det : ℝ) * bulk P =
      ∑ p ∈ characterGrid E χ, kswErr P E n ![phaseCoord p.1, phaseCoord p.2] := by
  rw [Real.log_prod (fun p hp => (hP p hp).ne')]
  simp only [kswErr_eq_parts]
  rw [Finset.sum_sub_distrib]
  have h1 := ksw_grid_simp (P := P) hE hχ hn
  have h2 := ksw_grid_avg hS hE hχ hn
  simp only [kswNodeCoord] at h1
  rw [h1, h2]
  ring

end

end TiltedIsing.KSWDraft

