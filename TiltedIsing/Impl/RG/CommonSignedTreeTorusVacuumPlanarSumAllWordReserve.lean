-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Common input reserve for every ordered source length -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem allWord_sectorDegreeMass
    (B : SourceWord → Raw) (κ : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    {m : ℕ} (typ : Fin m → Fin 3)
    (hSector : Summable (correctionSectorRow B typ κ ρ s)) :
    let eng (k : ℕ) := (ρ * Real.sqrt s)^(k+2) / s^2
    let child (k : ℕ) := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
    let mass (k : ℕ) := eng k * ∑' z, child k z
    (∀ k, Summable (child k)) ∧ Summable mass ∧
      (∑' k, mass k) = ∑' z, correctionSectorRow B typ κ ρ s z := by
  intro eng child mass
  have hEng (k : ℕ) : 0 < eng k := by unfold eng; positivity
  have hEngEq (k : ℕ) : eng k = ρ^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2) := by
    unfold eng
    rw [← initialOutgoingEngineering_eq _ hs, mul_pow]
    ring
  have hChild₀ k z : 0 ≤ child k z := by
    unfold child correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have he (z : Σ k, CorrectionPositiveWord k m) :
      correctionSectorRow B typ κ ρ s z = eng z.1 * child z.1 z.2 := by
    rw [hEngEq]
    rfl
  have h := hSector.congr he
  obtain ⟨hFib,hSum⟩ := (summable_sigma_of_nonneg
    (fun z : Σ k, CorrectionPositiveWord k m => mul_nonneg (hEng z.1).le (hChild₀ z.1 z.2))).mp h
  have hm (k : ℕ) : (∑' z, eng k * child k z) = mass k := tsum_mul_left
  refine ⟨fun k => (summable_mul_left_iff (hEng k).ne').mp (hFib k),hSum.congr hm,?_⟩
  rw [← tsum_congr hm, ← h.tsum_sigma]
  exact tsum_congr fun z => (he z).symm

private theorem allWord_sourceReserve (C D q x : ℝ) (hD : 0 < D)
    (hC : 0 ≤ C) (hq : q < x) :
    let t := min 1 (min (1/(6*D)) ((x-q)/(6*D*(C+1))))
    let r := 3*D*t
    0 ≤ r ∧ r ≤ 1/2 ∧ 2*C*r ≤ x-q := by
  intro t r
  have ht : 0 < t := lt_min one_pos (lt_min (by positivity) (by positivity [sub_pos.mpr hq]))
  have hr : 0 ≤ r := by unfold r; positivity
  have hr₁ : r ≤ 1/2 := by
    have h : t ≤ 1/(6*D) := (min_le_right _ _).trans (min_le_left _ _)
    have hD' : 0 < 6*D := by positivity
    have hh := (le_div_iff₀ hD').mp h
    unfold r
    nlinarith only [hh]
  have hGap : 2*C*r ≤ x-q := by
    have h : t ≤ (x-q)/(6*D*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (by positivity : 0 < 6*D*(C+1))).mp h
    calc
      _ ≤ t * (6*D*(C+1)) := by
        unfold r
        nlinarith only [show 0 ≤ D*t from mul_nonneg hD.le ht.le]
      _ ≤ _ := hh
  exact ⟨hr,hr₁,hGap⟩

private theorem allWord_geometricBudget {r C q x : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1/2) (hC : 0 ≤ C) (hGap : 2*C*r ≤ x-q) :
    let b (m : ℕ) := C * r^(m+1)
    Summable b ∧ (∑' m, b m) ≤ x-q := by
  intro b
  have hrlt : r < 1 := hr₁.trans_lt (by norm_num)
  refine ⟨((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one hr hrlt)).mul_left C,?_⟩
  calc
    (∑' m, b m) = C * (r * (1-r)⁻¹) := by
      have he (m : ℕ) : b m = (C*r) * r^m := by unfold b; rw [pow_succ]; ring
      rw [tsum_congr he,tsum_mul_left,tsum_geometric_of_lt_one hr hrlt]
      ring
    _ ≤ 2*C*r := by
      have hinv : (1-r)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hrlt)).mpr (by linarith)
      calc
        _ ≤ C * (r * 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hr) hC
        _ = _ := by ring
    _ ≤ _ := hGap

private theorem allWord_orientationOrder_mass_le {m : ℕ}
    (mass : (Fin (m+1) → Fin 3) → ℕ → ℝ) {t C D : ℝ} (ht : 0 ≤ t)
    (hMass : ∀ typ, (∑' k, mass typ k) ≤ C * D^(m+1)) :
    (∑' typ, ∑' k, t^(m+1) * mass typ k) ≤ C * (3*D*t)^(m+1) := by
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _typ : Fin (m+1) → Fin 3, t^(m+1) * (C * D^(m+1)) := by
      apply Finset.sum_le_sum
      intro typ _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hMass typ) (pow_nonneg ht _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      ring

private theorem allWord_degreeMass_exchange {J : Type} (weight : J → ℕ → ℝ)
    (hn : ∀ u k, 0 ≤ weight u k) (hrow : ∀ u, Summable (weight u))
    (hOrd : Summable (fun u => ∑' k, weight u k)) :
    (∀ k, Summable (fun u => weight u k)) ∧
      Summable (fun k => ∑' u, weight u k) ∧
      (∑' k, ∑' u, weight u k) = ∑' u, ∑' k, weight u k := by
  have h : Summable (fun z : J × ℕ => weight z.1 z.2) :=
    (summable_prod_of_nonneg (fun z : J × ℕ => hn z.1 z.2)).mpr ⟨hrow,hOrd⟩
  have h' : Summable (fun z : ℕ × J => weight z.2 z.1) := h.prod_symm
  have hProd := (summable_prod_of_nonneg (fun z : ℕ × J => hn z.2 z.1)).mp h'
  refine ⟨hProd.1,hProd.2,?_⟩
  calc
    _ = ∑' z : ℕ × J, weight z.2 z.1 := h'.tsum_prod.symm
    _ = ∑' z : J × ℕ, weight z.1 z.2 :=
      (Equiv.prodComm ℕ J).tsum_eq (fun z : J × ℕ => weight z.1 z.2)
    _ = _ := h.tsum_prod

private theorem allWord_weightedOrientationMass
    (mass : (m : ℕ) → (Fin m → Fin 3) → ℕ → ℝ)
    (hMass₀ : ∀ m typ k, 0 ≤ mass m typ k)
    (hMassS : ∀ m typ, Summable (mass m typ))
    {t C D q x : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hMass : ∀ m, 0 < m → ∀ typ : Fin m → Fin 3, (∑' k, mass m typ k) ≤ C * D^m)
    (hr : 0 ≤ 3*D*t) (hr₁ : 3*D*t ≤ 1/2) (hGap : 2*C*(3*D*t) ≤ x-q) :
    let J := Σ m : ℕ, Fin (m+1) → Fin 3
    let marked (k : ℕ) := ∑' u : J, t^(u.1+1) * mass (u.1+1) u.2 k
    (∀ k, Summable (fun u : J => t^(u.1+1) * mass (u.1+1) u.2 k)) ∧
      Summable marked ∧ (∑' k, marked k) ≤ x-q := by
  intro J marked
  let weight (u : J) (k : ℕ) := t^(u.1+1) * mass (u.1+1) u.2 k
  have hn (u : J) (k : ℕ) : 0 ≤ weight u k :=
    mul_nonneg (pow_nonneg ht.le _) (hMass₀ (u.1+1) u.2 k)
  have hs (u : J) : Summable (weight u) := (hMassS (u.1+1) u.2).mul_left _
  let b (m : ℕ) := C * (3*D*t)^(m+1)
  have hb : Summable b ∧ (∑' m, b m) ≤ x-q := allWord_geometricBudget hr hr₁ hC hGap
  let order (m : ℕ) := ∑' typ : Fin (m+1) → Fin 3, ∑' k, weight ⟨m,typ⟩ k
  have hBound (m : ℕ) : order m ≤ b m :=
    allWord_orientationOrder_mass_le (mass (m+1)) ht.le (hMass (m+1) (Nat.succ_pos m))
  have hOrder : Summable order := hb.1.of_nonneg_of_le
    (fun m => tsum_nonneg (fun typ => tsum_nonneg (hn ⟨m,typ⟩))) hBound
  have hJ : Summable (fun u : J => ∑' k, weight u k) :=
    (summable_sigma_of_nonneg (fun u : J => tsum_nonneg (hn u))).mpr
      ⟨fun _ => Summable.of_finite,hOrder⟩
  obtain ⟨hf,hm,hEq⟩ := allWord_degreeMass_exchange weight hn hs hJ
  refine ⟨hf,hm,?_⟩
  rw [hEq,hJ.tsum_sigma]
  exact (hOrder.tsum_le_tsum hBound hb.1).trans hb.2

/-- A geometric bound on each relative orientation sector gives a
single degree budget for all allocations. Each label assigned to a
child spends one inverse source weight, so a child assigned three
labels spends its third power. The weight depends only on the
ordinary slack and the two geometric constants. -/
theorem allWord_inputReserve_of_sectorMass
    (B : SourceWord → Raw) (κ : ℝ) {ρ s q x C D : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hq : q < x) (hC : 0 ≤ C) (hD : 0 < D)
    (hSector : ∀ {m : ℕ} (typ : Fin m → Fin 3),
      Summable (correctionSectorRow B typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow B (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) ≤ q)
    (hMass : ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      (∑' z, correctionSectorRow B typ κ ρ s z) ≤ C * D^m) :
    let t := min 1 (min (1/(6*D)) ((x-q)/(6*D*(C+1))))
    0 < t ∧ t ≤ 1 ∧ ∃ A : ℕ → ℝ,
      (∀ k, 0 ≤ A k) ∧ Summable A ∧ (∑' k, A k) ≤ x ∧
      ∀ {m : ℕ} (typ : Fin m → Fin 3) k,
        let child := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
        Summable child ∧
          ((ρ * Real.sqrt s)^(k+2) / s^2) * (∑' z, child z) ≤ t⁻¹^m * A k := by
  intro t
  have ht : 0 < t := lt_min one_pos (lt_min (by positivity) (by positivity [sub_pos.mpr hq]))
  have ht₁ : t ≤ 1 := min_le_left _ _
  let eng (k : ℕ) := (ρ * Real.sqrt s)^(k+2) / s^2
  let child {m : ℕ} (typ : Fin m → Fin 3) (k : ℕ) :=
    correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
  let mass {m : ℕ} (typ : Fin m → Fin 3) (k : ℕ) := eng k * ∑' z, child typ k z
  have hChild₀ {m : ℕ} (typ : Fin m → Fin 3) k z : 0 ≤ child typ k z := by
    unfold child correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hMass₀ {m : ℕ} (typ : Fin m → Fin 3) k : 0 ≤ mass typ k :=
    mul_nonneg (by unfold eng; positivity) (tsum_nonneg (hChild₀ typ k))
  have hDegree {m : ℕ} (typ : Fin m → Fin 3) :=
    allWord_sectorDegreeMass B κ hρ hs typ (hSector typ)
  obtain ⟨hr,hr₁,hGap⟩ := allWord_sourceReserve C D q x hD hC hq
  let J := Σ m : ℕ, Fin (m+1) → Fin 3
  let marked (k : ℕ) := ∑' u : J, t^(u.1+1) * mass u.2 k
  obtain ⟨hMarkFib,hMark,hTotal⟩ := allWord_weightedOrientationMass (fun _ typ => mass typ) (fun _ => hMass₀)
    (fun _ typ => (hDegree typ).2.1) ht hC
    (fun _ hm typ => (hDegree typ).2.2.trans_le (hMass hm typ)) hr hr₁ hGap
  let ord := mass (Fin.elim0 : Fin 0 → Fin 3)
  let A (k : ℕ) := ord k + marked k
  have hOrdS : Summable ord := (hDegree _).2.1
  have hMark₀ (k : ℕ) : 0 ≤ marked k := tsum_nonneg fun u => mul_nonneg (pow_nonneg ht.le _) (hMass₀ _ _)
  refine ⟨ht,ht₁,A,fun k => add_nonneg (hMass₀ _ _) (hMark₀ _),hOrdS.add hMark,?_,?_⟩
  · unfold A
    rw [Summable.tsum_add hOrdS hMark, (hDegree _).2.2]
    linarith
  · intro m typ k
    refine ⟨(hDegree typ).1 k,?_⟩
    change mass typ k ≤ t⁻¹^m * A k
    cases m with
    | zero =>
      have he : typ = Fin.elim0 := funext fun j => j.elim0
      rw [he,pow_zero,one_mul]
      exact le_add_of_nonneg_right (hMark₀ k)
    | succ m =>
      rw [inv_pow]
      apply (le_inv_mul_iff₀ (pow_pos ht _)).mpr
      have hTerm := (hMarkFib k).le_tsum (⟨m,typ⟩ : J)
        (fun u _ => mul_nonneg (pow_nonneg ht.le _) (hMass₀ _ _))
      exact hTerm.trans (le_add_of_nonneg_left (hMass₀ _ _))

end TiltedIsing.Impl.RG.Packet3

