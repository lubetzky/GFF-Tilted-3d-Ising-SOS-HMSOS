-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeFar
public import TiltedIsing.Impl.KSW.KSWLocalizeGrid

/-! # KSW Lemma 6.3: positivity on the grid and the partition into near copies and far points

`kswQ h φ ψ` is the set of lattice points `h(φ+ℤ) × h(ψ+ℤ)` of the model square.  For a node `z`
with node-relative phases `(φ,ψ)`, the chart point `x_z + F w` projects to the character grid iff
`w` is a model lattice point; for small `c₀` the near copies `(j,w)`, `w ∈ Q_j`, are distinct. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix

noncomputable section

/-- Lattice points `h(φ+ℤ) × h(ψ+ℤ)` of the model square `[-1/2,1/2]²`. -/
def kswQ (h φ ψ : ℝ) : Finset (ℝ × ℝ) :=
  (Finset.Icc ⌈-(1 / 2) / h - φ⌉ ⌊(1 / 2) / h - φ⌋ ×ˢ Finset.Icc ⌈-(1 / 2) / h - ψ⌉ ⌊(1 / 2) / h - ψ⌋).image
    fun ij => (h * ((ij.1 : ℝ) + φ), h * ((ij.2 : ℝ) + ψ))

theorem ksw_abs_le_iff_int {h φ : ℝ} (hh : 0 < h) (i : ℤ) :
    (⌈-(1 / 2) / h - φ⌉ ≤ i ∧ i ≤ ⌊(1 / 2) / h - φ⌋) ↔ |h * ((i : ℝ) + φ)| ≤ 1 / 2 := by
  rw [Int.ceil_le, Int.le_floor, abs_le]
  have e1 : -(1 / 2) / h - φ ≤ (i : ℝ) ↔ -(1 / 2) ≤ h * ((i : ℝ) + φ) := by
    constructor
    · intro a
      have : -(1 / 2) / h ≤ (i : ℝ) + φ := by linarith
      rw [div_le_iff₀ hh] at this; linarith
    · intro a
      have : -(1 / 2) / h ≤ (i : ℝ) + φ := by rw [div_le_iff₀ hh]; linarith
      linarith
  have e2 : (i : ℝ) ≤ (1 / 2) / h - φ ↔ h * ((i : ℝ) + φ) ≤ 1 / 2 := by
    constructor
    · intro a
      have : (i : ℝ) + φ ≤ (1 / 2) / h := by linarith
      rw [le_div_iff₀ hh] at this; linarith
    · intro a
      have : (i : ℝ) + φ ≤ (1 / 2) / h := by rw [le_div_iff₀ hh]; linarith
      linarith
  rw [e1, e2]

theorem mem_kswQ {h φ ψ : ℝ} (hh : 0 < h) (w : ℝ × ℝ) :
    w ∈ kswQ h φ ψ ↔ w ∈ kswModelGrid h φ ψ ∧ |w.1| ≤ 1 / 2 ∧ |w.2| ≤ 1 / 2 := by
  unfold kswQ
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hij
    exact ⟨⟨i, j, rfl⟩, (ksw_abs_le_iff_int hh i).1 hij.1, (ksw_abs_le_iff_int hh j).1 hij.2⟩
  · rintro ⟨⟨i, j, rfl⟩, h1, h2⟩
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨(ksw_abs_le_iff_int hh i).2 h1, (ksw_abs_le_iff_int hh j).2 h2⟩

/-- The character grid meets the near copies of a node exactly in the model lattice. -/
theorem ksw_chart_node_mem_iff {E : PeriodMatrix} (hE : 0 < E.det) {χ z : TorusPoint}
    (hχ : unitTorus χ) (hz : unitTorus z) {n : ℕ} (hn : 0 < n) {φ ψ : ℝ}
    (hφ : phase φ = (nodeRatio E χ z).1 ∧ phase ψ = (nodeRatio E χ z).2) (w : ℝ × ℝ) :
    torusChart (kswNodeCoord z + kswF E n w) ∈ characterGrid E χ ↔
      w ∈ kswModelGrid (1 / (n : ℝ)) φ ψ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mem_characterGrid_iff hE hχ]
  have hper : periods E (torusChart (kswNodeCoord z + kswF E n w)) =
      periods E z * torusChart ((n : ℝ) • ![w.1, w.2]) := by
    rw [kswPeriods_chart, Matrix.mulVec_add, ksw_chart_add, ← kswPeriods_chart,
      ksw_torusChart_nodeCoord hz, kswF_eq, ksw_E_FMat hE]
  have hzz := kswUnit_ne_zero (kswPeriods_unit E hz)
  have hnr : nodeRatio E χ z = χ / periods E z := rfl
  have hphi : (phase φ, phase ψ) = torusChart ![φ, ψ] := rfl
  constructor
  · rintro ⟨-, h2⟩
    have h3 : torusChart ((n : ℝ) • ![w.1, w.2]) = torusChart ![φ, ψ] := by
      rw [← hphi, Prod.ext_iff, hφ.1, hφ.2, hnr]
      rw [hper] at h2
      have a1 := congrArg Prod.fst h2
      have a2 := congrArg Prod.snd h2
      simp only [Prod.fst_mul, Prod.snd_mul] at a1 a2
      simp only [Prod.fst_div, Prod.snd_div]
      constructor
      · rw [← a1]; field_simp [hzz.1]
      · rw [← a2]; field_simp [hzz.2]
    obtain ⟨k, hk⟩ := ksw_torusChart_eq_iff.1 h3
    refine ⟨k 0, k 1, ?_⟩
    have e0 := congrFun hk 0
    have e1 := congrFun hk 1
    simp [kswLat] at e0 e1
    ext
    · simp only; field_simp; linarith
    · simp only; field_simp; linarith
  · rintro ⟨i, j, hw⟩
    refine ⟨ksw_torusChart_unit _, ?_⟩
    rw [hper]
    have h3 : torusChart ((n : ℝ) • ![w.1, w.2]) = torusChart ![φ, ψ] := by
      rw [ksw_torusChart_eq_iff]
      refine ⟨![i, j], ?_⟩
      ext k
      fin_cases k
      · simp [kswLat, hw]; field_simp; ring
      · simp [kswLat, hw]; field_simp; ring
    rw [h3, ← hphi, hφ.1, hφ.2, hnr]
    ext
    · simp only [Prod.fst_mul, Prod.fst_div]; field_simp [hzz.1]
    · simp only [Prod.snd_mul, Prod.snd_div]; field_simp [hzz.2]

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

/-- (R0) `P > 0` on the character grid when `nearestNode > 0`. -/
theorem ksw_grid_pos (hS : KSWHyp P zeros H) {E : PeriodMatrix} (hE : 0 < E.det) {χ : TorusPoint}
    (hχ : unitTorus χ) (hn : 0 < nearestNode E χ zeros) : ∀ p ∈ characterGrid E χ, 0 < P p := by
  intro p hp
  rw [mem_characterGrid_iff hE hχ] at hp
  obtain ⟨hpu, hper⟩ := hp
  rcases lt_or_eq_of_le (hS.2.2.1 p hpu).1 with h | h
  · exact h
  exfalso
  obtain ⟨j, hj⟩ := (hS.2.2.1 p hpu).2.1 h.symm
  have hle := Finset.inf'_le (fun j => nodeDistance (nodeRatio E χ (zeros j))) (Finset.mem_univ j)
  have hχz := kswUnit_ne_zero hχ
  have hnr : nodeRatio E χ (zeros j) = (1, 1) := by
    show (χ.1 / (periods E (zeros j)).1, χ.2 / (periods E (zeros j)).2) = (1, 1)
    rw [hj, hper]
    exact Prod.ext (div_self hχz.1) (div_self hχz.2)
  unfold nearestNode at hn
  have h0 : nodeDistance (nodeRatio E χ (zeros j)) = 0 := by
    rw [hnr]; simp [nodeDistance]
  rw [h0] at hle
  linarith

theorem kswErr_chart_eq (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) {x y : I2 → ℝ}
    (h : torusChart x = torusChart y) : kswErr P E n x = kswErr P E n y := by
  obtain ⟨k, hk⟩ := ksw_torusChart_eq_iff.1 h
  rw [hk, kswErr_periodic]

/-- Injectivity of `(j,w) ↦ chart(x_j + F w)` on the near copies, for small `c₀`. -/
theorem ksw_partition_inj (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∀ E : PeriodMatrix, wellShaped C E →
      4 / c₀ ^ 2 ≤ (E.det : ℝ) →
        ∀ (j j' : Fin (m + 1)) (w w' : ℝ × ℝ), |w.1| ≤ 1 / 2 → |w.2| ≤ 1 / 2 → |w'.1| ≤ 1 / 2 →
          |w'.2| ≤ 1 / 2 →
          torusChart (kswNodes zeros j + kswF E (kswScale c₀ E) w) =
            torusChart (kswNodes zeros j' + kswF E (kswScale c₀ E) w') → j = j' ∧ w = w' := by
  obtain ⟨δs, hδs, hsep⟩ := hS.node_sep
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hsC : 1 ≤ Real.sqrt C' := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  refine ⟨δs / (4 * Real.sqrt C'), by positivity, fun c₀ hc₀ hc₀₁ E hw hdet j j' w w' h1 h2 h1' h2' hab => ?_⟩
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  obtain ⟨hup, hlo⟩ := ksw_E_data hC1 hw' hc₀ hdet
  obtain ⟨k', hk'⟩ := ksw_torusChart_eq_iff.1 hab
  have hvec : kswNodes zeros j + kswLat (0 : I2 → ℤ) - (kswNodes zeros j' + kswLat k') =
      kswF E (kswScale c₀ E) (w'.1 - w.1, w'.2 - w.2) := by
    rw [kswF_sub]
    ext i
    have := congrFun hk' i
    simp only [Pi.add_apply, Pi.sub_apply, kswLat, Pi.zero_apply] at this ⊢
    simp
    linarith
  have hnorm : ‖kswF E (kswScale c₀ E) (w'.1 - w.1, w'.2 - w.2)‖ ≤ δs / 2 := by
    have := hup (w'.1 - w.1, w'.2 - w.2) 1 (by
      simp only; rw [abs_le]; constructor <;> linarith [abs_le.1 h1, abs_le.1 h1'])
      (by simp only; rw [abs_le]; constructor <;> linarith [abs_le.1 h2, abs_le.1 h2'])
    refine this.trans ?_
    have h5 : c₀ * (4 * Real.sqrt C') ≤ δs := by
      rwa [le_div_iff₀ (by positivity)] at hc₀₁
    nlinarith
  have hpair : (j, (0 : I2 → ℤ)) = (j', k') := by
    by_contra hne
    have := hsep j j' 0 k' hne
    rw [hvec] at this
    linarith
  have hjj : j = j' := (Prod.mk.inj hpair).1
  have hk0 : (0 : I2 → ℤ) = k' := (Prod.mk.inj hpair).2
  subst hjj
  refine ⟨rfl, ?_⟩
  have hz : kswF E (kswScale c₀ E) (w'.1 - w.1, w'.2 - w.2) = 0 := by
    rw [← hvec, hk0]; simp
  have hl := hlo (w'.1 - w.1, w'.2 - w.2) _ rfl
  rw [hz, norm_zero] at hl
  have ht : max |w'.1 - w.1| |w'.2 - w.2| ≤ 0 := by
    have : c₀ * max |w'.1 - w.1| |w'.2 - w.2| / (4 * Real.sqrt C') ≤ 0 := hl
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have a1 : |w'.1 - w.1| ≤ 0 := (le_max_left _ _).trans ht
  have a2 : |w'.2 - w.2| ≤ 0 := (le_max_right _ _).trans ht
  have b1 := abs_nonneg (w'.1 - w.1)
  have b2 := abs_nonneg (w'.2 - w.2)
  have c1 : w'.1 - w.1 = 0 := abs_eq_zero.1 (le_antisymm a1 b1)
  have c2 : w'.2 - w.2 = 0 := abs_eq_zero.1 (le_antisymm a2 b2)
  exact Prod.ext (by linarith) (by linarith)

/-- (R2) Partition of the grid into near copies and far points. -/
theorem ksw_grid_partition (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∃ D : ℝ, 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) → ∀ χ : TorusPoint, unitTorus χ →
        ∀ φ ψ : Fin (m + 1) → ℝ,
          (∀ j, phase (φ j) = (nodeRatio E χ (zeros j)).1 ∧
                phase (ψ j) = (nodeRatio E χ (zeros j)).2) →
          ∃ F : Finset TorusPoint, F ⊆ characterGrid E χ ∧
            (∑ p ∈ characterGrid E χ, kswErr P E (kswScale c₀ E) ![phaseCoord p.1, phaseCoord p.2] =
              ∑ j, ∑ w ∈ kswQ (1 / (kswScale c₀ E : ℝ)) (φ j) (ψ j),
                  kswErr P E (kswScale c₀ E) (kswNodes zeros j + kswF E (kswScale c₀ E) w) +
                ∑ p ∈ F, kswErr P E (kswScale c₀ E) ![phaseCoord p.1, phaseCoord p.2]) ∧
            ∀ p ∈ F, ∀ (j : Fin (m + 1)) (k : I2 → ℤ) (w : ℝ × ℝ),
              ![phaseCoord p.1, phaseCoord p.2] =
                  kswNodes zeros j + kswLat k + kswF E (kswScale c₀ E) w →
                1 / 2 < max |w.1| |w.2| := by
  obtain ⟨c₁, hc₁, hinj⟩ := ksw_partition_inj hS C
  refine ⟨c₁, hc₁, fun c₀ hc₀ hc₀₁ => ⟨4 / c₀ ^ 2, by positivity, ?_⟩⟩
  intro E hw hdet χ hχ φ ψ hph
  have hE : 0 < E.det := hw.1
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hdet
  set n := kswScale c₀ E with hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hhpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hz : ∀ j, unitTorus (zeros j) := fun j => (hS.2.2.2 j).1
  set S : Finset (Σ _ : Fin (m + 1), ℝ × ℝ) :=
    Finset.univ.sigma (fun j => kswQ (1 / (n : ℝ)) (φ j) (ψ j)) with hSdef
  set Φ : (Σ _ : Fin (m + 1), ℝ × ℝ) → TorusPoint :=
    fun a => torusChart (kswNodes zeros a.1 + kswF E n a.2) with hΦ
  have hSmem : ∀ a ∈ S, a.2 ∈ kswModelGrid (1 / (n : ℝ)) (φ a.1) (ψ a.1) ∧ |a.2.1| ≤ 1 / 2 ∧
      |a.2.2| ≤ 1 / 2 := by
    intro a ha
    rw [hSdef, Finset.mem_sigma] at ha
    exact (mem_kswQ hhpos _).1 ha.2
  have hinjOn : Set.InjOn Φ (S : Set (Σ _ : Fin (m + 1), ℝ × ℝ)) := by
    rintro ⟨j, w⟩ ha ⟨j', w'⟩ hb hab
    have ha' := hSmem _ ha
    have hb' := hSmem _ hb
    obtain ⟨hjj, hww⟩ := hinj c₀ hc₀ hc₀₁ E hw hdet j j' w w' ha'.2.1 ha'.2.2 hb'.2.1 hb'.2.2 hab
    subst hjj; subst hww; rfl
  have hmaps : ∀ a ∈ S, Φ a ∈ characterGrid E χ := by
    intro a ha
    exact (ksw_chart_node_mem_iff hE hχ (hz a.1) hnpos (hph a.1) a.2).2 (hSmem a ha).1
  have hsub : S.image Φ ⊆ characterGrid E χ := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    exact hmaps a ha
  refine ⟨characterGrid E χ \ S.image Φ, Finset.sdiff_subset, ?_, ?_⟩
  · set G : TorusPoint → ℝ := fun p => kswErr P E n ![phaseCoord p.1, phaseCoord p.2] with hG
    have e1 := (Finset.sum_sdiff hsub (f := G)).symm
    have e2 : ∑ p ∈ S.image Φ, G p = ∑ a ∈ S, G (Φ a) := Finset.sum_image hinjOn
    have e3 : ∀ a : (Σ _ : Fin (m + 1), ℝ × ℝ), G (Φ a) =
        kswErr P E n (kswNodes zeros a.1 + kswF E n a.2) := by
      intro a
      simp only [hG, hΦ]
      refine kswErr_chart_eq P E n ?_
      exact ksw_torusChart_nodeCoord (ksw_torusChart_unit _)
    have e4 : ∑ a ∈ S, G (Φ a) = ∑ j, ∑ w ∈ kswQ (1 / (n : ℝ)) (φ j) (ψ j),
        kswErr P E n (kswNodes zeros j + kswF E n w) := by
      rw [hSdef, Finset.sum_sigma]
      simp only [e3]
    rw [e1, e2, e4]
    ring
  · intro p hp j k w hpw
    rw [Finset.mem_sdiff] at hp
    by_contra hnot
    rw [not_lt] at hnot
    apply hp.2
    have hpc : p = torusChart (kswNodes zeros j + kswF E n w) := by
      have hpu : unitTorus p := ((mem_characterGrid_iff hE hχ).1 hp.1).1
      have := ksw_torusChart_nodeCoord hpu
      have e : kswNodeCoord p = kswNodes zeros j + kswF E n w + kswLat k := by
        rw [show kswNodeCoord p = ![phaseCoord p.1, phaseCoord p.2] from rfl, hpw]; abel
      rw [← this, e, ksw_torusChart_add_lat]
    have hmem : w ∈ kswModelGrid (1 / (n : ℝ)) (φ j) (ψ j) := by
      have h' : torusChart (kswNodes zeros j + kswF E n w) ∈ characterGrid E χ := by
        rw [← hpc]; exact hp.1
      exact (ksw_chart_node_mem_iff hE hχ (hz j) hnpos (hph j) w).1 h'
    refine Finset.mem_image.2 ⟨⟨j, w⟩, ?_, hpc.symm⟩
    rw [hSdef, Finset.mem_sigma]
    exact ⟨Finset.mem_univ _, (mem_kswQ hhpos _).2 ⟨hmem, (le_max_left _ _).trans hnot,
      (le_max_right _ _).trans hnot⟩⟩

end

end TiltedIsing.KSWDraft

