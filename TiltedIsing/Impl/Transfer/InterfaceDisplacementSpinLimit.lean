-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementGraphSupport

/-! # The displacement tail from the physical spin limit

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. At a fixed radius, small displacement in the
reference-rooted lift is a finite transition test. Vertical
monotonicity passes to the limit by two-spin tests and identifies the
heights on the small-displacement event.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

private def interfaceOriginLowerSpin (j : Fin 3) (h : InterfacePhysicalHistory) (k : ℤ) : Bool :=
  match j with
  | 0 => h.sorting (0, 0, k)
  | 1 => h.middle (0, 0, k)
  | 2 => h.reference (0, 0, k)

private theorem interfaceOriginLowerSpin_graph
    (h : InterfacePhysicalHistory) (hg : InterfacePhysicalLowerGraphs h) (j : Fin 3) (k : ℤ) :
    interfaceOriginLowerSpin j h k = decide (k < interfacePhysicalHistoryHeight j h 0) := by
  fin_cases j
  · exact hg.1 (0, 0) k
  · exact hg.2.1 (0, 0) k
  · exact hg.2.2 (0, 0) k

private theorem interfaceOriginLowerSpin_window
    (W : Finset Cube) {x y : InterfacePhysicalHistory}
    (hxy : ∀ c ∈ W, x.interface c = y.interface c ∧ x.sorting c = y.sorting c ∧
        x.middle c = y.middle c ∧ x.reference c = y.reference c)
    (j : Fin 3) {k : ℤ} (hk : (0, 0, k) ∈ W) :
    interfaceOriginLowerSpin j x k = interfaceOriginLowerSpin j y k := by
  have he := hxy (0, 0, k) hk
  fin_cases j
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2

private theorem interfaceOriginLowerAntitone_of_local
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ)
    (hQ : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), InterfacePhysicalLowerGraphs h) :
    ∀ᵐ h ∂μ, ∀ j : Fin 3, Antitone (interfaceOriginLowerSpin j h) := by
  have hs (j : Fin 3) (k : ℤ) :
      ∀ᵐ h ∂μ, interfaceOriginLowerSpin j h (k + 1) ≤ interfaceOriginLowerSpin j h k := by
    let E := {h : InterfacePhysicalHistory |
      ¬ interfaceOriginLowerSpin j h (k + 1) ≤ interfaceOriginLowerSpin j h k}
    let W : Finset Cube := {(0, 0, k), (0, 0, k + 1)}
    have ht := interfacePhysicalHistory_box_event_tendsto Q μ hloc W E (by
      intro x y hxy
      have h₁ := interfaceOriginLowerSpin_window W hxy j (k := k) (by simp [W])
      have h₂ := interfaceOriginLowerSpin_window W hxy j (k := k + 1) (by simp [W])
      change (¬ interfaceOriginLowerSpin j x (k + 1) ≤ interfaceOriginLowerSpin j x k) ↔ _
      rw [h₁, h₂]
      rfl)
    have hz : ∀ᶠ n in atTop, Q n E = 0 := by
      filter_upwards [hQ] with n hn
      apply ae_iff.mp
      filter_upwards [hn] with h hh
      rw [interfaceOriginLowerSpin_graph h hh, interfaceOriginLowerSpin_graph h hh]
      by_cases hk : k + 1 < interfacePhysicalHistoryHeight j h 0
      · have hk' : k < interfacePhysicalHistoryHeight j h 0 := by omega
        simp [hk, hk']
      · simp [hk]
    have hz' : (fun n => Q n E) =ᶠ[atTop] (fun _ => (0 : ℝ≥0∞)) := hz
    exact ae_iff.mpr (tendsto_nhds_unique ht
      (tendsto_const_nhds.congr' hz'.symm))
  have hall : ∀ᵐ h ∂μ, ∀ (j : Fin 3) (k : ℤ),
      interfaceOriginLowerSpin j h (k + 1) ≤ interfaceOriginLowerSpin j h k :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr (hs j)
  filter_upwards [hall] with h hh j
  exact antitone_int_of_succ_le (hh j)

private theorem interfaceOriginHeight_eq_of_transition
    (h : InterfacePhysicalHistory) (j : Fin 3) (k : ℤ)
    (hm : Antitone (interfaceOriginLowerSpin j h))
    (hl : interfaceOriginLowerSpin j h (k - 1) = true)
    (hu : interfaceOriginLowerSpin j h k = false) :
    interfacePhysicalHistoryHeight j h 0 = k := by
  have he : interfaceOriginLowerSpin j h = fun i => decide (i < k) := by
    funext i
    by_cases hi : i < k
    · have hh := hm (show i ≤ k - 1 by omega)
      rw [hl] at hh
      cases he : interfaceOriginLowerSpin j h i <;> simp [he, hi] at hh ⊢
      exact (by decide : ¬ true ≤ false) hh
    · have hh := hm (show k ≤ i by omega)
      rw [hu] at hh
      cases he : interfaceOriginLowerSpin j h i <;> simp [he, hi] at hh ⊢
      exact (by decide : ¬ true ≤ false) hh
  have hcharge : charge (interfaceOriginLowerSpin j h) = k := by rw [he, charge_graphColumn]
  fin_cases j
  · exact (charge_column_eq_columnHeight h.sorting (0, 0)).symm.trans hcharge
  · exact (charge_column_eq_columnHeight h.middle (0, 0)).symm.trans hcharge
  · exact (charge_column_eq_columnHeight h.reference (0, 0)).symm.trans hcharge

private def interfaceOriginSmallDisplacementTest (r : ℕ) : Set InterfacePhysicalHistory :=
  {h | ∃ S H : ℤ, H.natAbs + (S - H).natAbs < r ∧
    (interfaceOriginLowerSpin 0 h (S - 1) = true ∧ interfaceOriginLowerSpin 0 h S = false) ∧
    (interfaceOriginLowerSpin 1 h (H - 1) = true ∧ interfaceOriginLowerSpin 1 h H = false) ∧
    (interfaceOriginLowerSpin 2 h (-1) = true ∧ interfaceOriginLowerSpin 2 h 0 = false)}

private theorem interfaceOriginSmallDisplacementTest_tendsto
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ) (r : ℕ) :
    Tendsto (fun n => Q n (interfaceOriginSmallDisplacementTest r)ᶜ) atTop
      (𝓝 (μ (interfaceOriginSmallDisplacementTest r)ᶜ)) := by
  let W : Finset Cube := (Finset.Icc (-(r : ℤ) - 1) (r : ℤ)).image (fun k => (0, 0, k))
  apply interfacePhysicalHistory_box_event_tendsto Q μ hloc W
  intro x y hxy
  apply not_congr
  have hmove (x y : InterfacePhysicalHistory)
      (hread : ∀ j : Fin 3, ∀ k : ℤ, -(r : ℤ) - 1 ≤ k → k ≤ (r : ℤ) →
        interfaceOriginLowerSpin j x k = interfaceOriginLowerSpin j y k)
      (hx : x ∈ interfaceOriginSmallDisplacementTest r) :
      y ∈ interfaceOriginSmallDisplacementTest r := by
    obtain ⟨S, H, hsize, hS, hH, hφ⟩ := hx
    have hHl : -(r : ℤ) < H := by omega
    have hHu : H < (r : ℤ) := by omega
    have hSl : -(r : ℤ) < S := by omega
    have hSu : S < (r : ℤ) := by omega
    refine ⟨S, H, hsize, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← hread 0 (S - 1) (by omega) (by omega)]
      exact hS.1
    · rw [← hread 0 S (by omega) (by omega)]
      exact hS.2
    · rw [← hread 1 (H - 1) (by omega) (by omega)]
      exact hH.1
    · rw [← hread 1 H (by omega) (by omega)]
      exact hH.2
    · rw [← hread 2 (-1) (by omega) (by omega)]
      exact hφ.1
    · rw [← hread 2 0 (by omega) (by omega)]
      exact hφ.2
  have hread (j : Fin 3) (k : ℤ) (hl : -(r : ℤ) - 1 ≤ k) (hu : k ≤ (r : ℤ)) :
      interfaceOriginLowerSpin j x k = interfaceOriginLowerSpin j y k :=
    interfaceOriginLowerSpin_window W hxy j
      (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hl, hu⟩, rfl⟩)
  exact ⟨hmove x y hread, hmove y x (fun j k hl hu => (hread j k hl hu).symm)⟩

/-- Pass the physical displacement bound to the spin-cylinder limit on
each fixed positive radius. The limit-side vertical antitonicity is
derived from finite-volume graph support. -/
theorem interfacePhysicalDisplacementTail_limit_of_spinLocal
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ)
    (hGraph : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), InterfacePhysicalLowerGraphs h)
    (hRoot : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), InterfacePhysicalHistoryRooted h)
    (β C c : ℝ)
    (hfinite : ∀ᶠ n : ℕ+ in atTop, ∀ r : ℕ, 1 ≤ r → 2 * r ≤ (n : ℕ) →
      Q n (interfacePhysicalDisplacementEvent r) ≤
        ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r))
    (r : ℕ) (hr : 1 ≤ r) :
    μ (interfacePhysicalDisplacementEvent r) ≤
      ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r) := by
  let E := interfaceOriginSmallDisplacementTest r
  let D := interfacePhysicalDisplacementEvent r
  have hsmall (h : InterfacePhysicalHistory) (hm : ∀ j, Antitone (interfaceOriginLowerSpin j h))
      (he : h ∈ E) : h ∉ D := by
    obtain ⟨S, H, hsize, hS, hH, hφ⟩ := he
    have heS := interfaceOriginHeight_eq_of_transition h 0 S (hm 0) hS.1 hS.2
    have heH := interfaceOriginHeight_eq_of_transition h 1 H (hm 1) hH.1 hH.2
    have heφ := interfaceOriginHeight_eq_of_transition h 2 0 (hm 2) hφ.1 hφ.2
    change ¬ r ≤ ((interfacePhysicalHistoryHeight 1 h 0 -
        interfacePhysicalHistoryHeight 2 h 0).natAbs +
      (interfacePhysicalHistoryHeight 0 h 0 - interfacePhysicalHistoryHeight 1 h 0).natAbs)
    rw [heS, heH, heφ, sub_zero]
    exact not_le_of_gt hsize
  have hIncl : μ D ≤ μ Eᶜ := by
    apply measure_mono_ae
    filter_upwards [interfaceOriginLowerAntitone_of_local Q μ hloc hGraph] with h hh
    exact fun hd he => hsmall h hh he hd
  refine hIncl.trans (le_of_tendsto (interfaceOriginSmallDisplacementTest_tendsto Q μ hloc r) ?_)
  filter_upwards [hGraph, hRoot, hfinite, eventually_ge_atTop (Nat.succPNat (2 * r))] with n hg hroot htail hn
  have hn' : 2 * r ≤ (n : ℕ) := by
    change (Nat.succPNat (2 * r) : ℕ) ≤ (n : ℕ) at hn
    rw [Nat.succPNat_coe] at hn
    omega
  refine (measure_mono_ae ?_).trans (htail r hr hn')
  filter_upwards [hg, hroot] with h hh hφ
  intro hnot
  by_contra hD
  let S := interfacePhysicalHistoryHeight 0 h 0
  let H := interfacePhysicalHistoryHeight 1 h 0
  have hφ₀ : interfacePhysicalHistoryHeight 2 h 0 = 0 := hφ
  change ¬ r ≤ (H - interfacePhysicalHistoryHeight 2 h 0).natAbs + (S - H).natAbs at hD
  rw [hφ₀, sub_zero] at hD
  apply hnot
  refine ⟨S, H, lt_of_not_ge hD, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [interfaceOriginLowerSpin_graph h hh]
    exact decide_eq_true (by change S - 1 < S; omega)
  · rw [interfaceOriginLowerSpin_graph h hh]
    simp [S]
  · rw [interfaceOriginLowerSpin_graph h hh]
    exact decide_eq_true (by change H - 1 < H; omega)
  · rw [interfaceOriginLowerSpin_graph h hh]
    simp [H]
  · rw [interfaceOriginLowerSpin_graph h hh, hφ₀]
    decide
  · rw [interfaceOriginLowerSpin_graph h hh, hφ₀]
    decide

/-- Both lower fields are graph columns at the physical origin. Tight
finite-volume displacements prevent mass from escaping to a constant
spin column in the cylinder limit (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceOriginLowerGraphs_of_tight_displacements
    (Q : ℕ+ → Measure InterfacePhysicalHistory) (μ : Measure InterfacePhysicalHistory)
    (hloc : InterfacePhysicalHistoryConvergesLocally Q μ)
    (hGraph : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), InterfacePhysicalLowerGraphs h)
    (hRoot : ∀ᶠ n : ℕ+ in atTop, ∀ᵐ h ∂(Q n), interfacePhysicalHistoryHeight 2 h 0 = 0)
    (b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0))
    (htail : ∀ r : ℕ, 1 ≤ r →
      ∀ᶠ n : ℕ+ in atTop, Q n (interfacePhysicalDisplacementEvent r) ≤ b r) :
    ∀ᵐ h ∂μ, ∃ S H : ℤ, (∀ k : ℤ, h.sorting (0, 0, k) = decide (k < S)) ∧
      (∀ k : ℤ, h.middle (0, 0, k) = decide (k < H)) := by
  have htest (r : ℕ) (hr : 1 ≤ r) :
      μ (interfaceOriginSmallDisplacementTest r)ᶜ ≤ b r := by
    refine le_of_tendsto (interfaceOriginSmallDisplacementTest_tendsto Q μ hloc r) ?_
    filter_upwards [hGraph, hRoot, htail r hr] with n hg hroot hbound
    refine (measure_mono_ae ?_).trans hbound
    filter_upwards [hg, hroot] with h hh hφ
    intro hnot
    by_contra hlarge
    let S := interfacePhysicalHistoryHeight 0 h 0
    let H := interfacePhysicalHistoryHeight 1 h 0
    change ¬ r ≤ (H - interfacePhysicalHistoryHeight 2 h 0).natAbs + (S - H).natAbs at hlarge
    rw [hφ, sub_zero] at hlarge
    apply hnot
    refine ⟨S, H, lt_of_not_ge hlarge, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [interfaceOriginLowerSpin_graph h hh]
      exact decide_eq_true (by change S - 1 < S; omega)
    · simpa [S] using interfaceOriginLowerSpin_graph h hh 0 S
    · rw [interfaceOriginLowerSpin_graph h hh]
      exact decide_eq_true (by change H - 1 < H; omega)
    · simpa [H] using interfaceOriginLowerSpin_graph h hh 1 H
    · rw [interfaceOriginLowerSpin_graph h hh, hφ]
      decide
    · rw [interfaceOriginLowerSpin_graph h hh, hφ]
      decide
  have hExists : ∀ᵐ h ∂μ, ∃ r : ℕ, 1 ≤ r ∧ h ∈ interfaceOriginSmallDisplacementTest r := by
    let E : Set InterfacePhysicalHistory :=
      {h | ¬ ∃ r : ℕ, 1 ≤ r ∧ h ∈ interfaceOriginSmallDisplacementTest r}
    have hz : μ E ≤ 0 := by
      refine ge_of_tendsto hb ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
      have hsub : E ⊆ (interfaceOriginSmallDisplacementTest r)ᶜ := by
        intro h hh he
        exact hh ⟨r, hr, he⟩
      exact (measure_mono hsub).trans (htest r hr)
    exact ae_iff.mpr (nonpos_iff_eq_zero.mp hz)
  have hgraph (f : ℤ → Bool) (hf : Antitone f) (a : ℤ)
      (h₁ : f (a - 1) = true) (h₂ : f a = false) (k : ℤ) : f k = decide (k < a) := by
    by_cases hk : k < a
    · have h := hf (show k ≤ a - 1 by omega)
      rw [h₁] at h
      cases hh : f k <;> simp [hh, hk] at h ⊢
      exact (by decide : ¬ true ≤ false) h
    · have h := hf (show a ≤ k by omega)
      rw [h₂] at h
      cases hh : f k <;> simp [hh, hk] at h ⊢
      exact (by decide : ¬ true ≤ false) h
  filter_upwards [hExists, interfaceOriginLowerAntitone_of_local Q μ hloc hGraph] with h he ha
  obtain ⟨r, _, S, H, _, hS, hH, _⟩ := he
  exact ⟨S, H, hgraph _ (ha 0) S hS.1 hS.2, hgraph _ (ha 1) H hH.1 hH.2⟩

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The helper
`interfacePhysicalDisplacementTail_limit_of_spinLocal` uses the
reference-rooted finite-volume graph histories and the finite-volume
tail for `1 ≤ r`, `2r ≤ n`. Physical spin-cylinder convergence transfers
the finite transition tests and the vertical order. The conclusion is
the same inequality for every fixed positive limiting radius, without
assuming the graph representation of the limit.
-/

end TiltedIsing.Impl.Transfer
end
