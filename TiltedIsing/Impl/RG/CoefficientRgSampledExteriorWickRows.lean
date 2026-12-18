-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickTests
public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedRows
import Mathlib.Tactic

/-! # Signed matching rows supported on the adapted region -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ContDiff BigOperators

/-- Each marked occurrence contributes its entire derivative row. -/
@[expose] noncomputable def jetWickRegionMarkedOccurrenceValue {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (j : Fin (q + q + n)) : ℂ :=
  if a.owner j = i then
    (((jetWickRouteMarkedLeg a i π σ v z j).lowOn hS hSR slices φ (v j).1.1).jet (v j).1.2).value
      (jetShellSite (v j).2)
  else 1

/-- The split matrix entry contains precisely the occurrence factors
assigned to the two ends of a complete matching edge. -/
@[expose] noncomputable def jetWickRegionSplitLine {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q) : ℂ :=
  jetWickOutsideLine a i σ (jetKernelOneStepShellPairing (jetShellMultiplierJets f)) v k *
    jetWickRegionMarkedOccurrenceValue hS hSR slices φ a i π σ v z (jetWickMatchedBlack σ k) *
    jetWickRegionMarkedOccurrenceValue hS hSR slices φ a i π σ v z (jetWickMatchedWhite k)

/-- Crossing and outside rows keep the original covariance. The loop
case is expanded separately over its flavor and splitting site. -/
theorem jetWickRegionSplitLine_eq_pairing_of_not_loop {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q)
    (h : ¬(a.blackVertex (σ k) = i ∧ a.whiteVertex k = i)) :
    jetWickRegionSplitLine hS hSR slices φ a i π σ v z k =
      jetKernelOneStepShellPairing (jetShellMultiplierJets f)
        (v (jetWickMatchedBlack σ k)) (v (jetWickMatchedWhite k)) := by
  have hb : a.owner (Fin.castAdd n (Fin.castAdd q (σ k))) = a.blackVertex (σ k) := rfl
  have hw : a.owner (Fin.castAdd n (Fin.natAdd q k)) = a.whiteVertex k := rfl
  by_cases h₁ : a.blackVertex (σ k) = i <;> by_cases h₂ : a.whiteVertex k = i
  · exact False.elim (h ⟨h₁, h₂⟩)
  all_goals
    simp only [jetWickRegionSplitLine, jetWickOutsideLine, jetWickRegionMarkedOccurrenceValue,
      jetWickMatchedBlack, jetWickMatchedWhite, hb, hw, h₁, h₂, ite_true, ite_false,
      jetWickRouteMarkedLeg, Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply,
      mul_one, one_mul]
  · rw [JetWickMarkedLeg.lowOn_jet]
    rfl
  · rw [JetWickMarkedLeg.lowOn_jet]
    rfl

/-- On a loop both ends belong to the marked vertex and the two routed
tests share the chosen flavor and splitting site. -/
theorem jetWickRegionSplitLine_eq_loop_tests {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q)
    (hb : a.blackVertex (σ k) = i) (hw : a.whiteVertex k = i) :
    let x := v (jetWickMatchedBlack σ k)
    let y := v (jetWickMatchedWhite k)
    jetWickRegionSplitLine hS hSR slices φ a i π σ v z k =
      jetWickSplitConstant *
        (((JetWickMarkedLeg.splitBlack (z k).1 (z k).2).lowOn hS hSR slices φ x.1.1).jet x.1.2).value
          (jetShellSite x.2) *
        (((JetWickMarkedLeg.splitWhite (z k).1 (z k).2).lowOn hS hSR slices φ y.1.1).jet y.1.2).value
          (jetShellSite y.2) := by
  have h₁ : a.owner (Fin.castAdd n (Fin.castAdd q (σ k))) = a.blackVertex (σ k) := rfl
  have h₂ : a.owner (Fin.castAdd n (Fin.natAdd q k)) = a.whiteVertex k := rfl
  simp only [jetWickRegionSplitLine, jetWickOutsideLine, jetWickRegionMarkedOccurrenceValue, h₁, h₂,
    hb, hw, ite_true, jetWickMatchedBlack, jetWickMatchedWhite, jetWickRouteMarkedLeg,
    Fin.addCases_left, Fin.addCases_right, Equiv.symm_apply_apply]

/-- Factor the matching with split loop rows into an outside
coefficient and the full marked kernel with one test per occurrence. -/
theorem jetWickRegion_marked_product_factor
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) :
    jetKernelOneStepInputProduct a (jetKernelOneStepMaskedInput a mask K) v *
      ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickRegionSplitLine hS hSR slices φ a i π σ v z k) *
        (∏ j : Fin n, φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
          (v (Fin.natAdd (q + q) j)).2) =
      jetWickMarkedCoefficient (jetKernelOneStepShellPairing (jetShellMultiplierJets f))
        a i mask K φ π σ v *
      (jetKernelOneStepMaskedInput a mask K i (fun t => (v ((a.words i).get t)).1)
        (fun t => (v ((a.words i).get t)).2) *
        ∏ t : Fin (a.words i).length,
          let j := (a.words i).get t
          (((jetWickRouteMarkedLeg a i π σ v z j).lowOn hS hSR slices φ (v j).1.1).jet
            (v j).1.2).value (jetShellSite (v j).2)) := by
  let d := jetWickRegionMarkedOccurrenceValue hS hSR slices φ a i π σ v z
  let ext (j : Fin n) := φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
    (v (Fin.natAdd (q + q) j)).2
  let o (j : Fin n) := if a.owner (Fin.natAdd (q + q) j) = i then 1 else ext j
  have hext : (∏ j, ext j) = (∏ j, d (Fin.natAdd (q + q) j)) * ∏ j, o j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : a.owner (Fin.natAdd (q + q) j) = i
    · simp only [d, o, jetWickRegionMarkedOccurrenceValue, h, ite_true, mul_one,
        jetWickRouteMarkedLeg, Fin.addCases_right]
      rfl
    · simp only [d, o, jetWickRegionMarkedOccurrenceValue, h, ite_false, one_mul]
  have hwords :
      (∏ b : Fin q, d (jetWickMatchedBlack σ b)) *
        (∏ k : Fin q, d (jetWickMatchedWhite k)) *
        (∏ j : Fin n, d (Fin.natAdd (q + q) j)) = ∏ j, d j := by
    simp only [jetWickMatchedBlack]
    rw [Equiv.prod_comp σ (fun j => d (Fin.castAdd n (Fin.castAdd q j)))]
    simp only [Fin.prod_univ_add, jetWickMatchedWhite]
  have hmarked := jetWick_prod_word_eq_prod_owned a i
    (fun j => (((jetWickRouteMarkedLeg a i π σ v z j).lowOn hS hSR slices φ (v j).1.1).jet
      (v j).1.2).value (jetShellSite (v j).2))
  change (∏ j, d j) = _ at hmarked
  let A (j : Fin s) := jetKernelOneStepMaskedInput a mask K j
    (fun t => (v ((a.words j).get t)).1) (fun t => (v ((a.words j).get t)).2)
  have hinput : (∏ j, A j) = A i * ∏ j, (if j = i then 1 else A j) := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) A]
    congr 1
    have he : Finset.univ \ {i} = Finset.univ.filter (· ≠ i) := by ext; simp
    rw [he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj]
  unfold jetKernelOneStepInputProduct jetWickMarkedCoefficient
  simp only [jetWickRegionSplitLine, Finset.prod_mul_distrib]
  change (∏ j, A j) * (_ * ((_ *
    (∏ b : Fin q, d (jetWickMatchedBlack σ b))) * (∏ k : Fin q, d (jetWickMatchedWhite k)))) *
    (∏ j, ext j) = _
  rw [hext, hinput, ← hmarked, ← hwords]
  ring

/-- A matched loop with a fixed flavor is the sum of the two routed
marked tests. The formula also applies to labels outside that flavor,
with both sides projected by the same label indicators. -/
theorem jetWickRegionMarkedLoop_hasSum
    {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (F : Fin 2 → ℝ × ℝ → ℂ)
    (w : Fin 2) (hF : ContDiff ℝ ∞ (F w))
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ q : ℂ, F w (q.re, q.im) ≠ 0 → q ∈ S)
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v)))
    {n : ℕ} (φ : JetLowFamily R n) (l m : JetLeg) (x y : ℤ × ℤ) :
    HasSum (fun z : Fin 2 → ℤ =>
      let t := (-z 0, -z 1)
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        (((JetWickMarkedLeg.splitBlack w t).lowOn hS hSR slices φ l.1).jet l.2).value (jetShellSite x) *
        (((JetWickMarkedLeg.splitWhite w t).lowOn hS hSR slices φ m.1).jet m.2).value (jetShellSite y))
      (if jetBlackLabel w = l.1 ∧ m.1 = jetWhiteLabel w then
        jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (F v))
          l.2 m.2 w (x - y) else 0) := by
  simp only [JetWickMarkedLeg.lowOn_jet]
  by_cases hb : jetBlackLabel w = l.1 <;> by_cases hw : m.1 = jetWhiteLabel w
  · simpa only [hb, hw, and_self, ite_true] using
      jetShellMultiplierJets_hasSum_regionSlices R hR S hS hSR F w hF hz hsupp l.2 m.2 x y
  all_goals simp [hb, hw]

/-- The routed pair rows are absolutely summable with a uniform bound
on the split sites. The bound concerns the same split tests used in
the signed Wick expression. -/
theorem jetWickRegionMarkedLoop_absMass
    {R : ℝ} {S : Set ℂ} (f : Fin 2 → ℂ → ℂ) (w : Fin 2) (l m : JetLeg)
    (hG1 : Summable (fun v => ‖jetShellMultiplierJets f JetMultiIndex.zero m.2 w v‖))
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) {n : ℕ} (φ : JetLowFamily R n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : ℤ × ℤ,
      let row := fun z : Fin 2 → ℤ =>
        let t := (-z 0, -z 1)
        ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
          (((JetWickMarkedLeg.splitBlack w t).lowOn hS hSR slices φ l.1).jet l.2).value (jetShellSite x) *
          (((JetWickMarkedLeg.splitWhite w t).lowOn hS hSR slices φ m.1).jet m.2).value (jetShellSite y)‖
      Summable row ∧ (∑' z, row z) ≤ B := by
  obtain ⟨B, hB, hb⟩ := jetShellMultiplierJets_regionSlice_absMass R S hS hSR f w l.2 m.2 hG1
  refine ⟨B, hB, ?_⟩
  intro x y
  simp only [JetWickMarkedLeg.lowOn_jet]
  by_cases h₁ : jetBlackLabel w = l.1 <;> by_cases h₂ : m.1 = jetWhiteLabel w
  · simpa only [ite_eq_left h₁, ite_eq_left h₂] using hb x y
  all_goals simp [h₁, h₂, hB]

/-- Summing the loop's intermediate positions and its two possible
flavors recovers the original color-ordered covariance, including the
zero entries. -/
theorem jetWickRegionMarkedLoop_hasSum_pairing
    {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v)))
    {n : ℕ} (φ : JetLowFamily R n) (l m : JetLeg) (x y : ℤ × ℤ)
    (hG1 : ∀ w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m.2 w v‖)) :
    let f := fun v => jetShellInverseDensity 1 (F v)
    let L := fun z : Fin 2 × (Fin 2 → ℤ) =>
      let t := (-z.2 0, -z.2 1)
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        (((JetWickMarkedLeg.splitBlack z.1 t).lowOn hS hSR slices φ l.1).jet l.2).value (jetShellSite x) *
        (((JetWickMarkedLeg.splitWhite z.1 t).lowOn hS hSR slices φ m.1).jet m.2).value (jetShellSite y)
    Summable (fun z => ‖L z‖) ∧ HasSum L
      (jetKernelOneStepShellPairing (jetShellMultiplierJets f) (l, x) (m, y)) := by
  intro f L
  have hfiber (w : Fin 2) : Summable (fun z : Fin 2 → ℤ => ‖L (w, z)‖) := by
    obtain ⟨_, _, h⟩ := jetWickRegionMarkedLoop_absMass f w l m (hG1 w) hS hSR slices φ
    exact (h x y).1
  have hs : Summable (fun z => ‖L z‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hfiber, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  have hsum := hs.of_norm.hasSum
  suffices heq : ∑' z, L z = jetKernelOneStepShellPairing (jetShellMultiplierJets f)
      (l, x) (m, y) by exact heq ▸ hsum
  rw [hs.of_norm.tsum_prod, tsum_fintype]
  have hh (w : Fin 2) : (∑' z : Fin 2 → ℤ, L (w, z)) =
      if jetBlackLabel w = l.1 ∧ m.1 = jetWhiteLabel w then
        jetShellMultiplierJets f l.2 m.2 w (x - y) else 0 :=
    (jetWickRegionMarkedLoop_hasSum hR hS hSR F w (hF w) (hz w) (hsupp w) slices φ l m x y).tsum_eq
  simp_rw [hh]
  obtain ⟨α, a⟩ := l
  obtain ⟨β, b⟩ := m
  fin_cases α <;> fin_cases β <;>
    simp [Fin.sum_univ_two, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor,
      jetKernelOneStepShellPairing]

private theorem jetWickRegionSplitLine_congr_site {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z z' : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q) (h : z k = z' k) :
    jetWickRegionSplitLine hS hSR slices φ a i π σ v z k = jetWickRegionSplitLine hS hSR slices φ a i π σ v z' k := by
  by_cases hloop : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
  · rw [jetWickRegionSplitLine_eq_loop_tests hS hSR slices φ a i π σ v z k hloop.1 hloop.2,
      jetWickRegionSplitLine_eq_loop_tests hS hSR slices φ a i π σ v z' k hloop.1 hloop.2]
    simp only [h]
  · rw [jetWickRegionSplitLine_eq_pairing_of_not_loop hS hSR slices φ a i π σ v z k hloop,
      jetWickRegionSplitLine_eq_pairing_of_not_loop hS hSR slices φ a i π σ v z' k hloop]

/-- The actual routed row is a function only of its own splitting variable. -/
@[expose] noncomputable def jetWickRegionSiteRow {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q)
    (z : jetWickSiteIndex a i σ k) : ℂ :=
  jetWickRegionSplitLine hS hSR slices φ a i π σ v (fun _ => jetWickSite a i σ k z) k

theorem jetWickRegionSiteRow_eq_splitLine {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q)
    (z : (j : Fin q) → jetWickSiteIndex a i σ j) :
    jetWickRegionSiteRow hS hSR slices φ a i π σ v k (z k) =
      jetWickRegionSplitLine hS hSR slices φ a i π σ v (fun j => jetWickSite a i σ j (z j)) k :=
  jetWickRegionSplitLine_congr_site hS hSR slices φ a i π σ v _ _ k rfl

/-- Summing the marked row gives exactly the matched covariance. For
every nonloop row the absolute mass is its covariance modulus. -/
theorem jetWickRegionSiteRow_hasSum
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v))) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q) :
    let C := jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
        (v (jetWickMatchedBlack σ k)) (v (jetWickMatchedWhite k))
    let L := jetWickRegionSiteRow hS hSR slices φ a i π σ v k
    Summable (fun z => ‖L z‖) ∧ HasSum L C ∧
      (¬(a.blackVertex (σ k) = i ∧ a.whiteVertex k = i) → (∑' z, ‖L z‖) = ‖C‖) := by
  intro C L
  by_cases h : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
  · let e : jetWickSiteIndex a i σ k ≃ Fin 2 × (Fin 2 → ℤ) := Equiv.cast (ite_eq_left h)
    obtain ⟨hs, ht⟩ := jetWickRegionMarkedLoop_hasSum_pairing hR hS hSR F hF hz hsupp slices φ
      (v (jetWickMatchedBlack σ k)).1 (v (jetWickMatchedWhite k)).1
      (v (jetWickMatchedBlack σ k)).2 (v (jetWickMatchedWhite k)).2 (hG1 _)
    refine ⟨?_, ?_, fun hn => False.elim (hn h)⟩
    · apply (hs.comp_injective e.injective).congr
      intro z
      dsimp only [Function.comp_def, L, jetWickRegionSiteRow]
      rw [jetWickRegionSplitLine_eq_loop_tests _ _ _ _ _ _ _ _ _ _ _ h.1 h.2]
      simp only [jetWickSite, dite_eq_left h, jetWickSplitConstant]
      rfl
    · apply (e.hasSum_iff.mpr ht).congr_fun
      intro z
      dsimp only [Function.comp_def, L, jetWickRegionSiteRow]
      rw [jetWickRegionSplitLine_eq_loop_tests _ _ _ _ _ _ _ _ _ _ _ h.1 h.2]
      simp only [jetWickSite, dite_eq_left h, jetWickSplitConstant]
      rfl
  · let e : jetWickSiteIndex a i σ k ≃ Unit := Equiv.cast (ite_eq_right h)
    have hL (z : jetWickSiteIndex a i σ k) : L z = C :=
      jetWickRegionSplitLine_eq_pairing_of_not_loop _ _ _ _ _ _ _ _ _ _ _ h
    have hs : HasSum (fun _ : Unit => C) C := by simp
    have ht : HasSum (fun _ : Unit => ‖C‖) ‖C‖ := by simp
    exact ⟨((e.hasSum_iff.mpr ht).congr_fun (fun z => congrArg norm (hL z))).summable,
      (e.hasSum_iff.mpr hs).congr_fun hL,
      fun _ => ((e.hasSum_iff.mpr ht).congr_fun (fun z => congrArg norm (hL z))).tsum_eq⟩

/-- A uniform bound on the absolute mass of all site rows that
have genuinely been split. All derivative and field labels are finite.
The bound depends on the shell and the test radius only. -/
theorem jetWickRegionSiteRow_split_mass_le
    {R : ℝ} {S : Set ℂ} (f : Fin 2 → ℂ → ℂ) (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets f JetMultiIndex.zero m w v‖)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {s q n : ℕ} (φ : JetLowFamily R n) (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
        (i : Fin s) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
        (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q),
        a.blackVertex (σ k) = i → a.whiteVertex k = i →
        (∑' z, ‖jetWickRegionSiteRow hS hSR slices φ a i π σ v k z‖) ≤ B := by
  choose D hD hbound using fun (w : Fin 2) (m m' : JetMultiIndex) =>
    jetShellMultiplierJets_regionSlice_absMass R S hS hSR f w m m' (hG1 m' w)
  let B₀ (w : Fin 2) := ∑ m : JetMultiIndex, ∑ m' : JetMultiIndex, D w m m'
  have hB₀ (w : Fin 2) : 0 ≤ B₀ w :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hD _ _ _))
  have hDle (w : Fin 2) (m m' : JetMultiIndex) : D w m m' ≤ B₀ w :=
    (Finset.single_le_sum (f := D w m) (fun _ _ => hD _ _ _) (Finset.mem_univ m')).trans
      (Finset.single_le_sum (f := fun m => ∑ m', D w m m')
        (fun _ _ => Finset.sum_nonneg (fun _ _ => hD _ _ _)) (Finset.mem_univ m))
  refine ⟨∑ w, B₀ w, Finset.sum_nonneg (fun w _ => hB₀ w), ?_⟩
  intro s q n φ a i π σ v k hb hw
  have hloop := And.intro hb hw
  let e : jetWickSiteIndex a i σ k ≃ Fin 2 × (Fin 2 → ℤ) := Equiv.cast (ite_eq_left hloop)
  let l := (v (jetWickMatchedBlack σ k)).1
  let m := (v (jetWickMatchedWhite k)).1
  let x := (v (jetWickMatchedBlack σ k)).2
  let y := (v (jetWickMatchedWhite k)).2
  let L (u : Fin 2 × (Fin 2 → ℤ)) :=
    ‖jetWickRegionSiteRow hS hSR slices φ a i π σ v k (e.symm u)‖
  have hfactor (w : Fin 2) (z : Fin 2 → ℤ) :
      L (w, z) =
        ‖jetWickSplitConstant *
          (if jetBlackLabel w = l.1 then
            ((jetShellRegionSlice R S hS hSR (jetBlackLabel w) (jetShellSite (-z 0, -z 1))).jet l.2).value
              (jetShellSite x) else 0) *
          (if m.1 = jetWhiteLabel w then
            jetShellMultiplierJets f JetMultiIndex.zero m.2 w ((-z 0, -z 1) - y) else 0)‖ := by
    dsimp only [L, jetWickRegionSiteRow]
    rw [jetWickRegionSplitLine_eq_loop_tests _ _ _ _ _ _ _ _ _ _ _ hb hw]
    have he : jetWickSite a i σ k (e.symm (w, z)) = (w, -z 0, -z 1) := by
      simp only [jetWickSite, dite_eq_left hloop]
      change ((e (e.symm (w, z))).1, -(e (e.symm (w, z))).2 0,
        -(e (e.symm (w, z))).2 1) = _
      rw [e.apply_symm_apply]
    rw [he, JetWickMarkedLeg.lowOn_jet, JetWickMarkedLeg.lowOn_jet]
  have hL (w : Fin 2) :
      Summable (fun z : Fin 2 → ℤ => L (w, z)) ∧ (∑' z : Fin 2 → ℤ, L (w, z)) ≤ B₀ w := by
    simp_rw [hfactor]
    by_cases h₁ : jetBlackLabel w = l.1 <;> by_cases h₂ : m.1 = jetWhiteLabel w
    · have hh := hbound w l.2 m.2 x y
      simpa only [ite_eq_left h₁, ite_eq_left h₂, jetWickSplitConstant] using
        And.intro hh.1 (hh.2.trans (hDle w l.2 m.2))
    all_goals simp [h₁, h₂, hB₀ w]
  have hs : Summable L :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun w => (hL w).1, Summable.of_finite⟩
  rw [← e.symm.tsum_eq]
  change (∑' z, L z) ≤ _
  rw [hs.tsum_prod, tsum_fintype]
  exact Finset.sum_le_sum (fun w _ => (hL w).2)

end TiltedIsing.Impl.RG
