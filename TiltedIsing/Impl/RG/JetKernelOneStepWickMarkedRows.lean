-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedLoop
public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedProduct
import Mathlib.Tactic

/-! # Exact rows for all complete Wick edges -/

public section
open Classical
open scoped ContDiff BigOperators
namespace TiltedIsing.Impl.RG

/-- Only a loop on the marked vertex introduces a flavor and a
splitting position. All other rows are indexed by a singleton. -/
@[expose] noncomputable def jetWickSiteIndex {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (σ : Equiv.Perm (Fin q)) (k : Fin q) : Type :=
  if a.blackVertex (σ k) = i ∧ a.whiteVertex k = i then
    Fin 2 × (Fin 2 → ℤ)
  else Unit

/-- Lattice position of the split row in the Fourier coefficient convention. -/
@[expose] noncomputable def jetWickSite {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (σ : Equiv.Perm (Fin q)) (k : Fin q) (z : jetWickSiteIndex a i σ k) :
    Fin 2 × (ℤ × ℤ) :=
  if h : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i then
    let w : Fin 2 × (Fin 2 → ℤ) := cast (if_pos h) z
    (w.1, -w.2 0, -w.2 1)
  else (0, 0)

private theorem jetWickSplitLine_congr_site {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z z' : Fin q → Fin 2 × (ℤ × ℤ)) (k : Fin q) (h : z k = z' k) :
    jetWickSplitLine slices φ a i π σ v z k = jetWickSplitLine slices φ a i π σ v z' k := by
  by_cases hloop : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
  · rw [jetWickSplitLine_eq_loop_tests slices φ a i π σ v z k hloop.1 hloop.2,
      jetWickSplitLine_eq_loop_tests slices φ a i π σ v z' k hloop.1 hloop.2]
    simp only [h]
  · rw [jetWickSplitLine_eq_pairing_of_not_loop slices φ a i π σ v z k hloop,
      jetWickSplitLine_eq_pairing_of_not_loop slices φ a i π σ v z' k hloop]

/-- The actual routed row is a function only of its own splitting variable. -/
@[expose] noncomputable def jetWickSiteRow {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q)
    (z : jetWickSiteIndex a i σ k) : ℂ :=
  jetWickSplitLine slices φ a i π σ v (fun _ => jetWickSite a i σ k z) k

theorem jetWickSiteRow_eq_splitLine {s q n : ℕ} {R : ℝ}
    {f : Fin 2 → ℂ → ℂ} (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q)
    (z : (j : Fin q) → jetWickSiteIndex a i σ j) :
    jetWickSiteRow slices φ a i π σ v k (z k) =
      jetWickSplitLine slices φ a i π σ v (fun j => jetWickSite a i σ j (z j)) k :=
  jetWickSplitLine_congr_site slices φ a i π σ v _ _ k rfl

/-- Summing the marked row gives exactly the matched covariance. For
every nonloop row the absolute mass is its covariance modulus. -/
theorem jetWickSiteRow_hasSum
    {s q n : ℕ} {R : ℝ} (hR : R ≤ Real.pi) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellSlicesAt R (fun v => jetShellInverseDensity 1 (F v))) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q) :
    let C := jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
        (v (jetWickMatchedBlack σ k)) (v (jetWickMatchedWhite k))
    let L := jetWickSiteRow slices φ a i π σ v k
    Summable (fun z => ‖L z‖) ∧ HasSum L C ∧
      (¬(a.blackVertex (σ k) = i ∧ a.whiteVertex k = i) → (∑' z, ‖L z‖) = ‖C‖) := by
  intro C L
  by_cases h : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
  · let e : jetWickSiteIndex a i σ k ≃ Fin 2 × (Fin 2 → ℤ) := Equiv.cast (if_pos h)
    obtain ⟨hs, ht⟩ := jetWickMarkedLoop_hasSum_pairing hR F hF hz hsupp slices φ
      (v (jetWickMatchedBlack σ k)).1 (v (jetWickMatchedWhite k)).1
      (v (jetWickMatchedBlack σ k)).2 (v (jetWickMatchedWhite k)).2 (hG1 _)
    refine ⟨?_, ?_, fun hn => False.elim (hn h)⟩
    · apply (hs.comp_injective e.injective).congr
      intro z
      dsimp only [Function.comp_def, L, jetWickSiteRow]
      rw [jetWickSplitLine_eq_loop_tests _ _ _ _ _ _ _ _ _ h.1 h.2]
      simp only [jetWickSite, dite_eq_left h, jetWickSplitConstant]
      rfl
    · apply (e.hasSum_iff.mpr ht).congr_fun
      intro z
      dsimp only [Function.comp_def, L, jetWickSiteRow]
      rw [jetWickSplitLine_eq_loop_tests _ _ _ _ _ _ _ _ _ h.1 h.2]
      simp only [jetWickSite, dite_eq_left h, jetWickSplitConstant]
      rfl
  · let e : jetWickSiteIndex a i σ k ≃ Unit := Equiv.cast (if_neg h)
    have hL (z : jetWickSiteIndex a i σ k) : L z = C :=
      jetWickSplitLine_eq_pairing_of_not_loop _ _ _ _ _ _ _ _ _ h
    have hs : HasSum (fun _ : Unit => C) C := by simp
    have ht : HasSum (fun _ : Unit => ‖C‖) ‖C‖ := by simp
    exact ⟨((e.hasSum_iff.mpr ht).congr_fun (fun z => congrArg norm (hL z))).summable,
      (e.hasSum_iff.mpr hs).congr_fun hL,
      fun _ => ((e.hasSum_iff.mpr ht).congr_fun (fun z => congrArg norm (hL z))).tsum_eq⟩

/-- A uniform bound on the absolute mass of all site rows that
have genuinely been split. All derivative and field labels are finite.
The bound depends on the shell and the test radius only. -/
theorem jetWickSiteRow_split_mass_le
    {R : ℝ} (f : Fin 2 → ℂ → ℂ) (slices : JetShellSlicesAt R f)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets f JetMultiIndex.zero m w v‖)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {s q n : ℕ} (φ : JetLowFamily R n) (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
        (i : Fin s) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
        (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (k : Fin q),
        a.blackVertex (σ k) = i → a.whiteVertex k = i →
        (∑' z, ‖jetWickSiteRow slices φ a i π σ v k z‖) ≤ B := by
  choose D hD hbound using fun (w : Fin 2) (m m' : JetMultiIndex) =>
    jetShellMultiplierJets_ballSlice_absMass R f w m m' (hG1 m' w)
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
  let e : jetWickSiteIndex a i σ k ≃ Fin 2 × (Fin 2 → ℤ) := Equiv.cast (if_pos hloop)
  let l := (v (jetWickMatchedBlack σ k)).1
  let m := (v (jetWickMatchedWhite k)).1
  let x := (v (jetWickMatchedBlack σ k)).2
  let y := (v (jetWickMatchedWhite k)).2
  let L (u : Fin 2 × (Fin 2 → ℤ)) :=
    ‖jetWickSiteRow slices φ a i π σ v k (e.symm u)‖
  have hfactor (w : Fin 2) (z : Fin 2 → ℤ) :
      L (w, z) =
        ‖jetWickSplitConstant *
          (if jetBlackLabel w = l.1 then
            ((jetShellBallSlice R (jetBlackLabel w) (jetShellSite (-z 0, -z 1))).jet l.2).value
              (jetShellSite x) else 0) *
          (if m.1 = jetWhiteLabel w then
            jetShellMultiplierJets f JetMultiIndex.zero m.2 w ((-z 0, -z 1) - y) else 0)‖ := by
    dsimp only [L, jetWickSiteRow]
    rw [jetWickSplitLine_eq_loop_tests _ _ _ _ _ _ _ _ _ hb hw]
    have he : jetWickSite a i σ k (e.symm (w, z)) = (w, -z 0, -z 1) := by
      simp only [jetWickSite, dite_eq_left hloop]
      change ((e (e.symm (w, z))).1, -(e (e.symm (w, z))).2 0,
        -(e (e.symm (w, z))).2 1) = _
      rw [e.apply_symm_apply]
    rw [he, JetWickMarkedLeg.low_jet, JetWickMarkedLeg.low_jet]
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
