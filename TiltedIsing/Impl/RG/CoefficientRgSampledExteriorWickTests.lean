-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickSplit
public import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumSlice
public import TiltedIsing.Impl.RG.JetKernelOneStepWickRegionClasses
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import Mathlib.Tactic

/-! # Marked Wick tests with support in the physical spectral region -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- A shell slice for a frozen opposing leg, whose measure lies in the
physical region. The same slice supplies all differentiated tests. -/
structure JetShellRegionSlices (R : ℝ) (S : Set ℂ) (f : Fin 2 → ℂ → ℂ) where
  field : (α : Fin 4) → Fin 4 → JetMultiIndex → (ℤ × ℤ) → JetLowFunction R α
  support : ∀ α β m y, ∀ᵐ q ∂(field α β m y).spectralMeasure, q ∈ S
  value : ∀ (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ)
    (m : JetMultiIndex) (x : ℤ × ℤ),
      ((field α β m' y).jet m).value (jetShellSite x) =
        if α.val % 2 = 0 then
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((α, m), x) ((β, m'), y)
        else
          jetKernelOneStepShellPairing (jetShellMultiplierJets f) ((β, m'), y) ((α, m), x)
  summable : ∀ (α β : Fin 4) (m' : JetMultiIndex) (y : ℤ × ℤ) (m : JetMultiIndex),
    Summable (fun x => ‖((field α β m' y).jet m).value (jetShellSite x)‖)

/-- A compact region supporting the shell multiplier supplies supported
slices simultaneously in all colors and jet orders. -/
noncomputable def JetShellRegionSlices.of_multiplier
    {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (hf : ∀ w, IntegrableOn (f w) S) (hsupp : ∀ w q, f w q ≠ 0 → q ∈ S)
    (hsum : ∀ (m m' : JetMultiIndex) (w : Fin 2),
      Summable (fun x => ‖jetShellMultiplierJets f m m' w x‖)) :
    JetShellRegionSlices R S f := by
  let test := jetKernelOneStep_multiplier_pairing_low_on_compact R S hS hSR f hf hsupp hsum
  exact
    { field := fun α β m' y => (test α β m' y).choose
      support := fun α β m' y => by
        rw [(test α β m' y).choose_spec.2.2]
        exact ae_restrict_mem hS.measurableSet
      value := fun α β m' y => (test α β m' y).choose_spec.1
      summable := fun α β m' y => (test α β m' y).choose_spec.2.1 }

/-- The zero test has the zero spectral measure, so its spectrum
lies in every region. -/
@[expose] noncomputable def JetLowFunction.zeroSpectral (R : ℝ) (α : Fin 4) : JetLowFunction R α where
  spectralMeasure := 0
  finite := inferInstance
  density := fun _ => 0
  density_integrable := integrable_zero ℂ ℂ 0
  support := by simp

private theorem jetRegionZero_jet (R : ℝ) (α : Fin 4) (m : JetMultiIndex) (z : ℂ) :
    ((JetLowFunction.zeroSpectral R α).jet m).value z = 0 := by
  rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum _ _).1]
  exact integral_zero_measure _

section

variable {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ} {n : ℕ}

/-- The four routes of a marked leg use the retained field, a translated
shell slice, or one of the two loop slices. The black loop slice uses
the same spectral region as the shell and retained fields. -/
@[expose] noncomputable def JetWickMarkedLeg.lowOn
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (row : JetWickMarkedLeg n) (α : Fin 4) : JetLowFunction R α :=
  match row with
  | .retained j => φ j α
  | .crossing black (b, y) =>
    if (α.val % 2 = 0 ↔ black = true) then B.field α b.1 b.2 y
    else JetLowFunction.zeroSpectral R α
  | .splitBlack w y =>
    if h : jetBlackLabel w = α then
      h ▸ jetShellRegionSlice R S hS hSR (jetBlackLabel w) (jetShellSite y)
    else JetLowFunction.zeroSpectral R α
  | .splitWhite w y => B.field α (jetBlackLabel w) JetMultiIndex.zero y

/-- All routes preserve the exact spectral support. -/
theorem JetWickMarkedLeg.lowOn_support
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (hφ : ∀ i α, ∀ᵐ q ∂(φ i α).spectralMeasure, q ∈ S)
    (row : JetWickMarkedLeg n) (α : Fin 4) :
    ∀ᵐ q ∂(row.lowOn hS hSR B φ α).spectralMeasure, q ∈ S := by
  cases row with
  | retained j => exact hφ j α
  | splitWhite w y => exact B.support α (jetBlackLabel w) JetMultiIndex.zero y
  | crossing black b =>
    obtain ⟨b, y⟩ := b
    simp only [JetWickMarkedLeg.lowOn]
    split_ifs
    · exact B.support α b.1 b.2 y
    · simp [JetLowFunction.zeroSpectral]
  | splitBlack w y =>
    simp only [JetWickMarkedLeg.lowOn]
    split_ifs with h
    · subst α
      exact jetShellRegionSlice_ae_mem R S hS hSR _ _
    · simp [JetLowFunction.zeroSpectral]

/-- Each row inserts exactly the Wick factor at a marked slot, for
every derivative label of the same low test. The split Black and White
rows fix the loop flavor before the marked label sums. -/
theorem JetWickMarkedLeg.lowOn_jet
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (row : JetWickMarkedLeg n) (a : JetLeg) (x : ℤ × ℤ) :
    ((row.lowOn hS hSR B φ a.1).jet a.2).value (jetShellSite x) =
    match row with
    | .retained j => φ.jetValue j a x
    | .crossing black b =>
      if black then jetKernelOneStepShellPairing (jetShellMultiplierJets f) (a, x) b
      else jetKernelOneStepShellPairing (jetShellMultiplierJets f) b (a, x)
    | .splitBlack w y =>
      if jetBlackLabel w = a.1 then
        ((jetShellRegionSlice R S hS hSR (jetBlackLabel w) (jetShellSite y)).jet a.2).value
          (jetShellSite x)
      else 0
    | .splitWhite w y =>
      if a.1 = jetWhiteLabel w then
        jetShellMultiplierJets f JetMultiIndex.zero a.2 w (y - x)
      else 0 := by
  cases row with
  | retained j => rfl
  | crossing black b =>
    have ha : a.1.val % 2 = 0 ∨ a.1.val % 2 = 1 := by omega
    cases black <;> rcases ha with h | h <;>
      simp [lowOn, h, jetRegionZero_jet]
    all_goals first
      | simpa [h] using B.value a.1 b.1.1 b.1.2 b.2 a.2 x
      | simp [jetKernelOneStepShellPairing, h]
  | splitBlack w y =>
    simp only [lowOn]
    split_ifs with h
    · obtain ⟨α, m⟩ := a
      dsimp only at h
      subst α
      rfl
    · exact jetRegionZero_jet _ _ _ _
  | splitWhite w y =>
    rw [lowOn, B.value a.1 (jetBlackLabel w) JetMultiIndex.zero y]
    obtain ⟨α, m⟩ := a
    fin_cases α <;> fin_cases w <;>
      simp [jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]

/-- A retained summable anchor, a crossing line, or the white split
line supplies a summable occurrence in the exact-region test. -/
theorem JetWickMarkedLeg.lowOn_summable
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (row : JetWickMarkedLeg n)
    (h : match row with
      | .retained j => ∀ a, Summable (fun x => ‖φ.jetValue j a x‖)
      | .crossing .. | .splitWhite .. => True
      | .splitBlack .. => False)
    (a : JetLeg) :
    Summable (fun x => ‖((row.lowOn hS hSR B φ a.1).jet a.2).value (jetShellSite x)‖) := by
  cases row with
  | retained j => exact h a
  | splitBlack w y => exact False.elim h
  | splitWhite w y => exact B.summable a.1 (jetBlackLabel w) JetMultiIndex.zero y a.2
  | crossing black b =>
    obtain ⟨b, y⟩ := b
    by_cases hb : a.1.val % 2 = 0 ↔ black = true
    · simpa only [JetWickMarkedLeg.lowOn, ite_eq_left hb] using B.summable a.1 b.1 b.2 y a.2
    · simp only [JetWickMarkedLeg.lowOn, ite_eq_right hb, jetRegionZero_jet, norm_zero, summable_zero]

end

/-- A full marked test retains the original order and color mask of
its datum, while taking all its spectra in the actual physical region. -/
@[expose] noncomputable def jetWickRegionDatumSlice
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ) : JetLowFamily R (d.degree i + 2) :=
  fun j α =>
    if α.val % 2 = 0 ↔ d.color i j = true then
      (jetWickRouteMarkedLeg d.family i π σ (jetWickOutsideConfiguration d.family i u.1)
        (fun k => jetWickSite d.family i σ k (u.2 k))
        ((d.family.words i).get (Fin.cast (d.length i).symm j))).lowOn hS hSR B φ α
    else JetLowFunction.zeroSpectral R α

/-- For a connected matching the complete marked test is supported in
the physical region and has a summable occurrence. Equality on that
region therefore suffices to switch the representative at the marked
vertex. The mark, Wick permutation, mask and outside data are fixed. -/
theorem jetWickRegionDatumSlice_lowForm_eq
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (h : K.LowEquivalentOn R S L) (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (φ : JetLowFamily R d.external)
    (hφ : ∃ j : Fin d.external, ∀ l, Summable (fun x => ‖φ.jetValue j l x‖))
    (hSupport : ∀ j α, ∀ᵐ q ∂(φ j α).spectralMeasure, q ∈ S)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (u : JetWickOutsideSites d.family i σ) :
    let ψ := jetWickRegionDatumSlice hS hSR B d i φ π σ u
    K.lowForm (d.degree i) ψ = L.lowForm (d.degree i) ψ := by
  intro ψ
  let v := jetWickOutsideConfiguration d.family i u.1
  let z := fun k => jetWickSite d.family i σ k (u.2 k)
  let row (t : Fin (d.family.words i).length) :=
    jetWickRouteMarkedLeg d.family i π σ v z ((d.family.words i).get t)
  obtain ⟨t, ht⟩ := jetWickRouteMarkedLeg_exists_anchor d.family i π σ v z φ hφ hconn
  let j := Fin.cast (d.length i) t
  have hc : Fin.cast (d.length i).symm j = t := by simp [j]
  have hψ (a : JetLeg) : Summable (fun x => ‖ψ.jetValue j a x‖) := by
    by_cases hColor : a.1.val % 2 = 0 ↔ d.color i j = true
    · simpa only [ψ, JetLowFamily.jetValue, jetWickRegionDatumSlice, ite_eq_left hColor, hc, row,
        v, z, jetShellSite]
        using (row t).lowOn_summable hS hSR B φ ht a
    · simp only [ψ, JetLowFamily.jetValue, jetWickRegionDatumSlice, ite_eq_right hColor,
        jetRegionZero_jet, norm_zero, summable_zero]
  have hψS (k : Fin (d.degree i + 2)) (α : Fin 4) :
      ∀ᵐ q ∂(ψ k α).spectralMeasure, q ∈ S := by
    dsimp only [ψ, jetWickRegionDatumSlice]
    split_ifs
    · exact (row _).lowOn_support hS hSR B φ hSupport α
    · simp [JetLowFunction.zeroSpectral]
  let τ := Equiv.swap (0 : Fin (d.degree i + 2)) j
  have hFirst : JetLowFamily.SummableFirst (fun k => ψ (τ k)) := by
    intro a
    change Summable (fun x => ‖ψ.jetValue (τ 0) a x‖)
    simpa [τ] using hψ a
  have he := h (d.degree i) (fun k => ψ (τ k)) hFirst (fun k α => hψS (τ k) α)
  rw [K.lowForm_permute, L.lowForm_permute] at he
  exact mul_left_cancel₀ (by exact_mod_cast (Equiv.Perm.sign τ).ne_zero) he

end TiltedIsing.Impl.RG
