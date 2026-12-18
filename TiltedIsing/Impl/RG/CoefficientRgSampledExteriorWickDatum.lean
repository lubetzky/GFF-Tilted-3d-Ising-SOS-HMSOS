-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickRows
public import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import Mathlib.Tactic

/-! # Connected Wick contractions on the adapted low-form class -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ContDiff BigOperators

/-- The complete marked integrand retains the Wick permutation sign,
the product of actual masked inputs, and all external factors. -/
@[expose] noncomputable def jetWickRegionDatumIntegrand {p : Fin 2 → ℝ × ℝ}
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ))
    (z : (k : Fin d.pairs) → jetWickSiteIndex d.family i σ k) : ℂ :=
  jetKernelOneStepInputProduct d.family (jetKernelOneStepMaskedInput d.family d.mask K) v *
    ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickRegionSiteRow hS hSR slices φ d.family i π σ v k (z k)) *
      ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
        (v (Fin.natAdd (d.pairs + d.pairs) j)).2

private theorem value_cast_word {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {m n : ℕ} (h : m = n) (w : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    K.value m (fun j => w (Fin.cast h j)) (fun j => x (Fin.cast h j)) = K.value n w x := by
  subst m
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Complete marked factorization in the exact Fubini coordinates. -/
theorem jetWickRegionDatumIntegrand_factor
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ)
    (w : Fin (d.degree i + 2) → JetLeg) (x : Fin (d.degree i + 2) → ℤ × ℤ) :
    let v := (jetWickDatumCoordinates d i σ).symm (u, w, x)
    jetWickRegionDatumIntegrand hS hSR slices d i K φ π σ v.1 v.2 =
      jetWickDatumCoefficient f d i K φ π σ u *
        ((K i).value (d.degree i + 2) w x *
          ∏ j, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue j (w j) (x j)) := by
  intro v
  let a := d.family
  let e := finCongr (d.length i)
  let v₀ := jetWickOutsideConfiguration a i u.1
  let z : Fin d.pairs → Fin 2 × (ℤ × ℤ) := fun k => jetWickSite a i σ k (u.2 k)
  let rows (t : Fin (a.words i).length) := jetWickRouteMarkedLeg a i π σ v₀ z ((a.words i).get t)
  have hv₂ : v.2 = u.2 := rfl
  have hcoord : jetWickMarkedCoordinates a i v.1 =
      (u.1, (fun j => w (e j)), fun j => x (e j)) := by
    change jetWickMarkedCoordinates d.family i ((jetWickMarkedCoordinates d.family i).symm
      (u.1, (fun j => w (e j)), fun j => x (e j))) = _
    exact (jetWickMarkedCoordinates d.family i).apply_symm_apply _
  have hv (j : Fin (a.words i).length) :
      v.1 ((a.words i).get j) = (w (e j), x (e j)) := by
    rw [← jetWickMarkedCoordinates_marked a i v.1 j, hcoord]
  have h0 : (jetWickMarkedCoordinates a i v₀).1 = u.1 :=
    congrArg Prod.fst ((jetWickMarkedCoordinates a i).apply_symm_apply _)
  have hout : ∀ j, a.owner j ≠ i → v.1 j = v₀ j :=
    jetWick_eq_at_outside_of_markedCoordinates a i v.1 v₀ (by rw [hcoord, h0])
  have hK : (K i).value (a.words i).length (fun j => w (e j)) (fun j => x (e j)) =
      (K i).value (d.degree i + 2) w x := value_cast_word (K i) (d.length i) w x
  let tests : JetLowFamily R (a.words i).length :=
    fun j α => (rows j).lowOn hS hSR slices φ α
  let mask (t : Fin (a.words i).length) (α : Fin 4) :=
    α.val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) t) = true
  have htest :
      (∏ j : Fin (a.words i).length, (tests.restrictLabels mask).jetValue
        j (w (e j)) (x (e j))) =
      ∏ j, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue j (w j) (x j) := by
    rw [← Equiv.prod_comp e]
    apply Finset.prod_congr rfl
    intro j _
    rw [JetLowFamily.restrictLabels_jetValue]
    have hj : Fin.cast (d.length i).symm (e j) = j := by simp [e]
    simp only [JetLowFamily.jetValue, jetWickRegionDatumSlice]
    rw [hj]
    change (if mask j (w (e j)).1 then _ else 0) = _
    by_cases h : mask j (w (e j)).1
    · have hColor : (w (e j)).1.val % 2 = 0 ↔ d.color i (e j) = true := h
      rw [ite_eq_left h, ite_eq_left hColor]
      rfl
    · have hColor : ¬((w (e j)).1.val % 2 = 0 ↔ d.color i (e j) = true) := h
      rw [ite_eq_right h, ite_eq_right hColor]
      symm
      rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum _ _).1]
      exact MeasureTheory.integral_zero_measure _
  unfold jetWickRegionDatumIntegrand
  rw [hv₂]
  have hs (k : Fin d.pairs) := jetWickRegionSiteRow_eq_splitLine hS hSR slices φ d.family i π σ v.1 k u.2
  simp_rw [hs]
  erw [jetWickRegion_marked_product_factor hS hSR slices φ d.family i d.mask K π σ v.1 z]
  rw [jetWickMarkedCoefficient_congr_outside _ d.family i d.mask K φ π σ v.1 v₀ hout]
  change jetWickDatumCoefficient f d i K φ π σ u * _ = _
  let fword (j : Fin (a.words i).length) := v.1 ((a.words i).get j)
  have hfword : fword = fun j => (w (e j), x (e j)) := funext hv
  have hp : (∏ j : Fin (a.words i).length,
        (((jetWickRouteMarkedLeg a i π σ v.1 z ((a.words i).get j)).lowOn
          hS hSR slices φ (fword j).1.1).jet (fword j).1.2).value (jetShellSite (fword j).2)) =
      ∏ j : Fin (a.words i).length,
        (((rows j).lowOn hS hSR slices φ (w (e j)).1).jet (w (e j)).2).value
          (jetShellSite (x (e j))) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hfword]
    erw [jetWickRouteMarkedLeg_congr_outside a i π σ v.1 v₀ z hout ((a.words i).get j)]
  have hm :
      jetKernelOneStepMaskedInput d.family d.mask K i (fun t => (fword t).1)
        (fun t => (fword t).2) =
      if d.mask i (fun t => w (e t)) then (K i).value (a.words i).length
        (fun t => w (e t)) (fun t => x (e t)) else 0 := by
    rw [hfword]
    rfl
  have hmask := d.mask_mul_jetProduct i tests (fun j => w (e j))
    (fun j => x (e j)) ((K i).value (a.words i).length (fun j => w (e j)) (fun j => x (e j)))
  erw [hp, hm, mul_assoc, hmask, hK, htest]
  simp only [jetWickDatumCoefficient, jetWickMarkedCoefficient, mul_assoc]

/-- Signed marked Fubini: the complete joint split sum is the
factorial times the sum of genuine marked low forms. -/
theorem jetWickRegionDatumIntegrand_tsum_eq_lowForm
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (h : Summable (fun v : (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k) =>
      ‖jetWickRegionDatumIntegrand hS hSR slices d i K φ π σ v.1 v.2‖)) :
    (∑' v : (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k),
      jetWickRegionDatumIntegrand hS hSR slices d i K φ π σ v.1 v.2) =
      (Nat.factorial (d.degree i + 2) : ℂ) *
        ∑' u, jetWickDatumCoefficient f d i K φ π σ u *
          (K i).lowForm (d.degree i) (jetWickRegionDatumSlice hS hSR slices d i φ π σ u) :=
  jetWick_marked_coordinates_fubini (K i) (d.degree i) (jetWickDatumCoordinates d i σ)
    (jetWickDatumCoefficient f d i K φ π σ) (jetWickRegionDatumSlice hS hSR slices d i φ π σ)
    (fun v => jetWickRegionDatumIntegrand hS hSR slices d i K φ π σ v.1 v.2)
    (jetWickRegionDatumIntegrand_factor hS hSR slices d i K φ π σ) h

set_option backward.isDefEq.respectTransparency false in
/-- A complete connected Wick matching, with its signed external
test, equals the marked family sum for that matching. -/
theorem jetWickRegionDatumMatching_tsum_eq_lowForm
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v)))
    {n : ℕ} (d : JetKernelOneStepColorDatum s) (hd : d.external = n + 2)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue (Fin.cast hd.symm 0) l x‖))
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀)
    (hpin : ∀ T : ℝ, 0 ≤ T →
      Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
        (v (Fin.natAdd (d.pairs + d.pairs) (Fin.cast hd.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family
          (jetKernelOneStepShellPairing (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
          (jetKernelOneStepMaskedInput d.family d.mask K) T (fun _ _ => 1) v.val)) :
    let f := fun w => jetShellInverseDensity 1 (F w)
    let g := jetKernelOneStepShellPairing (jetShellMultiplierJets f)
    (∑' v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ),
      jetWickMatchingTerm d.family g (jetKernelOneStepMaskedInput d.family d.mask K) σ v *
        ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
          (v (Fin.natAdd (d.pairs + d.pairs) j)).2) =
    (Nat.factorial (d.degree i + 2) : ℂ) *
      ∑' u, jetWickDatumCoefficient f d i K φ π σ u *
        (K i).lowForm (d.degree i) (jetWickRegionDatumSlice hS hSR slices d i φ π σ u) := by
  intro f g
  let a := d.family
  let U := jetKernelOneStepMaskedInput a d.mask K
  let V := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
  let Z := jetWickSiteIndex a i σ
  let L (v : V) (k : Fin d.pairs) := jetWickRegionSiteRow hS hSR slices φ a i π σ v k
  let G (v : V) := jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))
  let X (v : V) := ∏ j : Fin d.external, φ.jetValue (π j)
    (v (Fin.natAdd (d.pairs + d.pairs) j)).1 (v (Fin.natAdd (d.pairs + d.pairs) j)).2
  let M (v : V) := jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v
  let _ : Nonempty (Fin s) := ⟨⟨0, d.arity_pos⟩⟩
  obtain ⟨B, hB, hbound⟩ := jetWickRegionSiteRow_split_mass_le f hS hSR slices hG1
  let T := 1 + B + C₀
  have hT : 0 < T := by positivity
  have hBT : B ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hCT : C₀ ≤ T ^ 2 := by dsimp [T]; nlinarith
  have hGG (v : V) (b w : Fin d.pairs) : ‖G v b w‖ ≤ T ^ 2 :=
    (hcov _ _).trans hCT
  have hrow (v : V) (k : Fin d.pairs) :=
    jetWickRegionSiteRow_hasSum hR hS hSR F hF hz hsupp hG1 slices φ a i π σ v k
  have hL₁ (v : V) (k : Fin d.pairs) : Summable (fun z => ‖L v k z‖) := (hrow v k).1
  have hL₂ (v : V) (k : Fin d.pairs) : HasSum (L v k) (G v (σ k) k) := (hrow v k).2.1
  have hL₃ (v : V) (k : Fin d.pairs) (he : a.blackVertex (σ k) = a.whiteVertex k) :
      (∑' z, ‖L v k z‖) ≤ T ^ 2 := by
    by_cases hh : a.blackVertex (σ k) = i ∧ a.whiteVertex k = i
    · exact (hbound φ a i π σ v k hh.1 hh.2).trans hBT
    · rw [(hrow v k).2.2 hh]
      exact hGG v (σ k) k
  have hL₄ (v : V) (k : Fin d.pairs) (hne : a.blackVertex (σ k) ≠ a.whiteVertex k) :
      (∑' z, ‖L v k z‖) = ‖G v (σ k) k‖ :=
    (hrow v k).2.2 (fun h => hne (h.1.trans h.2.symm))
  have heven (j : Fin s) : Even (a.words j).length := (d.length j).symm ▸ d.even j
  have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
  have hM : Summable (fun v => ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T) := by
    have hp := hpin T hT.le
    have hw : ∀ v : V, ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T =
        ‖X v‖ * jetKernelOneStepCompleteMajorant a g U T (fun _ _ => 1) v := by
      intro v
      change ‖jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v‖ *
        jetKernelOneStepWickMajorant a (G v) T =
        ‖X v‖ * (1 * ‖jetKernelOneStepInputProduct a U v‖ * jetKernelOneStepWickMajorant a (G v) T)
      rw [norm_mul, norm_mul, hsign, mul_one, one_mul, mul_comm _ ‖X v‖]
      exact mul_assoc _ _ _
    simp_rw [hw]
    -- Transport the full low-family test and its anchor through the exact output degree.
    change Summable (fun v : V => _)
    have hs := jetWickMajorant_permutedLowForm_summable_of_degree a
      (jetKernelOneStepShellPairingData p (jetShellMultiplierJets f))
      d.mask K T hT.le hd φ hφ π hp
    exact hs
  have hs := jetWick_split_sites_joint_summable a heven σ hconn Z G M T hT hGG L
    hL₁ hL₃ hL₄ hM
  have he := jetWick_split_matching_tsum a heven σ hconn Z G M T hT hGG L
    hL₁ hL₂ hL₃ hL₄ hM
  have hbefore (v : V) :
      jetWickMatchingTerm a g U σ v * X v = M v * ∏ k, G v (σ k) k := by
    have hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ := hconn
    erw [jetWickMatchingTerm, ite_eq_left hc]
    change jetKernelOneStepInputProduct a U v *
      ((Equiv.Perm.sign σ : ℂ) * ∏ k, G v (σ k) k) * X v =
      (jetKernelOneStepInputProduct a U v * (Equiv.Perm.sign σ : ℂ) * X v) *
        ∏ k, G v (σ k) k
    ring
  have hafter (v : V × ((k : Fin d.pairs) → Z k)) :
      M v.1 * (∏ k, L v.1 k (v.2 k)) = jetWickRegionDatumIntegrand hS hSR slices d i K φ π σ v.1 v.2 := by
    change (jetKernelOneStepInputProduct a U v.1 * (Equiv.Perm.sign σ : ℂ) * X v.1) *
      (∏ k, L v.1 k (v.2 k)) =
      jetKernelOneStepInputProduct a U v.1 *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k, L v.1 k (v.2 k)) * X v.1
    ring
  have hnorm : Summable (fun v : V × ((k : Fin d.pairs) → Z k) =>
      ‖jetWickRegionDatumIntegrand hS hSR slices d i K φ π σ v.1 v.2‖) :=
    hs.congr (fun v => congrArg norm (hafter v))
  change (∑' v : V, jetWickMatchingTerm a g U σ v * X v) = _
  calc
    _ = ∑' v : V, M v * ∏ k, G v (σ k) k := tsum_congr hbefore
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), M v.1 * ∏ k, L v.1 k (v.2 k) := he
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), jetWickRegionDatumIntegrand hS hSR slices d i K φ π σ v.1 v.2 :=
      tsum_congr hafter
    _ = _ := jetWickRegionDatumIntegrand_tsum_eq_lowForm hS hSR slices d i K φ π σ hnorm

set_option backward.isDefEq.respectTransparency false in
/-- A single change of representative preserves the output low form
for every complete canonical datum. The two pinned mass conditions are
proved on finite inputs. -/
theorem JetKernel.oneStepColorContraction_lowEquivalentOn_update_of_pinned
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v)))
    (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (K L : Fin s → JetKernel p) (hother : ∀ j, j ≠ i → K j = L j)
    (hclass : (K i).LowEquivalentOn R S (L i))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀)
    (hpin : ∀ V ∈ ({K, L} : Finset (Fin s → JetKernel p)), ∀ T : ℝ, 0 ≤ T →
      Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
        (v (Fin.natAdd (d.pairs + d.pairs) ⟨0, by have := d.nonconstant; change 2 ≤ d.external at this; omega⟩)).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family
          (jetKernelOneStepShellPairing (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
          (jetKernelOneStepMaskedInput d.family d.mask V) T (fun _ _ => 1) v.val)) :
    let g := jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
    (JetKernel.oneStepColorContraction g s d K).LowEquivalentOn R S
      (JetKernel.oneStepColorContraction g s d L) := by
  intro g n φ hφ hSupport
  let _ : Nonempty (Fin s) := ⟨⟨0, d.arity_pos⟩⟩
  let heven (j : Fin s) : Even (d.family.words j).length := (d.length j).symm ▸ d.even j
  by_cases hd : d.external = n + 2
  · let ψ : JetLowFamily R d.external := fun j => φ (Fin.cast hd j)
    have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hd.symm 0) l x‖) := by
      simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
    have hp (V : Fin s → JetKernel p) (hV : V ∈ ({K, L} : Finset (Fin s → JetKernel p)))
        (T : ℝ) (hT : 0 ≤ T) :
        Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
          (v (Fin.natAdd (d.pairs + d.pairs) (Fin.cast hd.symm 0))).2 = 0} =>
          jetKernelOneStepCompleteMajorant d.family g.value
            (jetKernelOneStepMaskedInput d.family d.mask V) T (fun _ _ => 1) v.val) :=
      hpin V hV T hT
    let T := 1 + C₀
    have hT : 0 < T := by positivity
    have hCG (l m : JetLeg × (ℤ × ℤ)) : ‖g.value l m‖ ≤ T ^ 2 :=
      (hcov l m).trans (by dsimp [T]; nlinarith)
    have hK := jetWick_output_wick_sum hd d.family d.nonconstant heven g d.mask K T hT hCG ψ hψ
      (hp K (by simp) T hT.le)
    have hL := jetWick_output_wick_sum hd d.family d.nonconstant heven g d.mask L T hT hCG ψ hψ
      (hp L (by simp) T hT.le)
    have hψ_eq : (fun j => ψ (Fin.cast hd.symm j)) = φ := by
      funext j
      simp [ψ]
    rw [hψ_eq] at hK hL
    let W (V : Fin s → JetKernel p) (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs)) :=
      ∑' v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ),
        jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask V) σ v *
          ∏ j : Fin d.external, ψ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
            (v (Fin.natAdd (d.pairs + d.pairs) j)).2
    have hw (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs)) :
        W K π σ = W L π σ := by
      by_cases hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤
      · have hsumK := jetWickRegionDatumMatching_tsum_eq_lowForm hR hS hSR F hF hz hsupp hG1 slices d hd
          i K ψ hψ π σ hc C₀ hC₀ hcov (hp K (by simp))
        have hsumL := jetWickRegionDatumMatching_tsum_eq_lowForm hR hS hSR F hF hz hsupp hG1 slices d hd
          i L ψ hψ π σ hc C₀ hC₀ hcov (hp L (by simp))
        refine hsumK.trans (Eq.trans ?_ hsumL.symm)
        apply congrArg ((Nat.factorial (d.degree i + 2) : ℂ) * ·)
        apply tsum_congr
        intro u
        have hh := jetWickRegionDatumSlice_lowForm_eq hclass hS hSR slices d i ψ
          ⟨Fin.cast hd.symm 0, hψ⟩ (fun j α => hSupport (Fin.cast hd j) α) π σ hc u
        erw [hh]
        unfold jetWickDatumCoefficient
        have hh' := jetWickMarkedCoefficient_congr_otherKernels g.value d.family i d.mask K L
          hother ψ π σ (jetWickOutsideConfiguration d.family i u.1)
        exact congrArg (· * (L i).lowForm (d.degree i) (jetWickRegionDatumSlice hS hSR slices d i ψ π σ u)) hh'
      · have hz (V : Fin s → JetKernel p) : W V π σ = 0 := by
          change (∑' v, jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask V) σ v *
            (∏ j : Fin d.external, ψ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
              (v (Fin.natAdd (d.pairs + d.pairs) j)).2)) = 0
          have he (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
              jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask V) σ v = 0 := by
            erw [jetWickMatchingTerm, ite_eq_right hc, mul_zero]
          simp only [he, zero_mul, tsum_zero]
        rw [hz K, hz L]
    let c := (Nat.factorial (n + 2) : ℂ)⁻¹
    let b := c * jetKernelOneStepDatumNormalization d.family * d.family.wickSign
    exact hK.trans ((congrArg (c * ·) (show (∑ π : Equiv.Perm (Fin d.external),
      (Equiv.Perm.sign π : ℂ) * (b * ∑ σ, W K π σ)) = ∑ π : Equiv.Perm (Fin d.external),
        (Equiv.Perm.sign π : ℂ) * (b * ∑ σ, W L π σ) from
      Finset.sum_congr rfl fun π _ => congrArg (fun u => (Equiv.Perm.sign π : ℂ) * (b * u))
        (Finset.sum_congr rfl fun σ _ => hw π σ))).trans hL.symm)
  · have hzK (V : Fin s → JetKernel p) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
        (JetKernel.oneStepColorContraction g s d V).value (n + 2) a x = 0 := by
      unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
      simp only [JetKernel.oneStepSector]
      exact dite_eq_right (Ne.symm hd)
    simp only [JetKernel.lowForm, hzK, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.RG
