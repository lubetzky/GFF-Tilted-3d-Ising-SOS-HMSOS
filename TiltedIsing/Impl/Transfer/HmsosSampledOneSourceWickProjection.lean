-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickDatum
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePinnedTest
import Mathlib.Tactic

/-! # Factoring a signed low-field Wick test at its marked raw child -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators ContDiff

/-- Factor the split Wick product at the marked raw kernel.
The ordinary children retain their original jet kernels. -/
private theorem rawMarkedProduct_factor
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (U : SourceRGRawKernel) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) :
    jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask (Function.update (fun l => (K l).value) i U)) v *
      ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickRegionSplitLine hS hSR slices φ a i π σ v z k) *
        (∏ j : Fin n, φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
          (v (Fin.natAdd (q + q) j)).2) =
      jetWickMarkedCoefficient (jetKernelOneStepShellPairing (jetShellMultiplierJets f))
        a i mask K φ π σ v *
      (sourceRGRawMaskedInput a mask (Function.update (fun l => (K l).value) i U) i (fun t => (v ((a.words i).get t)).1)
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
  let A (j : Fin s) := sourceRGRawMaskedInput a mask (Function.update (fun l => (K l).value) i U) j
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
  have hord :
      (∏ j, if j = i then 1 else A j) =
        ∏ j, if j = i then 1 else jetKernelOneStepMaskedInput a mask K j
          (fun t => (v ((a.words j).get t)).1) (fun t => (v ((a.words j).get t)).2) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj]
    · simp only [A, ite_eq_right hj, sourceRGRawMaskedInput,
        jetKernelOneStepMaskedInput, Function.update_of_ne hj]
  rw [hext, hinput, hord, ← hmarked, ← hwords]
  ring

/-- The physical tested integrand with all marked child positions
measured relative to the fixed source origin. -/
@[expose] noncomputable def sourceRGRawRegionDatumIntegrand {p : Fin 2 → ℝ × ℝ}
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ))
    (z : (k : Fin d.pairs) → jetWickSiteIndex d.family i σ k) : ℂ :=
  jetKernelOneStepInputProduct d.family
      (sourceRGRawMaskedInput d.family d.mask (Function.update (fun l => (K l).value) i U)) v *
    ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickRegionSiteRow hS hSR slices φ d.family i π σ v k (z k)) *
      ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
        (v (Fin.natAdd (d.pairs + d.pairs) j)).2

private theorem raw_value_cast_word (U : SourceRGRawKernel)
    {m n : ℕ} (h : m = n) (w : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    U m (fun j => w (Fin.cast h j)) (fun j => x (Fin.cast h j)) = U n w x := by
  subst m
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Complete marked factorization in the exact Fubini coordinates. -/
theorem sourceRGRawRegionDatumIntegrand_factor
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ)
    (w : Fin (d.degree i + 2) → JetLeg) (x : Fin (d.degree i + 2) → ℤ × ℤ) :
    let v := (jetWickDatumCoordinates d i σ).symm (u, w, x)
    sourceRGRawRegionDatumIntegrand hS hSR slices d i K U φ π σ v.1 v.2 =
      jetWickDatumCoefficient f d i K φ π σ u *
        (U (d.degree i + 2) w x *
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
  have hK : U (a.words i).length (fun j => w (e j)) (fun j => x (e j)) =
      U (d.degree i + 2) w x := raw_value_cast_word U (d.length i) w x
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
  unfold sourceRGRawRegionDatumIntegrand
  rw [hv₂]
  have hs (k : Fin d.pairs) := jetWickRegionSiteRow_eq_splitLine hS hSR slices φ d.family i π σ v.1 k u.2
  simp_rw [hs]
  erw [rawMarkedProduct_factor hS hSR slices φ d.family i d.mask K U π σ v.1 z]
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
      sourceRGRawMaskedInput d.family d.mask (Function.update (fun l => (K l).value) i U) i (fun t => (fword t).1)
        (fun t => (fword t).2) =
      if d.mask i (fun t => w (e t)) then U (a.words i).length
        (fun t => w (e t)) (fun t => x (e t)) else 0 := by
    rw [hfword]
    simp only [sourceRGRawMaskedInput, Function.update_self]
    rfl
  have hmask := d.mask_mul_jetProduct i tests (fun j => w (e j))
    (fun j => x (e j)) (U (a.words i).length (fun j => w (e j)) (fun j => x (e j)))
  erw [hp, hm, mul_assoc, hmask, hK, htest]
  simp only [jetWickDatumCoefficient, jetWickMarkedCoefficient, mul_assoc]
/-- Absolute summability in the joint marked coordinates preserves the
signed Wick coefficient when the marked positions are summed first. -/
theorem sourceRGRawRegionDatumIntegrand_tsum_eq_of_absoluteMass
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs)) :
    let A := (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k)
    let F (v : A) := sourceRGRawRegionDatumIntegrand hS hSR slices d i K U φ π σ v.1 v.2
    Summable (fun v => ‖F v‖) →
    (∑' v, F v) =
      ∑' u, jetWickDatumCoefficient f d i K φ π σ u *
        ∑ α : Fin (d.degree i + 2) → JetLeg, ∑' x,
          U (d.degree i + 2) α x *
            ∏ l, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue l (α l) (x l) := by
  intro A F hF
  let e := jetWickDatumCoordinates d i σ
  let C := jetWickDatumCoefficient f d i K φ π σ
  let ψ := jetWickRegionDatumSlice hS hSR slices d i φ π σ
  have h := (hF.comp_injective e.symm.injective).of_norm
  rw [← e.symm.tsum_eq F, h.tsum_prod]
  apply tsum_congr
  intro u
  rw [(h.prod_factor u).tsum_prod, tsum_fintype]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  exact sourceRGRawRegionDatumIntegrand_factor hS hSR slices d i K U φ π σ u α x

/-- A marked raw representative can be changed after the Wick expression
is split into low fields. The same outside coefficient multiplies each
full test of the marked child. The spectral condition includes both
crossing lines and the split self loops (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawRegionDatumIntegrand_tsum_congr_of_fullPairings
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (U W : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (hφ : ∀ l α, ∀ᵐ q ∂(φ l α).spectralMeasure, q ∈ S)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hPair : ∀ ψ : JetLowFamily R (d.degree i + 2),
      (∀ l α, ∀ᵐ q ∂(ψ l α).spectralMeasure, q ∈ S) →
      (∑ α, ∑' x, U (d.degree i + 2) α x *
        ∏ l, ψ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W (d.degree i + 2) α x *
          ∏ l, ψ.jetValue l (α l) (x l)) :
    let A := (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k)
    let F (V : SourceRGRawKernel) (v : A) :=
      sourceRGRawRegionDatumIntegrand hS hSR slices d i K V φ π σ v.1 v.2
    Summable (fun v => ‖F U v‖) → Summable (fun v => ‖F W v‖) →
      (∑' v, F U v) = ∑' v, F W v := by
  intro A F hU hW
  rw [sourceRGRawRegionDatumIntegrand_tsum_eq_of_absoluteMass hS hSR slices d i K U φ π σ hU,
    sourceRGRawRegionDatumIntegrand_tsum_eq_of_absoluteMass hS hSR slices d i K W φ π σ hW]
  apply tsum_congr
  intro u
  apply congrArg (jetWickDatumCoefficient f d i K φ π σ u * ·)
  apply hPair
  intro l α
  dsimp only [jetWickRegionDatumSlice]
  split_ifs
  · exact JetWickMarkedLeg.lowOn_support hS hSR slices φ hφ _ α
  · simp [JetLowFunction.zeroSpectral]

set_option backward.isDefEq.respectTransparency false in
/-- Split the signed matching in absolute marked coordinates. The
unweighted complete majorant pays both the original matching and the
summation over the split-loop sites. -/
private theorem rawMatching_split_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun v => jetShellInverseDensity 1 (F v)))
    (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (Y : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀)
    (hMass : ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant d.family
        (jetKernelOneStepShellPairing (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
        (sourceRGRawMaskedInput d.family d.mask (Function.update (fun l => (K l).value) i Y))
        T (fun _ _ => 1))) :
    let f := fun w => jetShellInverseDensity 1 (F w)
    let g := jetKernelOneStepShellPairing (jetShellMultiplierJets f)
    let input := sourceRGRawMaskedInput d.family d.mask (Function.update (fun l => (K l).value) i Y)
    let V := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    let Z := jetWickSiteIndex d.family i σ
    let L (v : V) := jetWickMatchingTerm d.family g input σ v *
      ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
        (v (Fin.natAdd (d.pairs + d.pairs) j)).2
    let A (v : V × ((k : Fin d.pairs) → Z k)) :=
      sourceRGRawRegionDatumIntegrand hS hSR slices d i K Y φ π σ v.1 v.2
    Summable (fun v => ‖L v‖) ∧ Summable (fun v => ‖A v‖) ∧ (∑' v, L v) = ∑' v, A v := by
  intro f g U V Z T₀ A
  let a : GaussianOccurrenceFamily (Fin s) (d.pairs + d.pairs + d.external) := d.family
  let L (v : V) (k : Fin d.pairs) := jetWickRegionSiteRow hS hSR slices φ a i π σ v k
  let G (v : V) : Matrix (Fin d.pairs) (Fin d.pairs) ℂ :=
    jetKernelOneStepCovariance g (fun j => v (Fin.castAdd d.external j))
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
    let mass (j : Fin d.external) (l : JetLeg) :=
      ∫ q, ‖((φ (π j) l.1).jet l.2).density q‖ ∂((φ (π j) l.1).jet l.2).spectralMeasure
    let b (j : Fin d.external) := ∑ l : JetLeg, mass j l
    have hmass (j : Fin d.external) (l : JetLeg) : 0 ≤ mass j l :=
      MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
    have hX (v : V) : ‖X v‖ ≤ ∏ j, b j := by
      unfold X
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      exact (JetLowFunction.norm_value_le _ _).trans
        (Finset.single_le_sum (fun l _ => hmass j l) (Finset.mem_univ _))
    apply ((hMass T hT.le).mul_left (∏ j, b j)).of_nonneg_of_le
    · intro v
      unfold jetKernelOneStepWickMajorant
      positivity
    · intro v
      have hW : 0 ≤ jetKernelOneStepWickMajorant a (G v) T := by
        unfold jetKernelOneStepWickMajorant
        positivity
      have ht := mul_le_mul_of_nonneg_right (hX v) (mul_nonneg (norm_nonneg (jetKernelOneStepInputProduct a U v)) hW)
      change ‖M v‖ * jetKernelOneStepWickMajorant a (G v) T ≤
        (∏ j, b j) * (1 * ‖jetKernelOneStepInputProduct a U v‖ * jetKernelOneStepWickMajorant a (G v) T)
      simp only [M, norm_mul, hsign, mul_one, one_mul]
      exact (le_of_eq (by ring)).trans (ht.trans_eq (by ring))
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
      M v.1 * (∏ k, L v.1 k (v.2 k)) = sourceRGRawRegionDatumIntegrand hS hSR slices d i K Y φ π σ v.1 v.2 := by
    change (jetKernelOneStepInputProduct a U v.1 * (Equiv.Perm.sign σ : ℂ) * X v.1) *
      (∏ k, L v.1 k (v.2 k)) =
      jetKernelOneStepInputProduct a U v.1 *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k, L v.1 k (v.2 k)) * X v.1
    ring
  have hnorm : Summable (fun v : V × ((k : Fin d.pairs) → Z k) =>
      ‖sourceRGRawRegionDatumIntegrand hS hSR slices d i K Y φ π σ v.1 v.2‖) :=
    hs.congr (fun v => congrArg norm (hafter v))
  refine ⟨?_, hnorm, ?_⟩
  · refine hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    change ‖jetWickMatchingTerm a g U σ v * X v‖ ≤ _
    rw [hbefore, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_prod]
    have hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ := hconn
    have h := jetKernelOneStep_wickPermutation_le_majorant (q := d.pairs) (n := d.external)
      a heven (G v) T hT (hGG v) σ
    simpa only [ite_eq_left hc, gaussianMomentCoefficient, norm_mul, norm_prod,
      hsign, one_mul] using h
  change (∑' v : V, jetWickMatchingTerm a g U σ v * X v) = _
  calc
    _ = ∑' v : V, M v * ∏ k, G v (σ k) k := tsum_congr hbefore
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), M v.1 * ∏ k, L v.1 k (v.2 k) := he
    _ = ∑' v : V × ((k : Fin d.pairs) → Z k), sourceRGRawRegionDatumIntegrand hS hSR slices d i K Y φ π σ v.1 v.2 :=
      tsum_congr hafter

private theorem rawAlternatedForm_eq_matching_sum
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {R : ℝ} (φ : JetLowFamily R n)
    (hK : ∀ (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q)),
      Summable (fun v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
        ‖jetWickMatchingTerm a g K σ v * ∏ i, φ.jetValue (π i)
          (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2‖)) :
    (∑ α : Fin n → JetLeg, ∑' x,
      jetKernelOneStepAlternatingContraction a g K α x * ∏ i, φ.jetValue i (α i) (x i)) =
      (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization a * a.wickSign) *
          ∑ σ : Equiv.Perm (Fin q), ∑' v : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
            jetWickMatchingTerm a g K σ v * ∏ i, φ.jetValue (π i)
              (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2) := by
  obtain ⟨l, hl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  subst n
  let N := jetKernelOneStepNormalizedContraction a g K
  have h (π : Equiv.Perm (Fin (l + 2))) :=
    jetWickOrderedForm_summable_and_eq_matching_sum a heven g K (fun j => φ (π j)) (hK π)
  unfold jetKernelOneStepAlternatingContraction
  rw [jetWickAlternatedForm_eq_ordered_tests N φ (fun π => (h π).1)]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  apply congrArg ((Equiv.Perm.sign π : ℂ) * ·)
  have hp := (h π).2
  have hFac : ((l + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ (inv_ne_zero hFac)
  simpa only [N, JetLowFamily.jetValue, mul_assoc] using hp

/-- The exact signed raw contraction preserves equality of full low
pairings at its marked child. This includes the loop split, all connected
matchings, and output antisymmetrization. The complete majorants use
absolute marked positions (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_tested_eq_of_fullPairings
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {S : Set ℂ} (hR : R ≤ Real.pi)
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → q ∈ S)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellRegionSlices R S (fun w => jetShellInverseDensity 1 (F w)))
    (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (K : Fin s → JetKernel p) (U W : SourceRGRawKernel)
    (φ : JetLowFamily R d.external) (hφ : ∀ j α, ∀ᵐ q ∂(φ j α).spectralMeasure, q ∈ S)
    (hPair : ∀ ψ : JetLowFamily R (d.degree i + 2),
      (∀ j α, ∀ᵐ q ∂(ψ j α).spectralMeasure, q ∈ S) →
      (∑ α, ∑' x, U (d.degree i + 2) α x * ∏ j, ψ.jetValue j (α j) (x j)) =
        ∑ α, ∑' x, W (d.degree i + 2) α x * ∏ j, ψ.jetValue j (α j) (x j))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀) :
    let g := jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
    let inputs (Y : SourceRGRawKernel) := Function.update (fun l => (K l).value) i Y
    (∀ Y ∈ ({U, W} : Set SourceRGRawKernel), ∀ T : ℝ, 0 ≤ T →
      Summable (jetKernelOneStepCompleteMajorant d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (inputs Y)) T (fun _ _ => 1))) →
    (∑ α : Fin d.external → JetLeg, ∑' x,
      sourceRGRawColorContraction g s d (inputs U) d.external α x *
        ∏ j, φ.jetValue j (α j) (x j)) =
      ∑ α : Fin d.external → JetLeg, ∑' x,
        sourceRGRawColorContraction g s d (inputs W) d.external α x *
          ∏ j, φ.jetValue j (α j) (x j) := by
  intro g inputs hMass
  let a := d.family
  let M (Y : SourceRGRawKernel) := sourceRGRawMaskedInput a d.mask (inputs Y)
  let P (Y : SourceRGRawKernel) (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
      (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    jetWickMatchingTerm a g.value (M Y) σ v * ∏ j, φ.jetValue (π j)
      (v (Fin.natAdd (d.pairs + d.pairs) j)).1 (v (Fin.natAdd (d.pairs + d.pairs) j)).2
  let _ : Nonempty (Fin s) := ⟨⟨0, d.arity_pos⟩⟩
  have heven (l : Fin s) : Even (a.words l).length := (d.length l).symm ▸ d.even l
  have hzero (Y : SourceRGRawKernel) π σ
      (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid ≠ ⊤)
      (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) : P Y π σ v = 0 := by
    simp only [P, jetWickMatchingTerm, ite_eq_right hc, mul_zero, zero_mul]
  have hsplit (Y : SourceRGRawKernel) (hY : Y ∈ ({U, W} : Set SourceRGRawKernel)) π σ
      (hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤) :=
    rawMatching_split_of_completeMajorant hR hS hSR F hF hz hsupp hG1 slices d i K Y φ π σ
      hc C₀ hC₀ hcov (hMass Y hY)
  have hs (Y : SourceRGRawKernel) (hY : Y ∈ ({U, W} : Set SourceRGRawKernel)) π σ :
      Summable (fun v => ‖P Y π σ v‖) := by
    by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
    · exact (hsplit Y hY π σ hc).1
    · simp only [hzero Y π σ hc, norm_zero, summable_zero]
  have heq π σ : (∑' v, P U π σ v) = ∑' v, P W π σ v := by
    by_cases hc : (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤
    · have hu := hsplit U (by simp) π σ hc
      have hw := hsplit W (by simp) π σ hc
      exact hu.2.2.trans ((sourceRGRawRegionDatumIntegrand_tsum_congr_of_fullPairings hS hSR
        slices d i K U W φ hφ π σ hPair hu.2.1 hw.2.1).trans hw.2.2.symm)
    · simp only [hzero U π σ hc, hzero W π σ hc, tsum_zero]
  have hcoeff (Y : SourceRGRawKernel) (α : Fin d.external → JetLeg)
      (x : Fin d.external → ℤ × ℤ) :
      sourceRGRawColorContraction g s d (inputs Y) d.external α x =
        jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value (M Y) α x := by
    change sourceRGRawSector
      (jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) a g.value (M Y))
      d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
  simp_rw [hcoeff]
  rw [rawAlternatedForm_eq_matching_sum (q := d.pairs) (n := d.external)
      a d.nonconstant heven g.value (M U) φ (hs U (by simp)),
    rawAlternatedForm_eq_matching_sum (q := d.pairs) (n := d.external)
      a d.nonconstant heven g.value (M W) φ (hs W (by simp))]
  change (d.external.factorial : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin d.external),
    (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization a * a.wickSign) *
      ∑ σ : Equiv.Perm (Fin d.pairs), ∑' v, P U π σ v)) =
    (d.external.factorial : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin d.external),
    (Equiv.Perm.sign π : ℂ) * ((jetKernelOneStepDatumNormalization a * a.wickSign) *
      ∑ σ : Equiv.Perm (Fin d.pairs), ∑' v, P W π σ v))
  simp_rw [heq]

/-- Absolute summability of an unweighted complete datum follows from
one unpinned marked mass and the ordinary pinned masses. The numerical
Gram radius in the majorant can be enlarged to include the split-loop
bounds, since the complete degree vector is fixed (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCompleteMajorant_summable_of_markedMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (hOrd : ∀ i, i ≠ root →
      Summable fun y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} =>
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
    (hMark : Summable fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        ‖K root (fun j => (y j).1) (fun j => (y j).2)‖)
    (T : ℝ) (hT : 0 ≤ T) :
    Summable (jetKernelOneStepCompleteMajorant a g.value K T (fun _ _ => 1)) := by
  let c := max cΓ (T ^ 2 / s)
  have hc : 0 < c := G.gram_pos.trans_le (le_max_left _ _)
  have hΓ : Real.sqrt (cΓ * s) ≤ Real.sqrt (c * s) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left _ _) G.scale_pos.le)
  let G' : JetKernelTreeShellControl g κ s c₁ c :=
    { G with
      gram_pos := hc
      left_bound := fun l => (G.left_bound l).trans
        (mul_le_mul_of_nonneg_right hΓ (pow_nonneg G.scale_pos.le _))
      right_bound := fun l => (G.right_bound l).trans
        (mul_le_mul_of_nonneg_right hΓ (pow_nonneg G.scale_pos.le _)) }
  have hT' : T ≤ Real.sqrt (c * s) := Real.le_sqrt_of_sq_le
    ((div_le_iff₀ G.scale_pos).mp (le_max_right cΓ (T ^ 2 / s)))
  have hB := sourceRGCompleteMajorant_summable_of_shellControl G' hs₁ a K root pivot hK hOrd hMark
  refine (hB.mul_left (s ^ 2)).of_nonneg_of_le ?_ ?_
  · intro v
    unfold jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    positivity
  · intro v
    let y : Fin n → ℤ × ℤ := fun i => (v (Fin.natAdd (q + q) i)).2
    let C := jetKernelOneStepCovariance g.value (fun i => v (Fin.castAdd n i))
    let A := ‖jetKernelOneStepInputProduct a K v‖
    have hA : 0 ≤ A := norm_nonneg _
    have hW : 0 ≤ jetKernelOneStepWickMajorant a C (Real.sqrt (c * s)) := by
      unfold jetKernelOneStepWickMajorant
      positivity
    have hmono : jetKernelOneStepWickMajorant a C T ≤
        jetKernelOneStepWickMajorant a C (Real.sqrt (c * s)) := by
      unfold jetKernelOneStepWickMajorant
      exact Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT hT' _) (norm_nonneg _)))
    have hweight : 1 ≤ s ^ 2 * sourceAnchoredAreaWeight κ s 0 y := by
      unfold sourceAnchoredAreaWeight jetPositionWeight
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ G.scale_pos.ne'), one_mul]
      exact Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))
    change 1 * A * jetKernelOneStepWickMajorant a C T ≤
      s ^ 2 * (sourceAnchoredAreaWeight κ s 0 y * A *
        jetKernelOneStepWickMajorant a C (Real.sqrt (c * s)))
    calc
      _ ≤ (s ^ 2 * sourceAnchoredAreaWeight κ s 0 y) * A *
          jetKernelOneStepWickMajorant a C (Real.sqrt (c * s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hweight hA) hmono (by
          unfold jetKernelOneStepWickMajorant
          positivity) (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hweight) hA)
      _ = _ := by ring

/-- The complete marked majorant applies to raw endpoints dominated
by a family with one absolutely positioned input and pinned
translation-invariant ordinary inputs. The proof compares the
unsigned endpoint products before any signed contraction is summed
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCompleteMajorant_summable_of_dominatedEndpoints
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (U K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hUK : ∀ i α x, ‖U i α x‖ ≤ ‖K i α x‖)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (hOrd : ∀ i, i ≠ root →
      Summable fun y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} =>
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
    (hMark : Summable fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        ‖K root (fun j => (y j).1) (fun j => (y j).2)‖)
    (T : ℝ) (hT : 0 ≤ T) :
    Summable (jetKernelOneStepCompleteMajorant a g.value U T (fun _ _ => 1)) := by
  refine (sourceRGCompleteMajorant_summable_of_markedMass G hs₁ a K root pivot hK hOrd hMark
    T hT).of_nonneg_of_le ?_ ?_
  · intro y
    unfold jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    positivity
  · intro y
    unfold jetKernelOneStepCompleteMajorant
    simp only [one_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold jetKernelOneStepWickMajorant; positivity)
    unfold jetKernelOneStepInputProduct
    rw [norm_prod, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hUK i _ _)

end TiltedIsing.Impl.RG
