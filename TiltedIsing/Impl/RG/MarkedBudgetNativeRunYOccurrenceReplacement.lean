-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityRawWickContraction
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore
import Mathlib.Tactic

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

private noncomputable def p8YWickOutsideCoefficient
    {s q n : ℕ} {R : ℝ}
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) : ℂ :=
  (Equiv.Perm.sign σ : ℂ) *
    (∏ j : Fin s, if j = i then 1 else
      sourceRGRawMaskedInput a mask K j (fun t => (v ((a.words j).get t)).1)
        (fun t => (v ((a.words j).get t)).2)) *
    (∏ k : Fin q, jetWickOutsideLine a i σ g v k) *
    (∏ j : Fin n, if a.owner (Fin.natAdd (q + q) j) = i then 1 else
      φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1 (v (Fin.natAdd (q + q) j)).2)

private theorem p8YWickOutsideCoefficient_congr
    {s q n : ℕ} {R : ℝ}
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v v' : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (h : ∀ j, a.owner j ≠ i → v j = v' j) :
    p8YWickOutsideCoefficient g a i mask K φ π σ v =
      p8YWickOutsideCoefficient g a i mask K φ π σ v' := by
  have hwords (j : Fin s) (hj : j ≠ i) (t : Fin (a.words j).length) :
      v ((a.words j).get t) = v' ((a.words j).get t) :=
    h _ (fun he => hj ((a.support j _ (List.get_mem _ t)).symm.trans he))
  have h₁ :
      (∏ j : Fin s, if j = i then 1 else
        sourceRGRawMaskedInput a mask K j (fun t => (v ((a.words j).get t)).1)
          (fun t => (v ((a.words j).get t)).2)) =
      ∏ j : Fin s, if j = i then 1 else
        sourceRGRawMaskedInput a mask K j (fun t => (v' ((a.words j).get t)).1)
          (fun t => (v' ((a.words j).get t)).2) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj]
    · simp only [ite_eq_right hj]
      congr 1
      · funext t
        exact congrArg Prod.fst (hwords j hj t)
      · funext t
        exact congrArg Prod.snd (hwords j hj t)
  have h₂ (k : Fin q) :
      jetWickOutsideLine a i σ g v k = jetWickOutsideLine a i σ g v' k := by
    unfold jetWickOutsideLine
    by_cases hb : a.blackVertex (σ k) = i <;> by_cases hw : a.whiteVertex k = i
    · simp [hb, hw]
    · simp [hb, hw]
    · simp [hb, hw]
    · simp only [ite_eq_right hb, ite_eq_right hw,
        h (jetWickMatchedBlack σ k) hb, h (jetWickMatchedWhite k) hw]
  have h₃ (j : Fin n) :
      (if a.owner (Fin.natAdd (q + q) j) = i then 1 else
        φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1 (v (Fin.natAdd (q + q) j)).2) =
      if a.owner (Fin.natAdd (q + q) j) = i then 1 else
        φ.jetValue (π j) (v' (Fin.natAdd (q + q) j)).1 (v' (Fin.natAdd (q + q) j)).2 := by
    split_ifs with hj
    · rfl
    · rw [h _ hj]
  unfold p8YWickOutsideCoefficient
  rw [h₁]
  simp only [h₂, h₃]

private noncomputable def p8YWickDatumCoefficient
    {s : ℕ} {R : ℝ} (f : Fin 2 → ℂ → ℂ) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ) : ℂ :=
  p8YWickOutsideCoefficient
    (jetKernelOneStepShellPairing (jetShellMultiplierJets f)) d.family i d.mask K φ π σ
    (jetWickOutsideConfiguration d.family i u.1)

private theorem p8YRawAssignedProduct_factor
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) :
    jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask (Function.update K i U)) v *
      ((Equiv.Perm.sign σ : ℂ) *
        ∏ k, jetWickRegionSplitLine hS hSR slices φ a i π σ v z k) *
      (∏ j : Fin n, φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
        (v (Fin.natAdd (q + q) j)).2) =
    p8YWickOutsideCoefficient
        (jetKernelOneStepShellPairing (jetShellMultiplierJets f)) a i mask K φ π σ v *
      (sourceRGRawMaskedInput a mask (Function.update K i U) i
        (fun t => (v ((a.words i).get t)).1) (fun t => (v ((a.words i).get t)).2) *
        ∏ t : Fin (a.words i).length,
          let j := (a.words i).get t
          (((jetWickRouteMarkedLeg a i π σ v z j).lowOn hS hSR slices φ (v j).1.1).jet
            (v j).1.2).value (jetShellSite (v j).2)) := by
  let d := jetWickRegionMarkedOccurrenceValue hS hSR slices φ a i π σ v z
  let ext (j : Fin n) := φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
    (v (Fin.natAdd (q + q) j)).2
  let o (j : Fin n) := if a.owner (Fin.natAdd (q + q) j) = i then 1 else ext j
  have hext : (∏ j, ext j) =
      (∏ j, d (Fin.natAdd (q + q) j)) * ∏ j, o j := by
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
  let A (j : Fin s) := sourceRGRawMaskedInput a mask (Function.update K i U) j
    (fun t => (v ((a.words j).get t)).1) (fun t => (v ((a.words j).get t)).2)
  have hinput : (∏ j, A j) = A i * ∏ j, (if j = i then 1 else A j) := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) A]
    congr 1
    have he : Finset.univ \ {i} = Finset.univ.filter (· ≠ i) := by ext; simp
    rw [he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj]
  unfold jetKernelOneStepInputProduct p8YWickOutsideCoefficient
  simp only [jetWickRegionSplitLine, Finset.prod_mul_distrib]
  change (∏ j, A j) * (_ * ((_ *
    (∏ b : Fin q, d (jetWickMatchedBlack σ b))) *
      (∏ k : Fin q, d (jetWickMatchedWhite k)))) * (∏ j, ext j) = _
  have hord :
      (∏ j, if j = i then 1 else A j) =
        ∏ j, if j = i then 1 else sourceRGRawMaskedInput a mask K j
          (fun t => (v ((a.words j).get t)).1) (fun t => (v ((a.words j).get t)).2) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj]
    · simp only [A, ite_eq_right hj, sourceRGRawMaskedInput, Function.update_of_ne hj]
  rw [hext, hinput, hord, ← hmarked, ← hwords]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem p8YRawAssignedRegionIntegrand_factor
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external) (π : Equiv.Perm (Fin d.external))
    (σ : Equiv.Perm (Fin d.pairs)) (u : JetWickOutsideSites d.family i σ)
    (w : Fin (d.degree i + 2) → JetLeg) (x : Fin (d.degree i + 2) → ℤ × ℤ) :
    let v := (jetWickDatumCoordinates d i σ).symm (u, w, x)
    sourceRGRawAssignedRegionIntegrand hS hSR slices d i K U φ π σ v.1 v.2 =
      p8YWickDatumCoefficient f d i K φ π σ u *
        (U (d.degree i + 2) w x *
          ∏ j, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue j (w j) (x j)) := by
  intro v
  let a := d.family
  let e := finCongr (d.length i)
  let v₀ := jetWickOutsideConfiguration a i u.1
  let z : Fin d.pairs → Fin 2 × (ℤ × ℤ) :=
    fun k => jetWickSite a i σ k (u.2 k)
  let rows (t : Fin (a.words i).length) :=
    jetWickRouteMarkedLeg a i π σ v₀ z ((a.words i).get t)
  have hv₂ : v.2 = u.2 := rfl
  have hcoord : jetWickMarkedCoordinates a i v.1 =
      (u.1, (fun j => w (e j)), fun j => x (e j)) := by
    change jetWickMarkedCoordinates d.family i
      ((jetWickMarkedCoordinates d.family i).symm
        (u.1, (fun j => w (e j)), fun j => x (e j))) = _
    exact (jetWickMarkedCoordinates d.family i).apply_symm_apply _
  have hv (j : Fin (a.words i).length) :
      v.1 ((a.words i).get j) = (w (e j), x (e j)) := by
    rw [← jetWickMarkedCoordinates_marked a i v.1 j, hcoord]
  have h0 : (jetWickMarkedCoordinates a i v₀).1 = u.1 :=
    congrArg Prod.fst ((jetWickMarkedCoordinates a i).apply_symm_apply _)
  have hout : ∀ j, a.owner j ≠ i → v.1 j = v₀ j :=
    jetWick_eq_at_outside_of_markedCoordinates a i v.1 v₀ (by rw [hcoord, h0])
  have hRawCast {m n : ℕ} (h : m = n) (wa : Fin n → JetLeg)
      (xa : Fin n → ℤ × ℤ) :
      U m (fun j => wa (Fin.cast h j)) (fun j => xa (Fin.cast h j)) = U n wa xa := by
    cases h
    rfl
  have hK : U (a.words i).length (fun j => w (e j)) (fun j => x (e j)) =
      U (d.degree i + 2) w x := by
    change U (a.words i).length (fun j => w (Fin.cast (d.length i) j))
      (fun j => x (Fin.cast (d.length i) j)) = _
    exact hRawCast (d.length i) w x
  let tests : JetLowFamily R (a.words i).length :=
    fun j α => (rows j).lowOn hS hSR slices φ α
  let mask (t : Fin (a.words i).length) (α : Fin 4) :=
    α.val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) t) = true
  have htest :
      (∏ j : Fin (a.words i).length,
        (tests.restrictLabels mask).jetValue j (w (e j)) (x (e j))) =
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
      exact integral_zero_measure _
  unfold sourceRGRawAssignedRegionIntegrand
  rw [hv₂]
  have hs (k : Fin d.pairs) :=
    jetWickRegionSiteRow_eq_splitLine (q := d.pairs) (n := d.external)
      hS hSR slices φ d.family i π σ v.1 k (fun j => u.2 j)
  simp_rw [hs]
  erw [p8YRawAssignedProduct_factor hS hSR slices φ d.family i d.mask K U π σ v.1 z]
  rw [p8YWickOutsideCoefficient_congr _ d.family i d.mask K φ π σ v.1 v₀ hout]
  change p8YWickDatumCoefficient f d i K φ π σ u * _ = _
  let fword (j : Fin (a.words i).length) := v.1 ((a.words i).get j)
  have hfword : fword = fun j => (w (e j), x (e j)) := funext hv
  have hp :
      (∏ j : Fin (a.words i).length,
        (((jetWickRouteMarkedLeg a i π σ v.1 z ((a.words i).get j)).lowOn
          hS hSR slices φ (fword j).1.1).jet (fword j).1.2).value
          (jetShellSite (fword j).2)) =
      ∏ j : Fin (a.words i).length,
        (((rows j).lowOn hS hSR slices φ (w (e j)).1).jet (w (e j)).2).value
          (jetShellSite (x (e j))) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hfword]
    erw [jetWickRouteMarkedLeg_congr_outside a i π σ v.1 v₀ z hout ((a.words i).get j)]
  have hm :
      sourceRGRawMaskedInput d.family d.mask (Function.update K i U) i
        (fun t => (fword t).1) (fun t => (fword t).2) =
      if d.mask i (fun t => w (e t)) then
        U (a.words i).length (fun t => w (e t)) (fun t => x (e t)) else 0 := by
    rw [hfword]
    simp only [sourceRGRawMaskedInput, Function.update_self]
    rfl
  have hmask := d.mask_mul_jetProduct i tests (fun j => w (e j))
    (fun j => x (e j))
    (U (a.words i).length (fun j => w (e j)) (fun j => x (e j)))
  erw [hp, hm, mul_assoc, hmask, hK, htest]
  simp only [p8YWickDatumCoefficient, p8YWickOutsideCoefficient, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem p8YRawAssignedRegionIntegrand_tsum_eq_of_absoluteMass
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external) (π : Equiv.Perm (Fin d.external))
    (σ : Equiv.Perm (Fin d.pairs)) :
    let A := (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k)
    let F (v : A) :=
      sourceRGRawAssignedRegionIntegrand hS hSR slices d i K U φ π σ v.1 v.2
    Summable (fun v => ‖F v‖) →
    (∑' v, F v) =
      ∑' u, p8YWickDatumCoefficient f d i K φ π σ u *
        ∑ α : Fin (d.degree i + 2) → JetLeg, ∑' x,
          U (d.degree i + 2) α x *
            ∏ l, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue l (α l) (x l) := by
  intro A F hF
  let e := jetWickDatumCoordinates d i σ
  let h := (hF.comp_injective e.symm.injective).of_norm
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
  exact p8YRawAssignedRegionIntegrand_factor hS hSR slices d i K U φ π σ u α x

/-- A selected source child may be changed inside a split Wick occurrence
family whenever its full adapted test pairings agree. This statement allows
zero external legs; the field degree at the marked child remains positive. -/
theorem sourceRGRawAssignedRegionIntegrand_tsum_eq_of_fullAdaptedPairing
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (U V : SourceRGRawKernel)
    (φ : JetLowFamily R d.external) (π : Equiv.Perm (Fin d.external))
    (σ : Equiv.Perm (Fin d.pairs))
    (hTest : ∀ u : JetWickOutsideSites d.family i σ,
      (∑ α : Fin (d.degree i + 2) → JetLeg, ∑' x,
        U (d.degree i + 2) α x *
          ∏ l, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue l (α l) (x l)) =
      ∑ α : Fin (d.degree i + 2) → JetLeg, ∑' x,
        V (d.degree i + 2) α x *
          ∏ l, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue l (α l) (x l)) :
    let Sites := (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k)
    let F (W : SourceRGRawKernel) (v : Sites) :=
      sourceRGRawAssignedRegionIntegrand hS hSR slices d i K W φ π σ v.1 v.2
    Summable (fun v => ‖F U v‖) → Summable (fun v => ‖F V v‖) →
      (∑' v, F U v) = ∑' v, F V v := by
  intro Sites F hU hV
  rw [p8YRawAssignedRegionIntegrand_tsum_eq_of_absoluteMass hS hSR slices d i K U φ π σ hU,
    p8YRawAssignedRegionIntegrand_tsum_eq_of_absoluteMass hS hSR slices d i K V φ π σ hV]
  apply tsum_congr
  intro u
  exact congrArg (p8YWickDatumCoefficient f d i K φ π σ u * ·) (hTest u)

/-- The signed split integrand on a complete occurrence family. The external
block is allowed to be empty. -/
@[expose] noncomputable def sourceRGRawOccurrenceRegionIntegrand
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R n) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : (k : Fin q) → jetWickSiteIndex a i σ k) : ℂ :=
  jetKernelOneStepInputProduct a
      (sourceRGRawMaskedInput a mask (Function.update K i U)) v *
    ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickRegionSiteRow hS hSR slices φ a i π σ v k (z k)) *
      ∏ j : Fin n, φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
        (v (Fin.natAdd (q + q) j)).2

private noncomputable def occurrenceCoordinates
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (σ : Equiv.Perm (Fin q)) :
    ((Fin (q + q + n) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin q) → jetWickSiteIndex a i σ k)) ≃
    (JetWickOutsideSites a i σ ×
      ((Fin (a.words i).length → JetLeg) × (Fin (a.words i).length → ℤ × ℤ))) :=
  (Equiv.prodCongr (jetWickMarkedCoordinates a i) (Equiv.refl _)).trans
    { toFun := fun u => ((u.1.1, u.2), u.1.2)
      invFun := fun u => ((u.1.1, u.2), u.1.2)
      left_inv := by intro u; rfl
      right_inv := by intro u; rfl }

/-- The test on the selected word keeps the original occurrence order. -/
@[expose] noncomputable def sourceRGOccurrenceRegionTest
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (u : JetWickOutsideSites a i σ) : JetLowFamily R (a.words i).length :=
  fun t α => (jetWickRouteMarkedLeg a i π σ (jetWickOutsideConfiguration a i u.1)
    (fun k => jetWickSite a i σ k (u.2 k)) ((a.words i).get t)).lowOn hS hSR slices φ α

private noncomputable def occurrenceCoefficient
    {s q n : ℕ} {R : ℝ}
    (f : Fin 2 → ℂ → ℂ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (u : JetWickOutsideSites a i σ) : ℂ :=
  p8YWickOutsideCoefficient
    (jetKernelOneStepShellPairing (jetShellMultiplierJets f)) a i mask K φ π σ
    (jetWickOutsideConfiguration a i u.1)

private theorem occurrenceIntegrand_factor
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R n) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (u : JetWickOutsideSites a i σ)
    (w : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ) :
    let v := (occurrenceCoordinates a i σ).symm (u, w, x)
    sourceRGRawOccurrenceRegionIntegrand hS hSR slices a i mask K U φ π σ v.1 v.2 =
      occurrenceCoefficient f a i mask K φ π σ u *
        ((if mask i w then U (a.words i).length w x else 0) *
          ∏ t, (sourceRGOccurrenceRegionTest hS hSR slices a i φ π σ u).jetValue t (w t) (x t)) := by
  intro v
  let v₀ := jetWickOutsideConfiguration a i u.1
  let z : Fin q → Fin 2 × (ℤ × ℤ) := fun k => jetWickSite a i σ k (u.2 k)
  have hv₂ : v.2 = u.2 := rfl
  have hcoord : jetWickMarkedCoordinates a i v.1 = (u.1, w, x) :=
    (jetWickMarkedCoordinates a i).apply_symm_apply _
  have hv (t : Fin (a.words i).length) : v.1 ((a.words i).get t) = (w t, x t) := by
    rw [← jetWickMarkedCoordinates_marked a i v.1 t, hcoord]
  have h0 : (jetWickMarkedCoordinates a i v₀).1 = u.1 :=
    congrArg Prod.fst ((jetWickMarkedCoordinates a i).apply_symm_apply _)
  have hout : ∀ t, a.owner t ≠ i → v.1 t = v₀ t :=
    jetWick_eq_at_outside_of_markedCoordinates a i v.1 v₀ (by rw [hcoord, h0])
  unfold sourceRGRawOccurrenceRegionIntegrand
  rw [hv₂]
  have hs (k : Fin q) :=
    jetWickRegionSiteRow_eq_splitLine (q := q) (n := n)
      hS hSR slices φ a i π σ v.1 k (fun j => u.2 j)
  simp_rw [hs]
  erw [p8YRawAssignedProduct_factor hS hSR slices φ a i mask K U π σ v.1 z]
  rw [p8YWickOutsideCoefficient_congr _ a i mask K φ π σ v.1 v₀ hout]
  have hm : sourceRGRawMaskedInput a mask (Function.update K i U) i
      (fun t => (v.1 ((a.words i).get t)).1) (fun t => (v.1 ((a.words i).get t)).2) =
      if mask i w then U (a.words i).length w x else 0 := by
    simp only [hv, sourceRGRawMaskedInput, Function.update_self]
  have ht (t : Fin (a.words i).length) :=
    jetWickRouteMarkedLeg_congr_outside a i π σ v.1 v₀ z hout ((a.words i).get t)
  have hp :
      (∏ t : Fin (a.words i).length,
        (((jetWickRouteMarkedLeg a i π σ v.1 z ((a.words i).get t)).lowOn
          hS hSR slices φ (v.1 ((a.words i).get t)).1.1).jet
          (v.1 ((a.words i).get t)).1.2).value
          (jetShellSite (v.1 ((a.words i).get t)).2)) =
      ∏ t, (sourceRGOccurrenceRegionTest hS hSR slices a i φ π σ u).jetValue t (w t) (x t) := by
    apply Finset.prod_congr rfl
    intro t _
    rw [ht t, hv t]
    rfl
  erw [hm, hp]
  rfl

private theorem occurrenceIntegrand_tsum
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R n) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q)) :
    let A := (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin q) → jetWickSiteIndex a i σ k)
    let F (v : A) := sourceRGRawOccurrenceRegionIntegrand hS hSR slices a i mask K U φ π σ v.1 v.2
    Summable (fun v => ‖F v‖) →
    (∑' v, F v) = ∑' u, occurrenceCoefficient f a i mask K φ π σ u *
      ∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then U (a.words i).length w x else 0) *
          ∏ t, (sourceRGOccurrenceRegionTest hS hSR slices a i φ π σ u).jetValue t (w t) (x t) := by
  intro A F hF
  let e := occurrenceCoordinates a i σ
  let h := (hF.comp_injective e.symm.injective).of_norm
  rw [← e.symm.tsum_eq F, h.tsum_prod]
  apply tsum_congr
  intro u
  rw [(h.prod_factor u).tsum_prod, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  exact occurrenceIntegrand_factor hS hSR slices a i mask K U φ π σ u w x

/-- A tested replacement preserves the split occurrence sum, including
vacuum families. The norm sums justify the two regroupings. -/
theorem sourceRGRawOccurrenceRegionIntegrand_tsum_eq_of_tested
    {s q n : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U V : SourceRGRawKernel)
    (φ : JetLowFamily R n) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (hTest : ∀ u : JetWickOutsideSites a i σ,
      let ψ := sourceRGOccurrenceRegionTest hS hSR slices a i φ π σ u
      (∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then U (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t)) =
      ∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then V (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t)) :
    let Sites := (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin q) → jetWickSiteIndex a i σ k)
    let F (W : SourceRGRawKernel) (v : Sites) :=
      sourceRGRawOccurrenceRegionIntegrand hS hSR slices a i mask K W φ π σ v.1 v.2
    Summable (fun v => ‖F U v‖) → Summable (fun v => ‖F V v‖) →
      (∑' v, F U v) = ∑' v, F V v := by
  intro Sites F hU hV
  rw [occurrenceIntegrand_tsum hS hSR slices a i mask K U φ π σ hU,
    occurrenceIntegrand_tsum hS hSR slices a i mask K V φ π σ hV]
  apply tsum_congr
  intro u
  exact congrArg (occurrenceCoefficient f a i mask K φ π σ u * ·) (hTest u)

end TiltedIsing.Impl.RG

end
