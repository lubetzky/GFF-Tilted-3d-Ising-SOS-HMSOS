-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityOrdinaryWickTest
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickProjection
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourcePinnedTest
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory

private noncomputable def sourceRGRawWickOutsideCoefficient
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

private theorem sourceRGRawWickOutsideCoefficient_congr_outside
    {s q n : ℕ} {R : ℝ}
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (φ : JetLowFamily R n)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v v' : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (h : ∀ j, a.owner j ≠ i → v j = v' j) :
    sourceRGRawWickOutsideCoefficient g a i mask K φ π σ v =
      sourceRGRawWickOutsideCoefficient g a i mask K φ π σ v' := by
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
  unfold sourceRGRawWickOutsideCoefficient
  rw [h₁]
  simp only [h₂, h₃]

private noncomputable def sourceRGRawWickDatumCoefficient
    {s : ℕ} {R : ℝ} (f : Fin 2 → ℂ → ℂ) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ) : ℂ :=
  sourceRGRawWickOutsideCoefficient (jetKernelOneStepShellPairing (jetShellMultiplierJets f)) d.family i
    d.mask K φ π σ (jetWickOutsideConfiguration d.family i u.1)

/-- Factor the split Wick product at the marked raw kernel.
The other slots retain their fixed raw coefficients. -/
private theorem rawAssignedProduct_factor
    {s q n : ℕ} {R : ℝ} {S : Set ℂ}
    {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (φ : JetLowFamily R n)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) (i : Fin s)
    (mask : (j : Fin s) → (Fin (a.words j).length → JetLeg) → Prop)
    (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (z : Fin q → Fin 2 × (ℤ × ℤ)) :
    jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask (Function.update K i U)) v *
      ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickRegionSplitLine hS hSR slices φ a i π σ v z k) *
        (∏ j : Fin n, φ.jetValue (π j) (v (Fin.natAdd (q + q) j)).1
          (v (Fin.natAdd (q + q) j)).2) =
      sourceRGRawWickOutsideCoefficient (jetKernelOneStepShellPairing (jetShellMultiplierJets f))
        a i mask K φ π σ v *
      (sourceRGRawMaskedInput a mask (Function.update K i U) i (fun t => (v ((a.words i).get t)).1)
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
  unfold jetKernelOneStepInputProduct sourceRGRawWickOutsideCoefficient
  simp only [jetWickRegionSplitLine, Finset.prod_mul_distrib]
  change (∏ j, A j) * (_ * ((_ *
    (∏ b : Fin q, d (jetWickMatchedBlack σ b))) * (∏ k : Fin q, d (jetWickMatchedWhite k)))) *
    (∏ j, ext j) = _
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

/-- The split Wick integrand for a raw assignment of all the slots.
The selected slot is supplied separately for the Fubini comparison. -/
@[expose] noncomputable def sourceRGRawAssignedRegionIntegrand
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ))
    (z : (k : Fin d.pairs) → jetWickSiteIndex d.family i σ k) : ℂ :=
  jetKernelOneStepInputProduct d.family
      (sourceRGRawMaskedInput d.family d.mask (Function.update K i U)) v *
    ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickRegionSiteRow hS hSR slices φ d.family i π σ v k (z k)) *
      ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
        (v (Fin.natAdd (d.pairs + d.pairs) j)).2

private theorem raw_assigned_value_cast_word (U : SourceRGRawKernel)
    {m n : ℕ} (h : m = n) (w : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    U m (fun j => w (Fin.cast h j)) (fun j => x (Fin.cast h j)) = U n w x := by
  subst m
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Complete marked factorization in the exact Fubini coordinates. -/
private theorem sourceRGRawAssignedRegionIntegrand_factor
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R) (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ)
    (w : Fin (d.degree i + 2) → JetLeg) (x : Fin (d.degree i + 2) → ℤ × ℤ) :
    let v := (jetWickDatumCoordinates d i σ).symm (u, w, x)
    sourceRGRawAssignedRegionIntegrand hS hSR slices d i K U φ π σ v.1 v.2 =
      sourceRGRawWickDatumCoefficient f d i K φ π σ u *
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
      U (d.degree i + 2) w x := raw_assigned_value_cast_word U (d.length i) w x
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
  unfold sourceRGRawAssignedRegionIntegrand
  rw [hv₂]
  have hs (k : Fin d.pairs) := jetWickRegionSiteRow_eq_splitLine hS hSR slices φ d.family i π σ v.1 k u.2
  simp_rw [hs]
  erw [rawAssignedProduct_factor hS hSR slices φ d.family i d.mask K U π σ v.1 z]
  rw [sourceRGRawWickOutsideCoefficient_congr_outside _ d.family i d.mask K φ π σ v.1 v₀ hout]
  change sourceRGRawWickDatumCoefficient f d i K φ π σ u * _ = _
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
      sourceRGRawMaskedInput d.family d.mask (Function.update K i U) i (fun t => (fword t).1)
        (fun t => (fword t).2) =
      if d.mask i (fun t => w (e t)) then U (a.words i).length
        (fun t => w (e t)) (fun t => x (e t)) else 0 := by
    rw [hfword]
    simp only [sourceRGRawMaskedInput, Function.update_self]
    rfl
  have hmask := d.mask_mul_jetProduct i tests (fun j => w (e j))
    (fun j => x (e j)) (U (a.words i).length (fun j => w (e j)) (fun j => x (e j)))
  erw [hp, hm, mul_assoc, hmask, hK, htest]
  simp only [sourceRGRawWickDatumCoefficient, sourceRGRawWickOutsideCoefficient, mul_assoc]
/-- Absolute summability in the joint marked coordinates preserves the
signed Wick coefficient when the marked positions are summed first. -/
private theorem sourceRGRawAssignedRegionIntegrand_tsum_eq_of_absoluteMass
    {s : ℕ} {R : ℝ} {S : Set ℂ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact S) (hSR : ∀ q ∈ S, ‖q‖ ≤ R)
    (slices : JetShellRegionSlices R S f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → SourceRGRawKernel) (U : SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs)) :
    let A := (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k)
    let F (v : A) := sourceRGRawAssignedRegionIntegrand hS hSR slices d i K U φ π σ v.1 v.2
    Summable (fun v => ‖F v‖) →
    (∑' v, F v) =
      ∑' u, sourceRGRawWickDatumCoefficient f d i K φ π σ u *
        ∑ α : Fin (d.degree i + 2) → JetLeg, ∑' x,
          U (d.degree i + 2) α x *
            ∏ l, (jetWickRegionDatumSlice hS hSR slices d i φ π σ u).jetValue l (α l) (x l) := by
  intro A F hF
  let e := jetWickDatumCoordinates d i σ
  let C := sourceRGRawWickDatumCoefficient f d i K φ π σ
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
  exact sourceRGRawAssignedRegionIntegrand_factor hS hSR slices d i K U φ π σ u α x

/-- In a connected split matching, changing an ordinary slot by adapted
action leaves the signed sum fixed, including when another slot carries
the source-relative raw child. -/
theorem sourceRGRawAssignedRegionIntegrand_tsum_eq_of_ordinaryAction
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (hAct : (sourceRGActionSetoid D j).r K L) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact (jetAdaptedLowRegion D j)) (hSR : ∀ q ∈ jetAdaptedLowRegion D j, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R (jetAdaptedLowRegion D j) f)
    (d : JetKernelOneStepColorDatum s) (i : Fin s) (A : Fin s → SourceRGRawKernel)
    (φ : JetLowFamily R d.external)
    (root : Fin s) (hroot : root ≠ i)
    (hSupport : ∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤) :
    let Sites := (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k)
    let F (V : SourceRGRawKernel) (v : Sites) :=
      sourceRGRawAssignedRegionIntegrand hS hSR B d i A V φ π σ v.1 v.2
    Summable (fun v => ‖F K.value v‖) → Summable (fun v => ‖F L.value v‖) →
      (∑' v, F K.value v) = ∑' v, F L.value v := by
  intro Sites F hMassK hMassL
  rw [sourceRGRawAssignedRegionIntegrand_tsum_eq_of_absoluteMass hS hSR B d i A K.value φ π σ hMassK,
    sourceRGRawAssignedRegionIntegrand_tsum_eq_of_absoluteMass hS hSR B d i A L.value φ π σ hMassL]
  apply tsum_congr
  intro u
  exact congrArg (sourceRGRawWickDatumCoefficient f d i A φ π σ u * ·)
    (jetWickRegionDatumSlice_fullPairing_eq_of_ordinaryAction D j hAct hκ hρ hK hL
      hS hSR B d i φ root hroot hSupport π σ hconn u)

end TiltedIsing.Impl.RG
