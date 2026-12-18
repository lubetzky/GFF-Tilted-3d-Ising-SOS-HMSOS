-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedFubini
public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedRows
import Mathlib.Tactic

/-! # The marked low-family sum for a complete connected matching -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Outside configuration of a matched input, including full jets on
every other vertex. -/
abbrev JetWickOutside {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (i : Fin s) :=
  (j : {j : Fin s // j ≠ i}) → Fin (a.words j.val).length → JetLeg × (ℤ × ℤ)

/-- Complete outside configuration and the independently summed
intermediate sites and flavors. -/
abbrev JetWickOutsideSites {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (i : Fin s) (σ : Equiv.Perm (Fin q)) :=
  JetWickOutside a i × ((k : Fin q) → jetWickSiteIndex a i σ k)

/-- Freeze the outside coordinates. The slot tests never inspect the
values used to fill the marked word in this configuration. -/
@[expose] noncomputable def jetWickOutsideConfiguration {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (i : Fin s) (u : JetWickOutside a i) :
    Fin N → JetLeg × (ℤ × ℤ) :=
  (jetWickMarkedCoordinates a i).symm (u, (fun _ => (0, JetMultiIndex.zero)), fun _ => 0)

/-- The outside datum determines one genuine full low family on the
marked input's exact kernel degree. -/
@[expose] noncomputable def jetWickDatumSlice
    {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (slices : JetShellSlicesAt R f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ) : JetLowFamily R (d.degree i + 2) :=
  fun j => jetWickMarkedTest slices φ d i
    (fun t => jetWickRouteMarkedLeg d.family i π σ (jetWickOutsideConfiguration d.family i u.1)
      (fun k => jetWickSite d.family i σ k (u.2 k)) ((d.family.words i).get t))
    (Fin.cast (d.length i).symm j)

set_option backward.isDefEq.respectTransparency false in
/-- The matching supplies a summable occurrence of the marked slice. -/
theorem jetWickDatumSlice_exists_anchor
    {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (slices : JetShellSlicesAt R f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (φ : JetLowFamily R d.external)
    (hφ : ∃ j : Fin d.external, ∀ l, Summable (fun x => ‖φ.jetValue j l x‖))
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (u : JetWickOutsideSites d.family i σ) :
    ∃ j : Fin (d.degree i + 2), ∀ l,
      Summable (fun x => ‖(jetWickDatumSlice slices d i φ π σ u).jetValue j l x‖) := by
  let v := jetWickOutsideConfiguration d.family i u.1
  let z := fun k => jetWickSite d.family i σ k (u.2 k)
  obtain ⟨t, ht⟩ := jetWickRouteMarkedLeg_exists_anchor d.family i π σ v z φ hφ hconn
  refine ⟨Fin.cast (d.length i) t, fun l => ?_⟩
  have h := jetWickMarkedTest_summable slices φ d i
    (fun t => jetWickRouteMarkedLeg d.family i π σ v z ((d.family.words i).get t)) t ht l
  have hc : Fin.cast (d.length i).symm (Fin.cast (d.length i) t) = t := by simp
  change Summable (fun x => ‖(jetWickMarkedTest slices φ d i
    (fun t => jetWickRouteMarkedLeg d.family i π σ v z ((d.family.words i).get t))).jetValue
      (Fin.cast (d.length i).symm (Fin.cast (d.length i) t)) l x‖)
  rw [hc]
  exact h

/-- Reindex the complete occurrence and split-site tuple into the
outside datum and the marked labels and sites at their exact degree. -/
@[expose] noncomputable def jetWickDatumCoordinates {s : ℕ}
    (d : JetKernelOneStepColorDatum s) (i : Fin s) (σ : Equiv.Perm (Fin d.pairs)) :
    ((Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k)) ≃
    (JetWickOutsideSites d.family i σ ×
      ((Fin (d.degree i + 2) → JetLeg) × (Fin (d.degree i + 2) → ℤ × ℤ))) :=
  let e := jetWickMarkedCoordinates (L := JetLeg) (X := ℤ × ℤ) d.family i
  let castWord (X : Type) := Equiv.piCongrLeft (fun _ : Fin (d.degree i + 2) => X)
    (finCongr (d.length i))
  (Equiv.prodCongr e (Equiv.refl _)).trans
    { toFun := fun u => ((u.1.1, u.2), (castWord JetLeg u.1.2.1, castWord (ℤ × ℤ) u.1.2.2))
      invFun := fun u => ((u.1.1, ((castWord JetLeg).symm u.2.1,
        (castWord (ℤ × ℤ)).symm u.2.2)), u.1.2)
      left_inv := by intro u; simp
      right_inv := by intro u; simp }

/-- The complete marked integrand retains the Wick permutation sign,
the product of actual masked inputs, and all external factors. -/
@[expose] noncomputable def jetWickDatumIntegrand {p : Fin 2 → ℝ × ℝ}
    {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (slices : JetShellSlicesAt R f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ))
    (z : (k : Fin d.pairs) → jetWickSiteIndex d.family i σ k) : ℂ :=
  jetKernelOneStepInputProduct d.family (jetKernelOneStepMaskedInput d.family d.mask K) v *
    ((Equiv.Perm.sign σ : ℂ) * ∏ k, jetWickSiteRow slices φ d.family i π σ v k (z k)) *
      ∏ j : Fin d.external, φ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
        (v (Fin.natAdd (d.pairs + d.pairs) j)).2

/-- The coefficient after the outside configuration is frozen. -/
@[expose] noncomputable def jetWickDatumCoefficient {p : Fin 2 → ℝ × ℝ}
    {s : ℕ} {R : ℝ} (f : Fin 2 → ℂ → ℂ) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ) : ℂ :=
  jetWickMarkedCoefficient (jetKernelOneStepShellPairing (jetShellMultiplierJets f)) d.family i
    d.mask K φ π σ (jetWickOutsideConfiguration d.family i u.1)

private theorem value_cast_word {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {m n : ℕ} (h : m = n) (w : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    K.value m (fun j => w (Fin.cast h j)) (fun j => x (Fin.cast h j)) = K.value n w x := by
  subst m
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Complete marked factorization in the exact Fubini coordinates. -/
theorem jetWickDatumIntegrand_factor
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (slices : JetShellSlicesAt R f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (u : JetWickOutsideSites d.family i σ)
    (w : Fin (d.degree i + 2) → JetLeg) (x : Fin (d.degree i + 2) → ℤ × ℤ) :
    let v := (jetWickDatumCoordinates d i σ).symm (u, w, x)
    jetWickDatumIntegrand slices d i K φ π σ v.1 v.2 =
      jetWickDatumCoefficient f d i K φ π σ u *
        ((K i).value (d.degree i + 2) w x *
          ∏ j, (jetWickDatumSlice slices d i φ π σ u).jetValue j (w j) (x j)) := by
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
  have htest :
      (∏ j : Fin (a.words i).length, (jetWickMarkedTest slices φ d i rows).jetValue
        j (w (e j)) (x (e j))) =
      ∏ j, (jetWickDatumSlice slices d i φ π σ u).jetValue j (w j) (x j) := by
    rw [← Equiv.prod_comp e]
    apply Finset.prod_congr rfl
    intro j _
    simp only [e, jetWickDatumSlice, finCongr_apply, JetLowFamily.jetValue,
      Fin.cast_cast, Fin.cast_eq_self]
    rfl
  unfold jetWickDatumIntegrand
  rw [hv₂]
  have hs (k : Fin d.pairs) := jetWickSiteRow_eq_splitLine slices φ d.family i π σ v.1 k u.2
  simp_rw [hs]
  erw [jetWick_marked_product_factor slices φ d.family i d.mask K π σ v.1 z]
  rw [jetWickMarkedCoefficient_congr_outside _ d.family i d.mask K φ π σ v.1 v₀ hout]
  change jetWickDatumCoefficient f d i K φ π σ u * _ = _
  let fword (j : Fin (a.words i).length) := v.1 ((a.words i).get j)
  have hfword : fword = fun j => (w (e j), x (e j)) := funext hv
  have hp : (∏ j : Fin (a.words i).length,
        (((jetWickRouteMarkedLeg a i π σ v.1 z ((a.words i).get j)).low
          slices φ (fword j).1.1).jet (fword j).1.2).value (jetShellSite (fword j).2)) =
      ∏ j : Fin (a.words i).length,
        (((rows j).low slices φ (w (e j)).1).jet (w (e j)).2).value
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
  erw [hp, hm, mul_assoc, jetWickMarkedTest_mul_product slices φ d i rows, hK, htest]
  simp only [jetWickDatumCoefficient, jetWickMarkedCoefficient, mul_assoc]

/-- Signed marked Fubini: the complete joint split sum is the
factorial times the sum of genuine marked low forms. -/
theorem jetWickDatumIntegrand_tsum_eq_lowForm
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (slices : JetShellSlicesAt R f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (h : Summable (fun v : (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k) =>
      ‖jetWickDatumIntegrand slices d i K φ π σ v.1 v.2‖)) :
    (∑' v : (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k),
      jetWickDatumIntegrand slices d i K φ π σ v.1 v.2) =
      (Nat.factorial (d.degree i + 2) : ℂ) *
        ∑' u, jetWickDatumCoefficient f d i K φ π σ u *
          (K i).lowForm (d.degree i) (jetWickDatumSlice slices d i φ π σ u) :=
  jetWick_marked_coordinates_fubini (K i) (d.degree i) (jetWickDatumCoordinates d i σ)
    (jetWickDatumCoefficient f d i K φ π σ) (jetWickDatumSlice slices d i φ π σ)
    (fun v => jetWickDatumIntegrand slices d i K φ π σ v.1 v.2)
    (jetWickDatumIntegrand_factor slices d i K φ π σ) h

/-- Summability of the marked low forms in the outside index. -/
theorem jetWickDatumIntegrand_summable_lowForm
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (slices : JetShellSlicesAt R f) (d : JetKernelOneStepColorDatum s)
    (i : Fin s) (K : Fin s → JetKernel p) (φ : JetLowFamily R d.external)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (h : Summable (fun v : (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) ×
      ((k : Fin d.pairs) → jetWickSiteIndex d.family i σ k) =>
      ‖jetWickDatumIntegrand slices d i K φ π σ v.1 v.2‖)) :
    Summable (fun u => ‖jetWickDatumCoefficient f d i K φ π σ u *
      (K i).lowForm (d.degree i) (jetWickDatumSlice slices d i φ π σ u)‖) :=
  jetWick_marked_coordinates_summable_lowForm (K i) (d.degree i) (jetWickDatumCoordinates d i σ)
    (jetWickDatumCoefficient f d i K φ π σ) (jetWickDatumSlice slices d i φ π σ)
    (fun v => jetWickDatumIntegrand slices d i K φ π σ v.1 v.2)
    (jetWickDatumIntegrand_factor slices d i K φ π σ) h

end TiltedIsing.Impl.RG
