-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConnectedWick
import Mathlib.Tactic

/-! # Polarized connected coefficients on a general carrier -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The connected coefficient with independently labelled source and interaction
vertices. The exponential interaction convention gives one factor of `1 / r!`
for the `r` copies of the unit-coupling interaction. -/
@[expose] noncomputable def referenceLatticeCarrierPolarizedCoefficient
    (C : ReferenceLatticeCarrierDatum) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) : ℂ :=
  let K := referenceLatticeCarrierFullKernel C
  let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero C)
  let X : Fin m ⊕ₗ Fin r → _ := Sum.elim (fun i => referenceLatticeCarrierSourceInsertion C (J i))
    (fun _ : Fin r => referenceLatticeCarrierInteraction C 1 vHat)
  (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
    (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod)).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r)))

/-- Actual source terms and interaction momenta are selected independently in the
full polarized logarithmic coefficient. The weight of each choice is the product
of the original vertex coefficients. -/
theorem referenceLatticeCarrierPolarizedCoefficient_eq_sum
    (C : ReferenceLatticeCarrierDatum) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let K := referenceLatticeCarrierFullKernel C
    let E := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero C)
    let A : (i : Fin m ⊕ₗ Fin r) → Type := fun i =>
      match i with
      | .inl j => {a // a ∈ J j}
      | .inr _ => {p // p ∈ referenceLatticeCarrierDifferenceSet C}
    letI : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
      match i with
      | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
      | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceLatticeCarrierDifferenceSet C})
    let X (i : Fin m ⊕ₗ Fin r) : A i → _ :=
      match i with
      | .inl _ => fun a => referenceLatticeCarrierDensityFourier C a.val.chirality a.val.momentum
      | .inr _ => fun p => referenceLatticeCarrierDensityFourier C true p.val *
          referenceLatticeCarrierDensityFourier C false (-p.val)
    let c (i : Fin m ⊕ₗ Fin r) : A i → ℂ :=
      match i with
      | .inl _ => fun a => a.val.coefficient
      | .inr _ => fun p => C.volume * vHat p.val
    referenceLatticeCarrierPolarizedCoefficient C vHat J r =
      (r.factorial : ℂ)⁻¹ * ∑ a : (i : Fin m ⊕ₗ Fin r) → A i,
        (∏ i, c i (a i)) *
          (firstSourceExternalLogMomentPolynomial
            (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map
              (fun i => X i (a i))).prod)).coeff
                (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) := by
  intro K E A X c
  letI : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
    match i with
    | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
    | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceLatticeCarrierDifferenceSet C})
  unfold referenceLatticeCarrierPolarizedCoefficient
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  let Y : Fin m ⊕ₗ Fin r → _ :=
    Sum.elim (fun i => referenceLatticeCarrierSourceInsertion C (J i))
      (fun _ : Fin r => referenceLatticeCarrierInteraction C 1 vHat)
  change (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
    (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map Y).prod)).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))) = _
  rw [referenceDensityLog_apply E hE Y]
  simp_rw [referenceDensityLog_apply E hE]
  congr 1
  let M := firstSourceCumulantMultilinear (V := Fin m ⊕ₗ Fin r) E
  trans M (fun i => ∑ a : A i, c i a • X i a)
  · apply congrArg M
    funext i
    change Fin m ⊕ Fin r at i
    cases i with
    | inl j =>
      change referenceLatticeCarrierSourceInsertion C (J j) =
        ∑ a : {a // a ∈ J j}, a.val.coefficient •
          referenceLatticeCarrierDensityFourier C a.val.chirality a.val.momentum
      rw [referenceLatticeCarrierSourceInsertion, Finset.univ_eq_attach]
      exact (Finset.sum_attach (J j)
        (fun a => a.coefficient •
          referenceLatticeCarrierDensityFourier C a.chirality a.momentum)).symm
    | inr j =>
      change referenceLatticeCarrierInteraction C 1 vHat =
        ∑ p : {p // p ∈ referenceLatticeCarrierDifferenceSet C},
          (C.volume * vHat p.val) •
            (referenceLatticeCarrierDensityFourier C true p.val *
              referenceLatticeCarrierDensityFourier C false (-p.val))
      simp only [referenceLatticeCarrierInteraction, one_mul, Finset.univ_eq_attach]
      exact (Finset.sum_attach (referenceLatticeCarrierDifferenceSet C)
        (fun p => (C.volume * vHat p) •
          (referenceLatticeCarrierDensityFourier C true p *
            referenceLatticeCarrierDensityFourier C false (-p)))).symm
  · rw [M.map_sum]
    exact Finset.sum_congr rfl fun a _ => M.map_smul_univ _ _

/-- Regroup every summand of the full mixed polarized coefficient. The
potential and source weights are unchanged by the cycle partition. -/
theorem referenceLatticeCarrierPolarizedCoefficient_eq_grouped
    (C : ReferenceLatticeCarrierDatum) (vHat : (ℤ × ℤ) → ℂ)
    {m : ℕ} (hm : 0 < m) (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let A : (i : Fin m ⊕ₗ Fin r) → Type := fun i =>
      match i with
      | .inl j => {a // a ∈ J j}
      | .inr _ => {p // p ∈ referenceLatticeCarrierDifferenceSet C}
    letI : (i : Fin m ⊕ₗ Fin r) → Fintype (A i) := fun i =>
      match i with
      | .inl j => inferInstanceAs (Fintype {a // a ∈ J j})
      | .inr _ => inferInstanceAs (Fintype {p // p ∈ referenceLatticeCarrierDifferenceSet C})
    let c (i : Fin m ⊕ₗ Fin r) : A i → ℂ :=
      match i with
      | .inl _ => fun a => a.val.coefficient
      | .inr _ => fun p => C.volume * vHat p.val
    let degree : (Fin m ⊕ₗ Fin r) → ℕ := fun i =>
      match i with
      | .inl _ => 1
      | .inr _ => 2
    let χ (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) : Fin (degree i) → Bool :=
      match i with
      | .inl j => fun _ => (a (Sum.inl j)).val.chirality
      | .inr _ => fun k => decide (k.val = 0)
    let p (a : (i : Fin m ⊕ₗ Fin r) → A i) (i : Fin m ⊕ₗ Fin r) : Fin (degree i) → ℤ × ℤ :=
      match i with
      | .inl j => fun _ => (a (Sum.inl j)).val.momentum
      | .inr j => fun k => if k.val = 0 then (a (Sum.inr j)).val else -(a (Sum.inr j)).val
    referenceLatticeCarrierPolarizedCoefficient C vHat J r =
      (r.factorial : ℂ)⁻¹ * ∑ a : (i : Fin m ⊕ₗ Fin r) → A i,
        (∏ i, c i (a i)) * referenceLatticeCarrierGroupedWickWeight C degree (χ a) (p a) := by
  intro A c degree χ p
  letI : Nonempty (Fin m ⊕ₗ Fin r) := ⟨Sum.inl ⟨0, hm⟩⟩
  rw [referenceLatticeCarrierPolarizedCoefficient_eq_sum C vHat J r]
  congr 1
  refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
  congr 1
  have hX : (fun v : Fin m ⊕ₗ Fin r =>
      (match (motive := (v : Fin m ⊕ₗ Fin r) → A v → Grassmann.Algebra
          (Fintype.card (ReferenceLatticeCarrierFieldMode C))) v with
      | Sum.inl _ => fun a =>
          referenceLatticeCarrierDensityFourier C a.val.chirality a.val.momentum
      | Sum.inr _ => fun p => referenceLatticeCarrierDensityFourier C true p.val *
          referenceLatticeCarrierDensityFourier C false (-p.val)) (a v)) =
      (fun v : Fin m ⊕ₗ Fin r => (List.ofFn fun i =>
        referenceLatticeCarrierDensityFourier C (χ a v i) (p a v i)).prod) := by
    funext v
    change Fin m ⊕ Fin r at v
    cases v with
    | inl j => simp [degree, χ, p, List.ofFn_succ]
    | inr j => simp [degree, χ, p, List.ofFn_succ]
  refine Eq.trans ?_ (referenceLatticeCarrierSelectedDensityLog_eq_grouped C degree (χ a) (p a))
  apply congrArg (fun M : Finset (Fin m ⊕ₗ Fin r) → ℂ =>
    (firstSourceExternalLogMomentPolynomial M).coeff
      (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))))
  funext S
  apply congrArg (gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel C)
    (referenceLatticeCarrierFullKernelDet_ne_zero C))
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  exact congrFun hX v

end TiltedIsing.Impl.RG
