-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedContractedShape
public import TiltedIsing.Impl.RG.RouteBReferenceConservedRejectedTerms
public import TiltedIsing.Impl.RG.RouteBReferenceConservedExteriorSum
import TiltedIsing.Impl.RG.RouteBReferenceContractedPickFinite

/-! # The plane contracted fibre at a fixed arity and degree -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- At each admissible arity and field degree, the actual grouped plane shapes
are indexed by their complete child words, source owners, and sorted picks. -/
noncomputable def routeB_groupedContractedShape_degreeFibreEquiv
    (f m r : ℕ) (d : Fin (r+1) → ℕ) (he : ∀ v, Even (d v+2)) :
    {s : RouteBGroupedContractedShape f m //
      (⟨s.r, s.fields⟩ : Σ n : ℕ, Fin (n+1) → ℕ) = ⟨r, fun v => d v+2⟩} ≃
      Σ legs : (∀ v, Fin (d v+2) → SelectedPlaneLeg),
        (Fin m → Fin (r+1)) ×
          RouteBFixedWordContractedPick (fun v => d v+2) (fun v l => (legs v l).1) f :=
  (Equiv.ofBijective (fun x =>
    (⟨⟨r, fun v => d v+2, he, fun v => Nat.zero_lt_succ (d v+1), x.1, x.2.1, x.2.2⟩, rfl⟩ :
      {s : RouteBGroupedContractedShape f m //
        (⟨s.r, s.fields⟩ : Σ n : ℕ, Fin (n+1) → ℕ) = ⟨r, fun v => d v+2⟩})) (by
    constructor
    · rintro ⟨legs, owner, cut⟩ ⟨legs', owner', cut'⟩ h
      have h' := congrArg Subtype.val h
      cases h'
      rfl
    · rintro ⟨⟨r', F, he', hp, legs, owner, cut⟩, hk⟩
      have hr : r' = r := congrArg Sigma.fst hk
      subst r'
      have hF : F = fun v => d v+2 := eq_of_heq (Sigma.mk.inj_iff.mp hk).2
      subst F
      exact ⟨⟨legs, owner, cut⟩, rfl⟩)).symm

/-- Each fixed arity-degree fibre of the actual grouped plane shapes is finite.
An odd child degree makes the fibre empty. -/
theorem routeB_groupedContractedShape_finite_degreeFibre
    (f m r : ℕ) (d : Fin (r+1) → ℕ) :
    Finite {s : RouteBGroupedContractedShape f m //
      (⟨s.r, s.fields⟩ : Σ n : ℕ, Fin (n+1) → ℕ) = ⟨r, fun v => d v+2⟩} := by
  classical
  by_cases he : ∀ v, Even (d v+2)
  · letI (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg) :=
      routeB_fixedWordContractedPick_finite (f := f) (fun v => d v+2) (fun v l => (legs v l).1)
    exact Finite.of_equiv _ (routeB_groupedContractedShape_degreeFibreEquiv f m r d he).symm
  · have : IsEmpty {s : RouteBGroupedContractedShape f m //
        (⟨s.r, s.fields⟩ : Σ n : ℕ, Fin (n+1) → ℕ) = ⟨r, fun v => d v+2⟩} := ⟨by
      rintro ⟨⟨r', F, he', hp, legs, owner, cut⟩, hk⟩
      have hr : r' = r := congrArg Sigma.fst hk
      subst r'
      have hF : F = fun v => d v+2 := eq_of_heq (Sigma.mk.inj_iff.mp hk).2
      subst F
      exact he he'⟩
    infer_instance

/-- On a fixed retained subset, the signed exterior alternation of the actual
plane receiver leaves one copy of the guarded matching sum with only the
vertex factorial. The source order is fixed throughout the exterior sum. -/
theorem routeB_retainedExterior_sum_eq_guardedMatchings
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m : ℕ}
    {d src : Fin (r+1) → ℕ} (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1))
    (he : ∀ v, Even (d v+2)) (keep : Fin m ≃ Σ v, Fin (src v))
    (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (μ : Fin K.degree ⊕ Fin m → ReferenceSamplingPlane) (γ : Fin K.degree → Bool × Bool)
    (hB : ∀ v, ¬ PlaneFlavourNeutral D (Prod.fst ∘ legs v) →
      B (d v+2) (src v) (legs v) (fun l => col (keep.symm ⟨v,l⟩)) = 0) :
    let s := finiteWindowRetainedShape he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep
    let out (p : Equiv.Perm (Fin K.degree)) (l : Fin K.degree) :=
      legs (K.pick (.inr (.inr (p l)))).1 (K.pick (.inr (.inr (p l)))).2
    (∑ ξ : Equiv.Perm (Fin K.degree), (ξ.sign : ℂ) *
      ∑ p, if (Prod.fst ∘ out p) = γ ∘ ξ then
        routeB_retainedExteriorRead D g j (s p) B col (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
      else 0) =
      (((r+1).factorial : ℂ)⁻¹) *
        ∑ p : Equiv.Perm (Fin K.degree),
          let S := s p
          let A := selectedPlaneOccurrenceFamily S
          ∑ σ : Equiv.Perm (Fin S.q), ∑ ω : Fin S.q → Fin 2,
            if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ ∧
              (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ S.legs v)) ∧
              (∀ v, (Prod.fst ∘ S.legs v) = fun l => (routeBRetainedMatchingLegs D σ ω γ
                (fun _ => JetMultiIndex.zero) (S.pick.symm ⟨v,l⟩)).1) then
              A.wickSign * ((∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
                (μ (.inl l)) (selectedPlaneDirections (out p l))) *
                planeRoutedReadoutTerm D g j A S.pick 0
                  (selectedPlaneBlackColour S) (selectedPlaneWhiteColour S)
                  (fun v l => selectedPlaneDirections (S.legs v l)) S.sourceSlots
                  (selectedPlaneVertexInput S B col) μ σ)
            else 0 := by
  intro s out
  trans (K.degree.factorial : ℂ) * ∑ p, if (Prod.fst ∘ out p) = γ then
    routeB_retainedExteriorRead D g j (s p) B col μ else 0
  · exact routeB_retainedExterior_sum_eq_factorial D g j legs K he keep hkeep B col μ γ
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let S := s p
  have hZ (v : Fin (r+1)) (hv : ¬ PlaneFlavourNeutral D (Prod.fst ∘ legs v)) :
      selectedPlaneVertexInput S B col v = 0 := hB v hv
  erw [routeB_retainedExteriorRead_eq_guardedMatchingSum D g j S B col μ γ hZ]
  have hF : (K.degree.factorial : ℂ) * selectedPlaneOccurrenceFactor S =
      ((r+1).factorial : ℂ)⁻¹ := by
    change (K.degree.factorial : ℂ) *
      (((r+1).factorial : ℂ) * (K.degree.factorial : ℂ))⁻¹ = _
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hReassoc (a b c d e : ℂ) :
      a * (b * (c * (d * e))) = (a * c) * (d * (b * e)) := by ring
  rw [hReassoc, hF]
  simp only [Finset.mul_sum, mul_ite, mul_zero, S, out]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
