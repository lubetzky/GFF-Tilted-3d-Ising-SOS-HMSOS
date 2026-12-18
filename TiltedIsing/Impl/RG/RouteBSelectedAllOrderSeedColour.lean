-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows

/-! # Ordered colour expansion of the prepared UV seed -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 Packet3

/-- On one pinned UV family the prepared colour seed is reconstructed
slotwise from the chirality-basis seeds at every positive source degree. -/
theorem routeB_preparedPlaneSeed_eq_chiralityBasisSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation Set.univ) ≠ ⊤)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    let basis (r : Fin 3) (l : Fin 2) : ℂ :=
      if r = packet9MarkedChiralityColour (packet9FlavorChirality D l) then 1 else 0
    let read (c' : Fin 3 → Fin 2 → ℂ) := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c' V hfin)
    read c f m β col =
      ∑ χ : Fin m → Bool, (∏ i, packet9ChiralityTransport D c (col i) (χ i)) •
        read basis f m β (packet9MarkedChiralityColour ∘ χ) := by
  classical
  intro basis read
  let seed (c' : Fin 3 → Fin 2 → ℂ) := packet9RouteBReferencePlaneSeed D g c' V hfin
  let weight (χ : Fin m → Bool) := ∏ i, packet9ChiralityTransport D c (col i) (χ i)
  have hInj : Function.Injective packet9MarkedChiralityColour := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp [packet9MarkedChiralityColour] at h ⊢
  have hBasis (χ η : Bool) :
      packet9ChiralityTransport D basis (packet9MarkedChiralityColour χ) η =
        if χ = η then 1 else 0 := by
    unfold packet9ChiralityTransport basis
    rw [← packet9FlavorChiralityEquiv_apply, Equiv.apply_symm_apply]
    simp only [hInj.eq_iff]
  let factor (η : Bool) := (infraredScale D.shell 0 : ℂ) *
    packet9InitialDensity D g (if η then 1 else -1)
  let uv (χ : Fin m → Bool) :=
    routeBReferenceUVMeasure D g V f m hf χ (fun i => (β i).1) (hfin _ _ _ _ _)
  have hRaw : seed c f m β col =
      ∑ χ, weight χ • seed basis f m β (packet9MarkedChiralityColour ∘ χ) := by
    by_cases hβ : ∀ i, (β i).2 = JetMultiIndex.zero
    · have hSingle (χ : Fin m → Bool) : seed basis f m β (packet9MarkedChiralityColour ∘ χ) =
          ((m.factorial : ℂ) * ∏ i, (factor (χ i))⁻¹) • uv χ := by
        change packet9RouteBReferencePlaneSeed D g basis V hfin f m β
          (packet9MarkedChiralityColour ∘ χ) = _
        rw [packet9RouteBReferencePlaneSeed_apply D g basis V hfin hf he, if_pos hβ]
        change (∑ η : Fin m → Bool,
          ((m.factorial : ℂ) *
            ∏ i, packet9ChiralityTransport D basis (packet9MarkedChiralityColour (χ i)) (η i) /
              factor (η i)) • uv η) = _
        rw [Finset.sum_eq_single χ]
        · simp only [hBasis, ite_true, one_div]
        · intro η _ hη
          obtain ⟨i, hi⟩ : ∃ i, χ i ≠ η i := by
            by_contra! h
            exact hη (funext h).symm
          have hZero : (∏ i, packet9ChiralityTransport D basis (packet9MarkedChiralityColour (χ i)) (η i) /
              factor (η i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hBasis, if_neg hi, zero_div])
          rw [hZero, mul_zero, zero_smul]
        · simp
      change packet9RouteBReferencePlaneSeed D g c V hfin f m β col = _
      rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he, if_pos hβ]
      simp_rw [hSingle, smul_smul]
      apply Finset.sum_congr rfl
      intro χ _
      change ((m.factorial : ℂ) * ∏ i, packet9ChiralityTransport D c (col i) (χ i) /
        factor (χ i)) • uv χ = (weight χ * ((m.factorial : ℂ) * ∏ i, (factor (χ i))⁻¹)) • uv χ
      simp only [div_eq_mul_inv, Finset.prod_mul_distrib, weight, mul_left_comm]
    · simp [seed, packet9RouteBReferencePlaneSeed_apply _ _ _ _ _ hf he, hβ]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [read, prepared, sub_zero]
  change ((1 + nativeStepRatio D g 0)⁻¹ ^ (f/2) : ℂ) • seed c f _ β col =
    ∑ χ, weight χ • (((1 + nativeStepRatio D g 0)⁻¹ ^ (f/2) : ℂ) •
      seed basis f _ β (packet9MarkedChiralityColour ∘ χ))
  rw [hRaw, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [smul_smul, mul_comm]

/-- The ordered colour expansion commutes with the receiver's
normalized alternating preparation on the field slots. -/
theorem routeB_alternatedPlaneSeed_eq_chiralityBasisSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation Set.univ) ≠ ⊤)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    let basis (r : Fin 3) (l : Fin 2) : ℂ :=
      if r = packet9MarkedChiralityColour (packet9FlavorChirality D l) then 1 else 0
    let read (c' : Fin 3 → Fin 2 → ℂ) :=
      routeBReceiverAlternated (prepared D g 0 (packet9RouteBReferencePlaneSeed D g c' V hfin))
    read c f m β col =
      ∑ χ : Fin m → Bool, (∏ i, packet9ChiralityTransport D c (col i) (χ i)) •
        read basis f m β (packet9MarkedChiralityColour ∘ χ) := by
  classical
  intro basis read
  let seed (c' : Fin 3 → Fin 2 → ℂ) := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c' V hfin)
  let weight (χ : Fin m → Bool) := ∏ i, packet9ChiralityTransport D c (col i) (χ i)
  let perm (π : Equiv.Perm (Fin f)) (i : Fin f) :=
    (((β (π i)).1.1, !(β (π i)).1.2), (β (π i)).2)
  let push (π : Equiv.Perm (Fin f)) : VM f m →ₗ[ℂ] VM f m :=
    VectorMeasure.mapₗ (fun x => x ∘ Sum.map π.symm id)
  let sign (π : Equiv.Perm (Fin f)) := ((π.sign : ℂ) / (f.factorial : ℂ))
  let basisRow (π : Equiv.Perm (Fin f)) (χ : Fin m → Bool) :=
    seed basis f m (perm π) (packet9MarkedChiralityColour ∘ χ)
  have hRaw (π : Equiv.Perm (Fin f)) :
      seed c f m (perm π) col = ∑ χ, weight χ • basisRow π χ :=
    routeB_preparedPlaneSeed_eq_chiralityBasisSum D g c V hfin hf he hm (perm π) col
  change (∑ π, sign π • push π (seed c f m (perm π) col)) =
    ∑ χ, weight χ • ∑ π, sign π • push π (basisRow π χ)
  calc
    _ = ∑ π, ∑ χ, sign π • (weight χ • push π (basisRow π χ)) := by
      simp_rw [hRaw, _root_.map_sum, _root_.map_smul, Finset.smul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro π _
      simp only [smul_smul, mul_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
