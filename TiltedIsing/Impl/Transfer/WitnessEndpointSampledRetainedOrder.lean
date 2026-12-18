-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrderReadout
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # Retained words of a sampled marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

/-- Removing the scalar from a connected BBF word leaves exactly the
balanced choices with surviving fields, with their original signs and
external vectors (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bbfWord_centered_eq_retained
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (black : Fin N → Bool) (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) :
    let K := finiteVolumeBBFWordPolynomial C a black b w e
    K - grassmannScalarPart d K • 1 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole black S) .external ≠ 0),
        let role := firstTreeChoiceRole black S
        if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
          finiteVolumeBBFChoicePolynomial C a role h b w e
        else 0 := by
  intro K
  dsimp only [K, finiteVolumeBBFWordPolynomial]
  rw [map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  let role := firstTreeChoiceRole black S
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · simp only [role] at hb
    simp only [dite_eq_left hb]
    by_cases hf : firstTreeRoleCount role .external = 0
    · have hf' : firstTreeRoleCount (firstTreeChoiceRole black S) .external = 0 := hf
      rw [ite_eq_right (not_not_intro hf')]
      rw [← finiteVolumeBBFChoicePolynomial_eq_vacuum C a _ hb b w e hf', sub_self]
    · have hf' : firstTreeRoleCount (firstTreeChoiceRole black S) .external ≠ 0 := hf
      rw [ite_eq_left hf', finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C a _ hb b w e hf',
        zero_smul, sub_zero]
  · simp only [role] at hb
    simp only [dite_eq_right hb, map_zero, zero_smul, sub_zero, ite_self]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar-free order of the actual sampled endpoint is the signed
sum of the surviving site words, evaluated on the outgoing active modes.
The contraction coefficients are taken before imposing that projection
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledMarkedOrder_centered_eq_retained_of_siteWords
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ} {X I : Type*} [Fintype I]
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (leg : Fin n → FiniteVolumeBBFGridLeg Γ)
    (active : ℕ → Finset (Fin d)) (t : ℕ → ℂ)
    (correction : ℕ → Algebra d) (Z₀ Q₀ : Algebra d)
    (word : I → List X) (c m : I → ℂ) (black : X → Bool) (b w : X → Fin n)
    (heven : ∀ i, Even (word i).length) (j : ℕ) (U Q : Algebra d)
    (hactive : active (j + 1) ⊆ active j)
    (hsupport : ∀ i, i ∉ active j →
      g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)) = 0) :
    let C k := Matrix.diagonal (fun i => g k (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    let E k := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active k))
    let P := t j • finiteVolumeActiveModeProjection (active (j + 1))
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀ Q₀
    let F := firstStepGaussianLinearGeneratorMap
      (fun i l => finiteVolumeBBFGridBlack Γ τ (leg i) (grid l))
      (fun i l => finiteVolumeBBFGridWhite Γ τ (leg i) (grid l))
    let v x := if black x then blackVector (b x) else whiteVector (w x)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    U = ExteriorAlgebra.map F (∑ i, c i • node i) →
    Q = ExteriorAlgebra.map F (∑ i, m i • node i) →
    E j Q = E j (R j) →
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (leg i) (leg l)
    ∀ r : ℕ,
    let wordBBF (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      let a := firstTreeInputWordFamily words
      let e := (((t j • LinearMap.id).comp F) ∘ v) ∘ label
      ∑ S ∈ Finset.univ.filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole (black ∘ label) S) .external ≠ 0),
        let role := firstTreeChoiceRole (black ∘ label) S
        if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
          finiteVolumeBBFChoicePolynomial Cq a role h (b ∘ label) (w ∘ label) e
        else 0
    let mark := deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
      (E j U + z • E j (R j)) (r + 1)) 0
    mark - grassmannScalarPart d mark • 1 =
      E (j + 1) ((((r + 1).factorial : ℂ)⁻¹) • ∑ u, ∑ i : Fin (r + 1),
        (∏ k, if k = i then m (u k) else c (u k)) • wordBBF u) := by
  intro C E P R F v node hU hQ hR Cq r wordBBF mark
  let K (u : Fin (r + 1) → I) :=
    let words := word ∘ u
    let label := firstTreeInputSlotLabel words
    finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily words)
      (black ∘ label) (b ∘ label) (w ∘ label)
      ((((t j • LinearMap.id).comp F) ∘ v) ∘ label)
  let wgt (u : Fin (r + 1) → I) (i : Fin (r + 1)) := ∏ k, if k = i then m (u k) else c (u k)
  let fac := ((r + 1).factorial : ℂ)⁻¹
  have h : mark = E (j + 1) (fac • ∑ u, ∑ i, wgt u i • K u) :=
    witnessEndpoint_sampledMarkedOrder_eq_projectedBBF_of_siteWords Γ τ hτ g grid leg
      active t correction Z₀ Q₀ word c m black b w heven j U Q hactive hsupport hU hQ hR r
  let center : Algebra d →ₗ[ℂ] Algebra d :=
    LinearMap.id - (LinearMap.toSpanSingleton ℂ (Algebra d) 1).comp (grassmannScalarPart d)
  have hcenter (Y : Algebra d) : center Y = Y - grassmannScalarPart d Y • 1 := rfl
  have hK (u) : center (K u) = wordBBF u :=
    witnessEndpoint_bbfWord_centered_eq_retained Cq (firstTreeInputWordFamily (word ∘ u))
      _ _ _ _
  rw [h, grassmannScalarPart_exteriorMap, ← map_one (E (j + 1)), ← map_smul, ← map_sub, ← hcenter]
  congr 1
  change center (fac • ∑ u, ∑ i, wgt u i • K u) = fac • ∑ u, ∑ i, wgt u i • wordBBF u
  simp only [map_smul, map_sum, hK]

end TiltedIsing.Impl.Transfer
