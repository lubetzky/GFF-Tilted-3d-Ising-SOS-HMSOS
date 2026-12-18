-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledVacuum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Summing complete colour classes of the sampled marked vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

private theorem sampledVacuumColourOrder_le {I S : Type*} [Fintype I] [Fintype S]
    (colour : I → S) (ordinary marked : S → ℝ) {r : ℕ}
    (A : (Fin (r + 1) → I) → Fin (r + 1) → ℂ) {B lam : ℝ}
    (hcolour : ∀ i : Fin (r + 1), ∀ z : Fin (r + 1) → S,
      ((r + 1).factorial : ℝ)⁻¹ *
        (∑ u ∈ Finset.univ.filter (fun u : Fin (r + 1) → I => colour ∘ u = z), ‖A u i‖) ≤
      (B * lam ^ r / (r + 1)) * ∏ k, if k = i then marked (z k) else ordinary (z k)) :
    ((r + 1).factorial : ℝ)⁻¹ * (∑ u, ∑ i, ‖A u i‖) ≤
      B * (∑ x, marked x) * (lam * ∑ x, ordinary x) ^ r := by
  let slot (i k : Fin (r + 1)) (x : S) := if k = i then marked x else ordinary x
  have hslot (i : Fin (r + 1)) :
      (∑ z : Fin (r + 1) → S, ∏ k, slot i k (z k)) =
        (∑ x, marked x) * (∑ x, ordinary x) ^ r := by
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hother : (∏ k ∈ Finset.univ.erase i, ∑ x, slot i k x) =
        (∑ x, ordinary x) ^ r := by
      calc
        _ = ∏ _ ∈ Finset.univ.erase i, ∑ x, ordinary x :=
          Finset.prod_congr rfl fun k hk => by simp [slot, Finset.ne_of_mem_erase hk]
        _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [hother]
    simp [slot]
  have hgroup (i : Fin (r + 1)) :
      (∑ u : Fin (r + 1) → I, ‖A u i‖) =
        ∑ z : Fin (r + 1) → S,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (r + 1) → I => colour ∘ u = z), ‖A u i‖ :=
    (Finset.sum_fiberwise_of_maps_to (g := fun u : Fin (r + 1) → I => colour ∘ u)
      (fun _ _ => Finset.mem_univ _) (fun u => ‖A u i‖)).symm
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin (r + 1), (B * lam ^ r / (r + 1)) *
        ((∑ x, marked x) * (∑ x, ordinary x) ^ r) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hgroup i, Finset.mul_sum, ← hslot i, Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => hcolour i z
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, mul_pow]
      have hn : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp

set_option backward.isDefEq.respectTransparency false in
/-- If the complete degree and colour classes of the sampled vacuum
have factored anchored bounds, the actual scalar shell increment is
bounded linearly by the marked mass. The multiplicity of the marked
slot cancels the order denominator, so the geometric ratio involves
only the ordinary mass (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledScalar_le_of_colourMass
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
    Commute (E j U) (E j (R j)) →
    let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id)
      (fun k => t k • LinearMap.id) correction Z₀
    let X := Z j * IsNilpotent.exp (correction j)
    let H := finiteVolumeShellMoment (C j) LinearMap.id f
    IsUnit (H X) →
    ∀ μ : ℂ, μ ≠ 0 → E j X = μ • NormedSpace.exp (E j U) →
    Summable (fun r => ‖grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient (C j) P (E j U) r)‖) →
    let Cq := Matrix.of fun i l => finiteVolumeBBFGridPairing Γ τ (g j) (leg i) (leg l)
    let K r (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      let a := firstTreeInputWordFamily words
      let role := firstTreeChoiceRole (black ∘ label) Finset.univ
      let ext := firstTreeRoleCount role .external
      let pairs := firstTreeRoleCount role .fastBlack
      if h : firstTreeRoleCount role .fastWhite = pairs then
        let σ := firstTreeBalancedRoleEnum role h
        renormalizedVertexCumulant (firstTreeOccurrenceRelabel a σ)
          (Cq.submatrix (fun i => b (label (σ (Fin.castAdd ext (Fin.castAdd pairs i)))))
            (fun i => w (label (σ (Fin.castAdd ext (Fin.natAdd pairs i))))))
      else 0
    let A r (u : Fin (r + 1) → I) (i : Fin (r + 1)) :=
      (∏ k, if k = i then m (u k) else c (u k)) * K r u
    ∀ {S : Type*} [Fintype S], ∀ (colour : I → S) (ordinary marked : S → ℝ)
      (B lam : ℝ), 0 ≤ lam → (∀ x, 0 ≤ ordinary x) →
      lam * (∑ x, ordinary x) < 1 →
      (∀ (r : ℕ) (i : Fin (r + 1)) (z : Fin (r + 1) → S),
        ((r + 1).factorial : ℝ)⁻¹ *
          (∑ u ∈ Finset.univ.filter (fun u : Fin (r + 1) → I => colour ∘ u = z),
            ‖A r u i‖) ≤
        (B * lam ^ r / (r + 1)) * ∏ k, if k = i then marked (z k) else ordinary (z k)) →
      let lift := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod f)
      let increment := grassmannScalarPart d (witnessEndpointGaussianStep (C j) lift (lift X) (R j))
      ‖increment‖ ≤ B * (∑ x, marked x) * (1 - lam * (∑ x, ordinary x))⁻¹ ∧
      Summable (fun r : ℕ => ‖grassmannScalarPart d
        (deriv (fun z : ℂ => finiteVolumeBBFGridLogCoefficient (C j) P
          (E j U + z • E j (R j)) (r + 1)) 0)‖) := by
  intro C E P R F v node hU hQ hR hcomm f Z X H hunit μ hμ hchart hlog Cq K A
    S inst colour ordinary marked B lam hlam ho hsmall hcolour lift increment
  let ratio := lam * ∑ x, ordinary x
  let M (r : ℕ) := B * (∑ x, marked x) * ratio ^ r
  have hr : 0 ≤ ratio := mul_nonneg hlam (Finset.sum_nonneg fun x _ => ho x)
  have hM : HasSum M (B * (∑ x, marked x) * (1 - ratio)⁻¹) :=
    (hasSum_geometric_of_lt_one hr hsmall).mul_left _
  have horder (r : ℕ) : ((r + 1).factorial : ℝ)⁻¹ * (∑ u, ∑ i, ‖A r u i‖) ≤ M r :=
    sampledVacuumColourOrder_le colour ordinary marked (A r) (hcolour r)
  have h := witnessEndpoint_sampledScalar_of_vacuumMajorant Γ τ hτ g grid leg active t
    correction Z₀ Q₀ word c m black b w heven j U Q hactive hsupport
    hU hQ hR hcomm hunit μ hμ hchart hlog M hM.summable horder
  exact ⟨h.2.1.trans_eq hM.tsum_eq, h.2.2⟩

end TiltedIsing.Impl.Transfer
