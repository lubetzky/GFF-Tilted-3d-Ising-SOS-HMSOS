-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrderReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalChild

/-! # Finite mixed connected order and its scalar term -/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The absolute chart readout has zero scalar part. -/
theorem sourcedJetChartPolynomial_scalarPart_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m j : ℕ} (pos : Fin m → Q[Γ])
    (κ ρ s : ℝ) (cap : ℕ) (ψ : JetLeg → Q[Γ] → GeneratorSpace j)
    (u : SourcedJetChart Γ) :
    grassmannScalarPart j (sourcedJetChartPolynomial Γ pos κ ρ s cap ψ u) = 0 := by
  have h (n : ℕ) (v : Fin (n + 2) → GeneratorSpace j) :
      grassmannScalarPart j (ExteriorAlgebra.ιMulti ℂ (n + 2) v) = 0 := by
    rw [grassmannScalarPart_eq_augmentation]
    change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ (n + 2) v) = (0 : ℂ)
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
    simp [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv]
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

/-- The positive-degree part of a full fixed order with independent mixed
children is the signed chart sum, with the scalar part kept exactly once. -/
theorem finiteVolumeBBF_mixedChildOrder_eq_chart_add_scalar
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d n j m : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cg : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (c : Fin (r + 1) → SourcedBBFChild Γ)
    (hodd : ∀ i (y : FiniteVolumeBBFSiteWordIndex Γ d), ¬ Even (y.1.val + 2) →
      (c i).siteWordCoefficient τ κ ρ s y = 0)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : JetLeg × Q[Γ] → Fin n)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace j) (pos : Fin m → Q[Γ]) :
    let coeff := fun i => (c i).siteWordCoefficient (d := d) τ κ ρ s
    let p := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let g := fun (l z : JetLeg × Q[Γ]) =>
      ((cg * s : ℝ) : ℂ)⁻¹ * ((p l.1)⁻¹ * (p z.1)⁻¹ * C (b l) (w z))
    let value :=
      ∑ y : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
        ((r + 1).factorial : ℂ)⁻¹ •
          let words := finiteVolumeBBFSiteWord ∘ y
          let family := firstTreeInputWordFamily words
          let label := firstTreeInputSlotLabel words
          (∏ i, coeff i (y i)) •
            finiteVolumeBBFWordPolynomial C family
              ((fun l => decide (l.1.1.val % 2 = 0)) ∘ label) (b ∘ label) (w ∘ label) (ψ ∘ label)
    value = sourcedJetChartPolynomial Γ pos κ ρ (s / 2) (2 * j) (fun l z => ψ (l, z))
      (sourcedBBFGridOrderChart Γ (2 * d) τ pos κ ρ s cg hρ hs 1 g c) +
        grassmannScalarPart j value • 1 := by
  intro coeff p g value
  let read := sourcedJetChartPolynomial Γ pos κ ρ (s / 2) (2 * j) (fun l z => ψ (l, z))
  let chart := sourcedBBFGridOrderChart Γ (2 * d) τ pos κ ρ s cg hρ hs 1 g c
  have hv := finiteVolumeBBF_vertexOrder_eq_nonconstant_add_vacuum Γ coeff hodd C b w ψ
  dsimp only at hv
  have hn (f : Fin (r + 1) → Fin (2 * d)) :=
    finiteVolumeBBF_absoluteSelection_sum_eq_mixedColorChartPolynomial
      Γ τ κ κ ρ s cg hρ hs hcg c C b w ψ f pos
  dsimp only at hn
  have hsum := Finset.sum_congr
    (rfl : (Finset.univ : Finset (Fin (r + 1) → Fin (2 * d))) = Finset.univ)
    (fun f _ => hn f)
  rw [← map_sum] at hsum
  obtain ⟨z, he⟩ : ∃ z : ℂ, value = read chart + z • (1 : Algebra j) :=
    ⟨_, hv.trans (congrArg (fun y : Algebra j => y + _ • (1 : Algebra j)) hsum)⟩
  have hscalar := congrArg (grassmannScalarPart j) he
  have hz : grassmannScalarPart j (read chart) = 0 :=
    sourcedJetChartPolynomial_scalarPart_eq_zero Γ pos κ ρ (s / 2) (2 * j)
      (fun l z => ψ (l, z)) chart
  have hone : grassmannScalarPart j (1 : Algebra j) = 1 := by
    rw [grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply, map_one]
  simp only [map_add, map_smul, hz, hone, smul_eq_mul, mul_one, zero_add] at hscalar
  exact he.trans (congrArg (fun x : ℂ => read chart + x • (1 : Algebra j)) hscalar.symm)

end TiltedIsing.Impl.RG
