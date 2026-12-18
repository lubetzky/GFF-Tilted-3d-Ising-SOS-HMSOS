-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrderPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrderAllocation

/-! # Centering one complete sourced connected order -/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Centering the two-slot order cancels the all-bulk allocation. Its
nonconstant part is the sum of the actual mixed-child chart readouts. -/
theorem finiteVolumeBBF_mixedOrder_sub_bulk_eq_chart_add_scalar
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r d n j m m₀ : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cg : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (U : FiniteVolumeJetChart Γ) (e : Fin m → Q[Γ]) (V : SourcedJetChart Γ)
    (hU : ∀ y : FiniteVolumeBBFSiteWordIndex Γ d, ¬ Even (y.1.val + 2) →
      (SourcedBBFChild.bulk U).siteWordCoefficient τ κ ρ s y = 0)
    (hV : ∀ y : FiniteVolumeBBFSiteWordIndex Γ d, ¬ Even (y.1.val + 2) →
      (SourcedBBFChild.sourced m e V).siteWordCoefficient τ κ ρ s y = 0)
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : JetLeg × Q[Γ] → Fin n)
    (ψ : JetLeg × Q[Γ] → GeneratorSpace j) (pos : Fin m₀ → Q[Γ]) :
    let cB := (SourcedBBFChild.bulk U).siteWordCoefficient (d := d) τ κ ρ s
    let cS := (SourcedBBFChild.sourced m e V).siteWordCoefficient (d := d) τ κ ρ s
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let value :=
      finiteVolumeBBFOrderPolynomial C finiteVolumeBBFSiteWord (cB + cS) black b w ψ r -
        finiteVolumeBBFOrderPolynomial C finiteVolumeBBFSiteWord cB black b w ψ r
    let p := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let g := fun (l z : JetLeg × Q[Γ]) =>
      ((cg * s : ℝ) : ℂ)⁻¹ * ((p l.1)⁻¹ * (p z.1)⁻¹ * C (b l) (w z))
    let chart := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ (2 * d) τ pos κ ρ s cg hρ hs 1 g
        (fun i => if a i then .sourced m e V else .bulk U)
    value = sourcedJetChartPolynomial Γ pos κ ρ (s / 2) (2 * j) (fun l z => ψ (l, z)) chart +
      grassmannScalarPart j value • 1 := by
  intro cB cS black value p g chart
  let E := Finset.univ.erase (fun _ : Fin (r + 1) => false)
  let child (a : Fin (r + 1) → Bool) (i : Fin (r + 1)) : SourcedBBFChild Γ :=
    if a i then .sourced m e V else .bulk U
  let term (a : Fin (r + 1) → Bool) :=
    ∑ y : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      ((r + 1).factorial : ℂ)⁻¹ •
        let words := finiteVolumeBBFSiteWord ∘ y
        let family := firstTreeInputWordFamily words
        let label := firstTreeInputSlotLabel words
        (∏ i, (child a i).siteWordCoefficient τ κ ρ s (y i)) •
          finiteVolumeBBFWordPolynomial C family (black ∘ label)
            (b ∘ label) (w ∘ label) (ψ ∘ label)
  have hc (a : Fin (r + 1) → Bool) i y :
      (child a i).siteWordCoefficient τ κ ρ s y = if a i then cS y else cB y := by
    cases h : a i <;> simp [child, h, cB, cS]
  have hv : value = ∑ a ∈ E, term a := by
    simpa only [term, hc] using
      finiteVolumeBBFOrderPolynomial_add_sub_bulk C finiteVolumeBBFSiteWord cB cS black b w ψ r
  rw [hv]
  dsimp only [chart]
  rw [map_sum, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact finiteVolumeBBF_mixedChildOrder_eq_chart_add_scalar Γ τ κ ρ s cg hρ hs hcg (child a)
    (fun i y hy => by rw [hc]; split <;> first | exact hV y hy | exact hU y hy)
    C b w ψ pos

end TiltedIsing.Impl.RG
