-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout

/-! # The cutoff-zero polynomial of pinned receiving coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Read a balanced signed receiving row in site coordinates on the actual
shifted native grid. The exterior factorial and the lift gauge are displayed
separately, and the origin sum acts only on positive-degree exterior words. -/
theorem physicalT3_uvReceivingRowPolynomial_eq_siteWords
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (row : FiniteVolumeJetIndex Γ[T] → ℂ)
    (hBal : ∀ n (a : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, row ⟨n, a, x⟩ = 0) :
    let τ := G.flavorTwist D
    physicalT3NativeUVReceivingRowPolynomial G D row =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ a : Fin (n+2) → JetLeg,
        ∑ x : Fin (n+1) → Q[T],
          (((n+2).factorial : ℂ)⁻¹ * row ⟨n, a, x⟩ *
            ∏ j, finiteVolumeBBFLegGauge Γ[T] τ (a j.succ).1 (x j)) •
            ∑ t : Q[T], ExteriorAlgebra.ιMulti ℂ (n+2) (fun j =>
              finiteVolumeBBFSiteField Γ[T] τ (finiteVolumeBBFGridField Γ[T] G.grid)
                (a j).1 (a j).2 ((Fin.cons 0 x : Fin (n+2) → Q[T]) j + t)) := by
  intro τ
  let θ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hθ x : ‖θ x‖ = 1 := by simp [θ, torusFirstStepOrientationCharacter_norm]
  let N : ℂ := Fintype.card Q[T]
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let weight (n : ℕ) : ℂ := N / ((n+2).factorial : ℂ)
  let K : FiniteVolumeJetRows Γ[T] := fun n a x => row ⟨n, a, x⟩
  change finiteVolumeJetRowPolynomial Γ[T] D.shell.p (M := Fin 4 × AddChar Q[T] ℂ)
    Prod.fst (fun a => finiteVolumeBBFGridMomentum Γ[T] (finiteVolumeBBFFlavorTwist D.shell.p θ)
      (infraredLabelFlavor a.1, a.2))
    (fun a => finiteVolumeBBFGridField Γ[T] G.grid a.1 a.2) weight K = _
  rw [finiteVolumeJetRowPolynomial_eq_siteWords Γ[T] D.shell.p θ hθ
    (finiteVolumeBBFGridField Γ[T] G.grid) weight K (fun n a ha m x => hBal n _ ha x)]
  apply Finset.sum_congr rfl
  intro n _
  let e := Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => Fin 4) (fun _ => JetMultiIndex)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_smul]
  congr 1
  dsimp only [weight]
  field_simp [hN]
  rfl

/-- Convert signed coefficients in the ordinary quotient-site gauge to
the pinned chart gauge. The exterior factorial converts the ordered-word
convention to the chart convention. -/
@[expose] noncomputable def physicalT3UVPinSiteCoefficient
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (c : FiniteVolumeJetIndex Γ[T] → ℂ)
    (i : FiniteVolumeJetIndex Γ[T]) : ℂ :=
  (i.1 + 2).factorial * c i /
    ∏ j, finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D) (i.2.1 j.succ).1 (i.2.2 j)

/-- A signed pinned site coefficient enters its exterior polynomial with
coefficient one after the chart factorial and lift gauges cancel. -/
theorem physicalT3_uvPinSiteCoefficient_readout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (c : FiniteVolumeJetIndex Γ[T] → ℂ)
    (hBal : ∀ n (a : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, c ⟨n, a, x⟩ = 0) :
    let τ := G.flavorTwist D
    physicalT3NativeUVReceivingRowPolynomial G D (physicalT3UVPinSiteCoefficient G D c) =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ a : Fin (n+2) → JetLeg,
        ∑ x : Fin (n+1) → Q[T], c ⟨n, a, x⟩ •
          ∑ t : Q[T], ExteriorAlgebra.ιMulti ℂ (n+2) (fun j =>
            finiteVolumeBBFSiteField Γ[T] τ (finiteVolumeBBFGridField Γ[T] G.grid)
              (a j).1 (a j).2 ((Fin.cons 0 x : Fin (n+2) → Q[T]) j + t)) := by
  intro τ
  have hRow (n : ℕ) (a : Fin (n+2) → JetLeg)
      (ha : ¬ InfraredBalancedLabels (fun j => (a j).1)) (x : Fin (n+1) → Q[T]) :
      physicalT3UVPinSiteCoefficient G D c ⟨n, a, x⟩ = 0 := by
    simp [physicalT3UVPinSiteCoefficient, hBal n a ha x]
  rw [physicalT3_uvReceivingRowPolynomial_eq_siteWords G D _ hRow]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun x _ => ?_
  congr 1
  let γ := ∏ j, finiteVolumeBBFLegGauge Γ[T] τ (a j.succ).1 (x j)
  have hγ : γ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold finiteVolumeBBFLegGauge
    split_ifs
    · exact inv_ne_zero ((τ (infraredLabelFlavor (a j.succ).1)).val_isUnit _).ne_zero
    · exact ((τ (infraredLabelFlavor (a j.succ).1)).val_isUnit _).ne_zero
  have hn : ((n+2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change ((n+2).factorial : ℂ)⁻¹ * (((n+2).factorial : ℂ) * c ⟨n, a, x⟩ / γ) * γ = _
  rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, div_mul_cancel₀ _ hγ]

/-- Pinning the first exterior position is a bijection between absolute site
tuples and the pair of a root and a relative tail, with no reordering. -/
private def uvFirstLegPinEquiv (Q : Type*) [AddGroup Q] (n : ℕ) :
    (Fin (n+2) → Q) ≃ (Fin (n+1) → Q) × Q where
  toFun x := (fun j => x j.succ - x 0, x 0)
  invFun q := fun j => (Fin.cons 0 q.1 : Fin (n+2) → Q) j + q.2
  left_inv x := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp
  right_inv := by
    rintro ⟨x, t⟩
    apply Prod.ext
    · funext j
      simp
    · simp

/-- When the original signed site coefficients are translation invariant,
restricting them to exterior root zero gives the polynomial of the full
ordered receiving sum on the same grid. -/
theorem physicalT3_uvReceivingRowPolynomial_eq_absoluteSites_of_translation
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData)
    (c : (n : ℕ) → (Fin (n+2) → JetLeg) → (Fin (n+2) → Q[T]) → ℂ)
    (hBal : ∀ n (a : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, c n a x = 0)
    (hTranslate : ∀ n a x (t : Q[T]), c n a (fun j => x j + t) = c n a x) :
    let τ := G.flavorTwist D
    let pin (i : FiniteVolumeJetIndex Γ[T]) := c i.1 i.2.1 (Fin.cons 0 i.2.2)
    physicalT3NativeUVReceivingRowPolynomial G D (physicalT3UVPinSiteCoefficient G D pin) =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ a : Fin (n+2) → JetLeg, ∑ x : Fin (n+2) → Q[T],
        c n a x • ExteriorAlgebra.ιMulti ℂ (n+2) (fun j =>
          finiteVolumeBBFSiteField Γ[T] τ (finiteVolumeBBFGridField Γ[T] G.grid)
            (a j).1 (a j).2 (x j)) := by
  intro τ pin
  rw [physicalT3_uvPinSiteCoefficient_readout G D pin (fun n a ha x => hBal n a ha _)]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
  let e := uvFirstLegPinEquiv Q[T] n
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change c n a (Fin.cons 0 x) • _ =
    c n a (fun j => (Fin.cons 0 x : Fin (n+2) → Q[T]) j + t) • _
  rw [hTranslate]
  rfl

/-- The pinned row carries the chart weight of its signed fibre sum in
ordered-word units. The conversion contributes neither a twist cost nor
a quotient-volume factor. -/
theorem physicalT3_uvPinSiteCoefficient_weighted_norm
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (κ ρ s : ℝ)
    (c : FiniteVolumeJetIndex Γ[T] → ℂ) (i : FiniteVolumeJetIndex Γ[T]) :
    finiteVolumeJetChartWeight Γ[T] κ ρ s i * ‖physicalT3UVPinSiteCoefficient G D c i‖ =
      (ρ ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2)) *
        (s ^ jetWordOrder i.2.1 *
          Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ[T] (Fin.cons 0 i.2.2)))) *
        ‖c i‖ := by
  let θ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hθ x : ‖θ x‖ = 1 := by simp [θ, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖G.flavorTwist D w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hγ : ‖∏ j, finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
      (i.2.1 j.succ).1 (i.2.2 j)‖ = 1 := by
    simp only [norm_prod, finiteVolumeBBFLegGauge_norm _ _ hτ, Finset.prod_const_one]
  have hn : ((i.1 + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [physicalT3UVPinSiteCoefficient, norm_div, norm_mul, hγ, div_one, Complex.norm_natCast]
  unfold finiteVolumeJetChartWeight
  field_simp [hn]

end TiltedIsing.Impl.RG.Packet3
