-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteGrouping
public import TiltedIsing.Impl.RG.TorusFirstStepImageWindowRow
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowBalance
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants

/-! # Ordered exterior coefficients of the moving ultraviolet logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

/-- A coefficient in the specified order of distinct external legs.
Repeated generators give zero. This is the exterior-coordinate convention
of the torus first-step image rows, before the Fourier leg gauges. -/
@[expose] noncomputable def lastModeUltravioletOrderedCoord {d k : ℕ}
    (v : Fin k → Fin (2 * d)) (W : Algebra d) : ℂ :=
  let U := Finset.univ.image v
  (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (v i) 1)) *
    (monomialBasis d).coord U W

/-- A repeated external generator gives a zero ordered coefficient. -/
theorem lastModeUltravioletOrderedCoord_eq_zero {d k : ℕ}
    (v : Fin k → Fin (2 * d)) (hv : ¬ Function.Injective v) (W : Algebra d) :
    lastModeUltravioletOrderedCoord v W = 0 := by
  have hw : ExteriorAlgebra.ιMulti ℂ k
      (fun i => (Pi.single (v i) (1 : ℂ) : GeneratorSpace d)) = 0 := by
    apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
    intro h
    exact hv fun i j hij => h (congrArg (fun a => Pi.single a (1 : ℂ)) hij)
  simp [lastModeUltravioletOrderedCoord, hw]

/-- Pullback along an injective change of site indices preserves the
ordered coefficient, including when the ordered list has a collision. -/
theorem lastModeUltravioletOrderedCoord_pullback {N d k : ℕ}
    (ι : Fin (2 * d) → Fin (2 * N)) (hι : Function.Injective ι)
    (v : Fin k → Fin (2 * d)) (W : Algebra N) :
    lastModeUltravioletOrderedCoord v
      (ExteriorAlgebra.map (torusFirstStepGeneratorPullback ι) W) =
    lastModeUltravioletOrderedCoord (ι ∘ v) W := by
  by_cases hv : Function.Injective v
  · exact torusFirstStep_pullback_orderedCoord ι hι v hv W
  · rw [lastModeUltravioletOrderedCoord_eq_zero v hv,
      lastModeUltravioletOrderedCoord_eq_zero (ι ∘ v) (fun h => hv h.of_comp)]

/-- The order-`r` logarithm of the actual moving first integration in
the spatial output chart, with the matched fast covariance. -/
@[expose] noncomputable def LastModeMovingCoordinates.ultravioletSiteLog
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (r : ℕ) :
    Algebra d :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
      (witnessSpatialInteraction D β ξ hT cut y c out)) r

/-- Extracting the actual ultraviolet logarithm commutes with restricting
its external output chart. The fast fields and the normalized moments
are the same at every order. -/
theorem LastModeMovingCoordinates.ultravioletSiteLog_comp
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {N d : ℕ} (out : Fin (2 * N) → QuotientHexVertex (rgPeriodLattice T.basis))
    (ι : Fin (2 * d) → Fin (2 * N)) (r : ℕ) :
    S.ultravioletSiteLog β ξ hT cut c (out ∘ ι) r =
      ExteriorAlgebra.map (torusFirstStepGeneratorPullback ι)
        (S.ultravioletSiteLog β ξ hT cut c out r) := by
  let L := torusFirstStepGeneratorPullback ι
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let X := witnessSpatialInteraction D β ξ hT cut y c out
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let J := ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap L)
  have hX : witnessSpatialInteraction D β ξ hT cut y c (out ∘ ι) = J X := by
    unfold X witnessSpatialInteraction
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact torusFirstTreesPhysicalSiteInput_comp cut y _ _ out ι _ _
  unfold LastModeMovingCoordinates.ultravioletSiteLog
  rw [hX, firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  congr 1
  ext m
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
  exact congrArg ((((m.factorial : ℂ)⁻¹) • ·))
    (LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C L) (X ^ m))

/-- The signed BBF row of the actual moving logarithm is independent of
the output enumeration, even if that enumeration reverses some of its
surviving generators (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletOrderedCoord_comp
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {N d k : ℕ} (out : Fin (2 * N) → QuotientHexVertex (rgPeriodLattice T.basis))
    (ι : Fin (2 * d) → Fin (2 * N)) (hι : Function.Injective ι)
    (r : ℕ) (v : Fin k → Fin (2 * d)) :
    lastModeUltravioletOrderedCoord v (S.ultravioletSiteLog β ξ hT cut c (out ∘ ι) r) =
      lastModeUltravioletOrderedCoord (ι ∘ v) (S.ultravioletSiteLog β ξ hT cut c out r) := by
  rw [S.ultravioletSiteLog_comp, lastModeUltravioletOrderedCoord_pullback ι hι]

end TiltedIsing.Impl.Transfer
