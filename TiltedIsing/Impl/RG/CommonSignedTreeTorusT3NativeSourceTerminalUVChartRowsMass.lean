-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRows
import Mathlib.Tactic

/-! # Transfer of charged word masses to a common UV chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

private theorem uvChart_mass_reindex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {n d l : ℕ} (hn : n + 2 = d) (e : Fin l → (ℤ × ℤ) ⧸ Γ)
    (κ ρ s : ℝ) (b : ℂ) (u : Fin d → Fin 2 → ((ℤ × ℤ) ⧸ Γ) → ℂ) :
    (∑ w : Fin (n+2) → Fin 2, ∑ x : Fin (n+2) → (ℤ × ℤ) ⧸ Γ,
      (ρ * Real.sqrt s)^(n+2) / s^2 *
        (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) *
          ‖b * ∏ i, u (Fin.cast hn i) (w i) (x i)‖)) =
    ∑ w : Fin d → Fin 2, ∑ x : Fin d → (ℤ × ℤ) ⧸ Γ,
      (ρ * Real.sqrt s)^d / s^2 *
        (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) *
          ‖b * ∏ i, u i (w i) (x i)‖) := by
  subst d
  rfl

/-- The uncharged signed history on a common support is bounded by the
charged mass of its original nonempty labelled word. -/
theorem physicalT3_uvAllocatedSmoothChart_norm_le_of_chargedWord
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {k m n g : ℕ} (w : Fin (m+1) → E)
    (h : PhysicalTorusOuterHistory J[T,E] k g) (owner : Fin (m+1) → Fin k)
    (hn : n+2 = physicalT3OuterEmittedDegree h)
    (src : E → HexCoord ⧸ Γ[T]) (κ ρ s a : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ha : 0 < a) :
    let e := src ∘ (Fintype.equivFin E).symm
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C w h owner
    let p := physicalT3OuterEmittingLabel h
    let recv i j := physicalT3AssignedSiteReadout G (physicalT3UVSmoothOutgoingVector G S O cut r o (p i))
      (physicalT3UVSlotLabels (p i).2 j)
    ‖physicalT3_uvAllocatedSmoothChart F β ξ hT G S O cut r o w h owner hn e κ ρ s hρ hs‖ ≤
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src)) * (a⁻¹)^(m+1)) *
        ∑ v : Fin (physicalT3OuterEmittedDegree h) → Fin 2,
        ∑ x : Fin (physicalT3OuterEmittedDegree h) → HexCoord ⧸ Γ[T],
         (ρ * Real.sqrt s)^(physicalT3OuterEmittedDegree h) / s^2 *
          (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim (src ∘ w) x))) *
            ‖((a^(m+1) : ℝ) : ℂ) * b * ∏ i, recv i (v i) (x i)‖) := by
  intro e C b p recv
  have hnorm := (sourcedJetChartOfDegree_slottedWord_readout_and_norm Γ[T] e κ ρ s hρ hs
    (Nat.lt_succ_self n) (d := G.modes) (fun _ _ => 0)
    (fun i => physicalT3UVSlotLabels (p (Fin.cast hn i)).2)
    (fun v x => b * ∏ i, recv (Fin.cast hn i) (v i) (x i))).2
  change ‖physicalT3_uvAllocatedSmoothChart F β ξ hT G S O cut r o w h owner hn e κ ρ s hρ hs‖ = _ at hnorm
  rw [hnorm, uvChart_mass_reindex Γ[T] hn e κ ρ s b recv, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hdiam : quotientTupleDiameter Γ[T] (Sum.elim e x) =
      quotientTupleDiameter Γ[T] (Sum.elim src x) := by
    letI := finiteVolumeJetPseudoMetric Γ[T]
    rw [quotientTupleDiameter_eq_diam, quotientTupleDiameter_eq_diam, Set.Sum.elim_range,
      Set.Sum.elim_range, Set.range_comp, (Fintype.equivFin E).symm.surjective.range_eq,
      Set.image_univ]
  have hfactor : (a⁻¹)^(m+1) * a^(m+1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
  rw [hdiam, mul_assoc (((a^(m+1) : ℝ) : ℂ)) b,
    norm_mul (((a^(m+1) : ℝ) : ℂ)) (b * ∏ i, recv i (v i) (x i)), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  let charge := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src))
  let W := (ρ * Real.sqrt s)^(physicalT3OuterEmittedDegree h) / s^2
  let z := ‖b * ∏ i, recv i (v i) (x i)‖
  calc
    _ ≤ W * ((charge *
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim (src ∘ w) x)))) * z) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (quotientTupleDiameter_fullSource_exp_le Γ[T] src w x hκ hs.le)
          (norm_nonneg _)) (by positivity)
    _ = _ := by
      change W * ((charge * _) * z) = (charge * (a⁻¹)^(m+1)) * (W * (_ * (a^(m+1) * z)))
      linear_combination -(charge * W *
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim (src ∘ w) x))) * z) * hfactor

end TiltedIsing.Impl.RG.Packet3
