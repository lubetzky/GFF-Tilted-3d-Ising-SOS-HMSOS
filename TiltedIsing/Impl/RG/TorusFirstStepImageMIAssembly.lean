-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageAssembly
public import TiltedIsing.Impl.RG.TorusFirstStepImageBulkMass
import Mathlib.Tactic

/-! # The comparison contract from the three estimates MI-1, MI-2, MI-3

The proof of `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) at the first
integration splits the weighted finite-size estimate into the absolute bulk
bound (MI-1), the regular difference with the winding rate (MI-2, the
marked-Gram step the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) and the exceptional families (MI-3). This file
composes `torusFirstStep_weightedDifference_of_split` with
`torusFirstStep_commonBBFImageIdentification_of_weightedDifference`, and proves
the elementary inequality which converts the linear size reserve of MI-3 into
the winding rate.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The winding rate `e^{c √N}` is absorbed by a linear size reserve
`e^{-κ n}` when `N ≤ C n`: the product is bounded independently of `n`. -/
theorem torusFirstStep_windingRate_mul_sizeReserve_le (c κ C N n : ℝ) (hc : 0 ≤ c)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hn : 0 ≤ n) (hN : 0 ≤ N) (hNn : N ≤ C * n) :
    Real.exp (c * Real.sqrt N) * Real.exp (-(κ * n)) ≤ Real.exp (c ^ 2 * C / (4 * κ)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : Real.sqrt N ≤ Real.sqrt C * Real.sqrt n := by
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt hNn
  set t := Real.sqrt n with ht
  have ht2 : t ^ 2 = n := Real.sq_sqrt hn
  have hsC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  have hkey : c * (Real.sqrt C * t) ≤ κ * t ^ 2 + c ^ 2 * C / (4 * κ) := by
    rw [← sub_nonneg]
    have : κ * t ^ 2 + c ^ 2 * C / (4 * κ) - c * (Real.sqrt C * t) =
        (2 * κ * t - c * Real.sqrt C) ^ 2 / (4 * κ) := by
      field_simp
      ring_nf
      rw [hsC]
    rw [this]
    positivity
  have h1 : c * Real.sqrt N ≤ c * (Real.sqrt C * t) := mul_le_mul_of_nonneg_left hs hc
  rw [← ht2]
  linarith

/-- **The contract from MI-1, MI-2 and MI-3.** Any exact splits of the two
rows into regular and exceptional parts, with the three weighted per-degree
estimates of the proof of `lem:finite-size-source-kernels`, give the
comparison contract (with the empty exceptional family of
`torusFirstStep_commonBBFImageIdentification_of_weightedDifference`). -/
theorem torusFirstStep_commonBBFImageIdentification_of_split
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ)
    (c a N s : ℝ) (B : ℝ)
    (Areg Preg Aexc Pexc : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℂ)
    (Bbulk Breg Bexc : ℕ → ℝ)
    (hslow : ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0 terms scalar V)
    (hweight : ∀ n q, 0 ≤ weight n q)
    (hA : ∀ n q, torusFirstStepImageGaugedTorusRow T y terms n q = Areg n q + Aexc n q)
    (hP : ∀ n q, torusFirstStepImagePhysicalBulkRow T y (initialEndpoint_bulkSignedKernel Q L M
      D.cutoff (fun _ => 1) D.profile.toFun D.cutoff.d.val sites) n q = Preg n q + Pexc n q)
    (hbulk : ∀ n, (∑ q, weight n q * ‖torusFirstStepImagePhysicalBulkRow T y
      (initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1) D.profile.toFun
        D.cutoff.d.val sites) n q‖) ≤ Bbulk n)
    (hreg : ∀ n, (∑ q, weight n q * (Real.exp (c * Real.sqrt (N * s)) *
      ‖Areg n q - Preg n q‖)) ≤ Breg n)
    (hexc : ∀ n, (∑ q, weight n q * (Real.exp (c * Real.sqrt (N * s)) *
      (‖Aexc n q‖ + ‖Pexc n q‖))) ≤ Bexc n)
    (hsum : Summable (fun n => Bbulk n + Breg n + Bexc n))
    (hB : (∑' n, (Bbulk n + Breg n + Bexc n)) ≤ B) :
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    let p₀ := (rgPeriodLattice_exists_ne_zero T.basis).choose
    TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms
      (fun _ => Bool) (fun _ => Unit) (fun _ => Empty)
      (fun _ _ i _ => if i then p₀ else 0)
      (fun n q i => if i then torusFirstStepImageGaugedTorusRow T y terms n q -
        torusFirstStepImagePhysicalBulkRow T y K n q
        else torusFirstStepImagePhysicalBulkRow T y K n q)
      (fun _ _ x => x.elim) (fun _ _ x => x.elim)
      (fun _ _ i => if i then Real.sqrt (N * s) else 0)
      (fun _ x => x.elim) weight c a N s (fun n => Bbulk n + Breg n + Bexc n) (fun _ => 0) B := by
  intro K p₀
  exact torusFirstStep_commonBBFImageIdentification_of_weightedDifference Q hT D L M sites y terms
    weight c a N s (fun n => Bbulk n + Breg n + Bexc n) B hslow hweight
    (torusFirstStep_weightedDifference_of_split
      (torusFirstStepImageGaugedTorusRow T y terms) (torusFirstStepImagePhysicalBulkRow T y K)
      Areg Preg Aexc Pexc hA hP weight hweight _ Bbulk Breg Bexc hbulk hreg hexc
      (Real.exp_pos _).le)
    hsum hB

end TiltedIsing.Impl.RG
