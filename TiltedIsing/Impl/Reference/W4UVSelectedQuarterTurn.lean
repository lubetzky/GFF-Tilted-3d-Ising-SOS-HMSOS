-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedPlane
import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubble
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedBareProduct
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectionTransport
import TiltedIsing.Impl.RG.ReferencePlanarChiralHomogeneity
import Mathlib.Tactic

/-! # Quarter-turn of a selected canonical UV density -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The period-limit band inherits its two chiral phases at each finite UV cutoff. -/
theorem nativeUVC3TopPlaneBand_quarterTurn (t : NativeUVC3TopDilation) (h M : ℕ)
    (hh : h ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopPlaneBand t h M ω (-x.2, x.1) =
      (if ω then -Complex.I else Complex.I) * nativeUVC3TopPlaneBand t h M ω x := by
  have hL := nativeUVC3TopSpatialBand_realPeriod_tendsto t M h hh ω (-x.2, x.1)
  have hR := (nativeUVC3TopSpatialBand_realPeriod_tendsto t M h hh ω x).const_mul
    (if ω then -Complex.I else Complex.I)
  apply tendsto_nhds_unique hL
  convert hR using 1
  · funext L
    have H := nativeUVC3TopSpatialBand_quarterTurn L (zero_lt_one.trans_le L.property)
      t h M ω (-x.2, x.1)
    cases ω <;> simpa using H
  · rfl

/-- The rotated density carries the source factors divided by the factors
of its retained black legs. The phases of the two ordinary chiralities
cancel at every quartic insertion. -/
theorem nativeUVC3TopPlaneSelectedDensity_quarterTurn {r q f : ℕ}
    (t : NativeUVC3TopDilation) (w : ℝ) (h M : ℕ) (hh : h ≤ M)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    nativeUVC3TopPlaneSelectedDensity t w h M χ s j (fun i => (-(x i).2, (x i).1)) =
      ((∏ i, c (χ i)) /
        (∏ i, if (referenceUV_bareRetainedWord χ s i).2
          then c (referenceUV_bareRetainedWord χ s i).1 else 1)) *
        nativeUVC3TopPlaneSelectedDensity t w h M χ s j x := by
  intro c
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (-y.2, y.1)
      map_add' := fun a b => Prod.ext (neg_add _ _) rfl
      map_smul' := fun a b => Prod.ext (by simp) rfl }
  have hG : referencePlanar_widthPotential w ∘ T = referencePlanar_widthPotential w := by
    funext y
    simp only [Function.comp_apply, referencePlanar_widthPotential,
      referencePlanar_dilatedGaussian_formula]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, neg_sq, add_comm (y.2 ^ 2)]
  change nativeUVC3TopPlaneSelectedDensity t w h M χ s j (fun i => T (x i)) = _
  unfold nativeUVC3TopPlaneSelectedDensity
  rw [referencePlanar_selectedDensity_linear, hG]
  have hBand : (fun ω y => nativeUVC3TopPlaneBand t h M ω (T y)) =
      fun ω y => c ω * nativeUVC3TopPlaneBand t h M ω y := by
    funext ω y
    exact nativeUVC3TopPlaneBand_quarterTurn t h M hh ω y
  rw [hBand, ReferenceUVSelectedCoefficient.bandLogDensity_chiral_mul,
    referencePlanar_bareSelection_chiral_product_by_order χ s j c
      (fun ω => by cases ω <;> simp [c, Complex.I_ne_zero])]
  have hcc : c false * c true = 1 := by
    simp [c, Complex.I_mul_I]
  rw [hcc, one_pow, one_mul, mul_left_comm]

end TiltedIsing.Impl.Reference.Packet7R1
