-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSaturatedDerivative
import TiltedIsing.Impl.RG.TorusFirstTreesBulkSpatialTails

/-! # Full-footprint tails for the moving one-edge derivative -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal

/-- The two exponential reserves make the actual connected coefficients
outside the common finite chart small in the weighted one-edge derivative. Large order and large
individual patterns are included in the total-size tail. The spatial tail
uses the full footprint, including sites contracted away from the output
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingDerivativeTail_le_of_reservedMass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW a s η ρ R L : ℝ)
    (ha : 0 ≤ a) (hspatial : 0 ≤ s - 2*a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (E : RGTorusEdgeOrbit T) :
    let Γ := rgPeriodLattice T.basis
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let marked (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) (U : Finset (Fin (2*d))) :=
      deriv (fun t : ℂ => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
        (fun f => if f = E then t else 0) U) 0
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑ U : Finset (Fin (2*d)),
        let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
        let ell : Finset (QuotientHexVertex Γ) → ℝ := torusFirstTreesQuotientTreeLength Γ Prod.fst
        if out.symm root ∈ U ∧
          (R ≤ ∑ j, ((support (i.2 j)).card : ℝ) ∨ L ≤ ell S) then
          ENNReal.ofReal (ρ * ‖marked i U‖ *
            Real.exp (a * ell (U.image out))) else 0) / ((i.1+1).factorial : ℝ≥0∞)) ≤
      (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-(s-2*a)*L))) *
        torusFirstTreesMovingFullFootprintRootedMass w y fast slow rB rW s η ρ out base root := by
  intro Γ support marked
  let cut₁ := ENNReal.ofReal (Real.exp (-η*R))
  let cut₂ := ENNReal.ofReal (Real.exp (-(s-2*a)*L))
  change _ ≤ (cut₁+cut₂) * _
  unfold torusFirstTreesMovingFullFootprintRootedMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply Finset.sum_le_sum
  intro U _
  let ell : Finset (QuotientHexVertex Γ) → ℝ := torusFirstTreesQuotientTreeLength Γ Prod.fst
  let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
  let size := ∑ j, ((support (i.2 j)).card : ℝ)
  have hscale : (∑ j, η * ((torusFirstTreesInputSupport (i.2 j)).card : ℝ)) = η*size :=
    (Finset.mul_sum _ _ _).symm
  rw [hscale]
  let b := ENNReal.ofReal (Real.exp (η*size))
  let W := ENNReal.ofReal (‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
      (fun _ => (ρ : ℂ)) U‖ * Real.exp (s*ell S))
  by_cases hroot : out.symm root ∈ U
  · by_cases htail : R ≤ size ∨ L ≤ ell S
    · have hcast : (U.image out).Nonempty :=
        ⟨root, out.apply_symm_apply root ▸ Finset.mem_image_of_mem _ hroot⟩
      have hlen := torusFirstTrees_quotientTreeLength_subset_le_twice Γ Prod.fst
        (U.image out) S hcast Finset.subset_union_right
      have hlen₀ : 0 ≤ ell S := by
        apply Real.sInf_nonneg
        rintro _ ⟨G, _, rfl⟩
        apply Finset.sum_nonneg
        intro e _
        induction e using Sym2.inductionOn
        exact Real.sqrt_nonneg _
      have hsize : 0 ≤ size := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hterm (t : ℝ) (ht : a * ell (U.image out) ≤ t + η*size + s*ell S) :
          ENNReal.ofReal (ρ * ‖marked i U‖ *
            Real.exp (a * ell (U.image out))) ≤ ENNReal.ofReal (Real.exp t) * b * W := by
        dsimp only [b, W]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        let M := ‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
          (fun _ => (ρ : ℂ)) U‖
        have hm : ρ * ‖marked i U‖ ≤ M :=
          torusFirstTrees_movingSiteTuple_deriv_le_saturated w y fast slow rB rW
            out i.2 (base ∘ i.2) E U ρ hρ
        calc
          _ ≤ M * Real.exp (t + η*size + s*ell S) :=
            mul_le_mul hm (Real.exp_le_exp.mpr ht) (Real.exp_nonneg _) (norm_nonneg _)
          _ = _ := by
            rw [Real.exp_add (t + η*size), Real.exp_add t]
            ring
      change (if out.symm root ∈ U ∧ (R ≤ size ∨ L ≤ ell S) then _ else 0) ≤
        (cut₁+cut₂) * b * (if out.symm root ∈ U then W else 0)
      rw [ite_eq_left ⟨hroot, htail⟩, ite_eq_left hroot]
      rcases htail with ht | ht
      · refine (hterm (-η*R) ?_).trans ?_
        · nlinarith [mul_le_mul_of_nonneg_left hlen ha,
            mul_nonneg hspatial hlen₀, mul_le_mul_of_nonneg_left ht hη]
        · gcongr
          exact le_self_add
      · refine (hterm (-(s-2*a)*L) ?_).trans ?_
        · nlinarith [mul_le_mul_of_nonneg_left hlen ha, mul_nonneg hη hsize,
            mul_le_mul_of_nonneg_left ht hspatial]
        · gcongr
          exact le_add_self
    · change (if out.symm root ∈ U ∧ (R ≤ size ∨ L ≤ ell S) then _ else 0) ≤ _
      simp [htail]
  · simp [hroot]

end TiltedIsing.Impl.RG
