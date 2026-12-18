-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingOrdinaryRate
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSaturatedDerivative
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRoot

/-! # Ordinary ultraviolet derivative rooted at its source edge -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- The source-rooted absolute derivative mass of tuples containing an
ordinary interaction input, with reserve on the entire footprint and on
the total input size (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] noncomputable def torusFirstTreesMovingSourceRootedDerivativeMass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW s η : ℝ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (edge : RGTorusEdgeOrbit T) : ℝ≥0∞ :=
  let Γ := rgPeriodLattice T.basis
  let support := torusFirstTreesInputSupport (T := T) (F := F)
  let coeff (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
    torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
  let weight (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) U :=
    Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst
      ((Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out))
  ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    if ∃ j P, i.2 j = Sum.inl P then
      (ENNReal.ofReal (Real.exp (η * ∑ j, ((support (i.2 j)).card : ℝ))) *
        ∑ U : Finset (Fin (2*d)),
          ENNReal.ofReal (‖deriv (fun t : ℂ => coeff i (fun f => if f = edge then t else 0) U) 0‖ *
            weight i U)) / ((i.1+1).factorial : ℝ≥0∞)
    else 0

/-- The source endpoint itself is a permissible root of the marked tree.
Consequently all output coordinates can be summed at once using the
unrestricted saturated tuple bound. The full spatial and input-size
reserves are kept, and the amplified ordinary activity yields the
interaction rate (the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingSourceRootedDerivative_le_of_tupleBound
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (fast slow : ℝ × ℝ → ℂ) (rB rW s v η ρ : ℝ)
    (hv : 0 < v) (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (edge : RGTorusEdgeOrbit T) (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (hroot : root ∈ rgTorusEdgeOrbitSupport edge)
    (a : RGTorusPattern T → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x)
    (G δ b K : ℝ≥0∞) (hδ : δ ≠ 0) (hδb : δ ≤ b) (hb : b ≠ ⊤)
    (hrow : ∀ x, (∑' z, k x z) ≤ G)
    (hi : ∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      a P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ δ) :
    let Γ := rgPeriodLattice T.basis
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    let A : RGTorusEdgeOrbit T → ℂ := fun _ => (ρ : ℂ)
    let E := (ENNReal.ofReal (Real.exp (2*η)) * K) *
      ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
    let B := (b + 3*E) / (1 - 4 * (G * (b + 3*E) / ENNReal.ofReal v))
    let coeff (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
      torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
    let weight (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) U :=
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst
        ((Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out))
    B ≠ ⊤ →
    (∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F),
      (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (‖coeff ⟨r,p⟩ A U‖ * weight ⟨r,p⟩ U)) ≤
        firstTreePatternTupleWeight support (torusFirstTreesCombinedActivity w y A a K) k p) →
    torusFirstTreesMovingSourceRootedDerivativeMass w y fast slow rB rW s η out base edge ≤
      (B / b / ENNReal.ofReal ρ) * δ := by
  intro Γ support A E B coeff weight hB htuple
  let marked (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) U :=
      deriv (fun t : ℂ => coeff i (fun f => if f = edge then t else 0) U) 0
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T F)
  let S := ∑' i : I, if ∃ j P, i.2 j = Sum.inl P then
    (ENNReal.ofReal (Real.exp (η * ∑ j, ((support (i.2 j)).card : ℝ))) *
      ∑ U : Finset (Fin (2*d)), ENNReal.ofReal (‖marked i U‖ * weight i U)) / ((i.1+1).factorial : ℝ≥0∞)
    else 0
  let reserve (i : I) := ENNReal.ofReal (Real.exp (η * ∑ j, ((support (i.2 j)).card : ℝ)))
  let leg (z : QuotientHexVertex Γ) : ℝ≥0∞ := if z = root then 1 else 0
  have hleg : (∑' z, leg z) ≤ 1 := by
    rw [tsum_eq_single root (fun z hz => ite_eq_right hz)]
    exact le_of_eq (ite_eq_left rfl)
  let footprint (i : I) := Finset.univ.biUnion fun j => support (i.2 j)
  let mass (i : I) := if root ∈ footprint i then
    reserve i * ∑ U : Finset (Fin (2*d)), ENNReal.ofReal (‖coeff i A U‖ * weight i U)
    else 0
  have hA (f : RGTorusEdgeOrbit T) (_ : f ∈ F) : ‖A f‖ ≤ ρ := by
    simp [A, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hrate := torusFirstTrees_movingOrdinaryMarkedSeries_le_of_interactionRate
    w y hy A ρ hρ.le hρ₁ hA a k hk leg v η hv hη G δ b K 1 hδ hδb hb (by simp) hleg hrow hi
    mass hB (by
      intro r p
      by_cases hp : root ∈ footprint ⟨r,p⟩
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
        change root ∈ support (p j) at hj
        have hn : 1 ≤ ∑ j, ∑ x ∈ support (p j), leg x := by
          have h1 : leg root = 1 := ite_eq_left rfl
          rw [← h1]
          exact (Finset.single_le_sum (fun _ _ => bot_le) hj).trans
            (Finset.single_le_sum (f := fun i => ∑ x ∈ support (p i), leg x)
              (fun _ _ => bot_le) (Finset.mem_univ j))
        dsimp only [mass, reserve]
        rw [ite_eq_left hp,
          torusFirstTrees_tupleSize_reweight support (torusFirstTreesCombinedActivity w y A a K) k η p,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left ((htuple r p).trans (le_mul_of_one_le_right bot_le hn)) bot_le
      · rw [show mass ⟨r,p⟩ = 0 from ite_eq_right hp]
        exact bot_le)
  have hle : ENNReal.ofReal ρ * S ≤ (B / b) * δ := by
    unfold S
    rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun i => ?_).trans (by simpa only [mul_one] using hrate)
    by_cases ho : ∃ j P, i.2 j = Sum.inl P
    · rw [ite_eq_left ho, ite_eq_left ho]
      by_cases hp : root ∈ footprint i
      · have hsum : ENNReal.ofReal ρ * (∑ U : Finset (Fin (2*d)),
            ENNReal.ofReal (‖marked i U‖ * weight i U)) ≤
            ∑ U : Finset (Fin (2*d)), ENNReal.ofReal (‖coeff i A U‖ * weight i U) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro U _
          rw [← ENNReal.ofReal_mul hρ.le, ← mul_assoc]
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact torusFirstTrees_movingSiteTuple_deriv_le_saturated w y fast slow rB rW
            out i.2 (fun j => base (i.2 j)) edge U ρ hρ.le
        change ENNReal.ofReal ρ * ((reserve i * ∑ U : Finset (Fin (2*d)),
          ENNReal.ofReal (‖marked i U‖ * weight i U)) / ((i.1+1).factorial : ℝ≥0∞)) ≤ _
        rw [show mass i = reserve i * ∑ U : Finset (Fin (2*d)),
          ENNReal.ofReal (‖coeff i A U‖ * weight i U) from ite_eq_left hp]
        rw [← mul_div_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal ρ) (reserve i), mul_assoc]
        exact ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left hsum (bot_le : 0 ≤ reserve i)) _
      · have hz (U : Finset (Fin (2*d))) : marked i U = 0 :=
          torusFirstTrees_movingSiteTuple_deriv_eq_zero_of_not_mem_inputFootprint w y fast slow
            rB rW out i.2 base edge root hroot hp U
        simp only [mass, ite_eq_right hp, hz, norm_zero, zero_mul, ENNReal.ofReal_zero,
          Finset.sum_const_zero, mul_zero, div_eq_mul_inv, le_rfl]
    · simp only [ite_eq_right ho, mul_zero, le_rfl]
  change S ≤ _
  calc
    S = (ENNReal.ofReal ρ)⁻¹ * (ENNReal.ofReal ρ * S) := by
      rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hρ).ne' ENNReal.ofReal_ne_top]
    _ ≤ (ENNReal.ofReal ρ)⁻¹ * ((B / b) * δ) :=
      mul_le_mul_of_nonneg_left hle bot_le
    _ = (B / b / ENNReal.ofReal ρ) * δ := by
      rw [div_eq_mul_inv (B / b)]
      ac_rfl

end TiltedIsing.Impl.RG
