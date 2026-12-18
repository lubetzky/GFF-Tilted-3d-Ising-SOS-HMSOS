-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDisplacementPrimitiveReduction

/-! # The finite-volume exponential displacement inequality

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. Horizontal conditioning changes the constant on a
compact positive slope range. The group-size rescaling changes the rate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped ENNReal

/-- The actual finite-volume exponential displacement inequality. -/
def InterfaceFiniteDisplacementTailStatement : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ N : ℕ, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+),
        N ≤ (n : ℕ) →
        (((((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ)),
          ((((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ))) ∈ K →
        ∀ r : ℕ, 1 ≤ r → 2 * r ≤ (n : ℕ) →
          interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n
            (interfacePhysicalDisplacementEvent r) ≤
              ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)

private theorem interfaceTailBound_rescale
    (β C c : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (r s : ℕ) (hrs : r ≤ 4 * s) :
    interfacePhysicalDisplacementTailBound β C c s ≤
      interfacePhysicalDisplacementTailBound β C (c / 4) r := by
  have hrs' : (r : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hrs
  let B := interfaceHistoryBudget β
  have hB : 0 ≤ B := interfaceHistoryBudget_nonneg β
  have hmax : max B (r : ℝ) ≤ 4 * max B (s : ℝ) := by
    have h₁ := le_max_left B (s : ℝ)
    have h₂ := le_max_right B (s : ℝ)
    exact max_le (by linarith) (by linarith)
  unfold interfacePhysicalDisplacementTailBound
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hrs'
      (show 0 ≤ (c / 4) * β ^ ((2 : ℝ) / 5) from
        mul_nonneg (div_nonneg hc (by norm_num)) (Real.rpow_nonneg hβ _))
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    change -c * max B (s : ℝ) ≤ -(c / 4) * max B (r : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hmax (show 0 ≤ c / 4 by positivity)]

/-- The primitive group tail implies the required finite-volume physical
tail after horizontal conditioning (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceFiniteDisplacementTail_of_primitiveGroups
    (hGroup : InterfaceActualPrimitiveGroupTailStatement) : InterfaceFiniteDisplacementTailStatement := by
  intro C₀ U K hK
  obtain ⟨C, c, βG, hC, hc, _, hGroupAt⟩ := hGroup U K hK
  obtain ⟨βP, _, hPalmAt⟩ := interfaceDisplacement_finite_le_primitiveGroup U
  have hcompact : IsCompact ((fun z : ℝ × ℝ => z.1 + z.2) '' K) :=
    hK.1.image (continuous_fst.add continuous_snd)
  obtain ⟨D, hD⟩ := hcompact.bddAbove
  let A := max 1 (1 + D)
  have hA : 0 < A := one_pos.trans_le (le_max_left _ _)
  refine ⟨A * C, c / 4, max 1 (max βG βP), mul_pos hA hC, by positivity, le_max_left _ _, ?_⟩
  intro β hβ
  have hβG : βG ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβP : βP ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hβnonneg : 0 ≤ β := zero_le_one.trans ((le_max_left _ _).trans hβ)
  obtain ⟨N, hN⟩ := hGroupAt β hβG
  refine ⟨max 3 N, ?_⟩
  intro θ₁ θ₂ Θ n hn hKratio r hr hrn
  have hn₃ : 3 ≤ (n : ℕ) := (le_max_left _ _).trans hn
  let s := (r + 3) / 4
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hrs : r ≤ 4 * s := by dsimp [s]; omega
  have hPrimitive := hN n (Θ n).1 (Θ n).2 ((le_max_right _ _).trans hn) hKratio hn₃
    (quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex 0)) s hs
  let faceMass : ℝ := ((n : ℕ) : ℝ) ^ 2 /
    ((n : ℕ) * ((n : ℕ) + ((Θ n).1 : ℕ) + ((Θ n).2 : ℕ)) : ℕ)
  have hnpos : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hFacePos : 0 < faceMass := by dsimp [faceMass]; positivity
  have hRatio : faceMass⁻¹ =
      1 + (((Θ n).1 : ℕ) : ℝ) / ((n : ℕ) : ℝ) +
        (((Θ n).2 : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by
    dsimp [faceMass]
    push_cast
    rw [inv_div]
    field_simp
    <;> ring
  have hFactorReal : faceMass⁻¹ ≤ A := by
    rw [hRatio]
    have hle := hD (Set.mem_image_of_mem (fun z : ℝ × ℝ => z.1 + z.2) hKratio)
    apply le_trans _ (le_max_right _ _)
    dsimp at hle
    linarith
  have hFactor : (ENNReal.ofReal faceMass)⁻¹ ≤ ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_inv_of_pos hFacePos]
    exact ENNReal.ofReal_le_ofReal hFactorReal
  refine (hPalmAt β hβP θ₁ θ₂ Θ n hn₃ r hr hrn).trans ?_
  have hTail := hPrimitive.trans (ENNReal.ofReal_le_ofReal
    (interfaceTailBound_rescale β C c hβnonneg hC.le hc.le r s hrs))
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C (c / 4) r) :=
      mul_le_mul' hFactor hTail
    _ = ENNReal.ofReal (interfacePhysicalDisplacementTailBound β (A * C) (c / 4) r) := by
      rw [← ENNReal.ofReal_mul hA.le]
      congr 1
      unfold interfacePhysicalDisplacementTailBound
      ring

/-! ## Statement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The premise of
`interfaceFiniteDisplacementTail_of_primitiveGroups` is the exact
primitive-group bound on the actual history law. Compact slopes bound
the Palm factor, and the pointwise periodic geometry compares the origin
displacement to a group of size at least `ceil(r / 4)`. The conclusion
is the source two-term tail uniformly at positive integer radii
`2r ≤ n`, at large temperature parameter and torus side.
-/

end TiltedIsing.Impl.Transfer
end
