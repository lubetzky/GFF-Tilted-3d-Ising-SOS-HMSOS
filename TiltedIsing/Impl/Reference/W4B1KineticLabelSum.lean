-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4B1PlaneKineticFourier
public import TiltedIsing.Impl.Reference.W4B1DegreeTwo
public import TiltedIsing.Impl.Reference.W4B1Selected
public import TiltedIsing.Impl.Reference.SelectedCenteredKineticPairing
public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
public import TiltedIsing.Impl.Reference.W4B1KineticGeometry
import Mathlib.Tactic

/-! # The plane kinetic labels of the selected seed on neutral words (B1, degree two)

The two kinetic labels of the depth-zero seed words carry the measure `-(1+z)⁻¹ • kin w`, where
`kin w` is the density `shellInverseFourierInterpolation` of the shell multiplier
`nativeCenteredKineticSymbol`, pushed by `nativeCenteredKineticPositions`.  By Fourier inversion
(`planeInverseFourier_integrable_and_pairing`), the canonical Fourier test of `kin w` is the
multiplier at the second momentum.  On the quadratic labels of the oriented flavour the colour
match singles out one chirality and one permutation, and the plane label sum becomes
`-(1+z)⁻¹ z` times the linear dispersion. -/

public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The kinetic shell multiplier is smooth. -/
theorem contDiff_kineticMultiplier (P : GMT20Parameters) (c₀ z : ℂ) (w : ℤˣ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => c₀ * nativeCenteredKineticSymbol P 2 0 z w q) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (P.irCutoff (2 * 2) 0 q : ℂ)) :=
    P.contDiff_irCutoff_complex (2 * 2) (by norm_num) 0
  unfold nativeCenteredKineticSymbol
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact contDiff_const.mul (hc.mul ((h1.mul contDiff_const).add (h2.mul contDiff_const)))

/-- The kinetic shell multiplier has compact support. -/
theorem hasCompactSupport_kineticMultiplier (P : GMT20Parameters) (c₀ z : ℂ) (w : ℤˣ) :
    HasCompactSupport (fun q : ℝ × ℝ => c₀ * nativeCenteredKineticSymbol P 2 0 z w q) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 4) fun q hq => ?_
  have hq' : 4 < ‖q‖ := by simpa [mem_closedBall_zero_iff] using hq
  have hn : ‖q‖ ≤ planeNorm q := by
    unfold planeNorm
    refine max_le ?_ ?_
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg q.2])
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg q.1])
  have h0 : P.irCutoff (2 * 2) 0 q = 0 := by
    unfold irCutoff irProfile
    apply P.chi.eq_zero
    rw [le_div_iff₀ (by norm_num)]
    simp only [pow_zero, one_mul]
    linarith
  simp only [nativeCenteredKineticSymbol, h0, Complex.ofReal_zero, zero_mul, mul_zero]

theorem measurable_nativeCenteredKineticPositions : Measurable nativeCenteredKineticPositions := by
  apply Measurable.of_eval
  intro i
  rcases i with i | i
  · fin_cases i
    · exact measurable_const
    · exact measurable_neg
  · exact Fin.elim0 i

/-- The canonical Fourier test of the plane kinetic density is the multiplier at the momentum of
the second slot: Fourier inversion of `shellInverseFourierInterpolation`. -/
theorem kineticPhase_integral (G : AdaptedInfraredCutoffData) (c₀ z : ℂ) (w : ℤˣ)
    (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    ∫ᵛ y, planeOrdinaryPhase G β p y ∂[ContinuousLinearMap.mul ℝ ℂ;
      (volume.withDensityᵥ (shellInverseFourierInterpolation
        (fun q => c₀ * nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z w q))).map
          nativeCenteredKineticPositions] =
      c₀ * nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z w
        ((packet7InitialRadius G / 2)⁻¹ •
          (packet7C3Parameters G).chartInv (jetLabelSign (β 1) • p 1)) := by
  obtain ⟨hint, hpair⟩ := planeInverseFourier_integrable_and_pairing
    (contDiff_kineticMultiplier (packet7C3Parameters G) c₀ z w)
    (hasCompactSupport_kineticMultiplier (packet7C3Parameters G) c₀ z w)
  rw [referenceUV_pair_projectedDensity volume _ hint nativeCenteredKineticPositions
    measurable_nativeCenteredKineticPositions (planeOrdinaryPhase G β p)
    (measurable_planeOrdinaryPhase G β p) 1 (norm_planeOrdinaryPhase_le G β p)]
  set P₁ : ℝ × ℝ := (packet7InitialRadius G / 2)⁻¹ •
    (packet7C3Parameters G).chartInv (jetLabelSign (β 1) • p 1) with hP₁
  have h := hpair (-P₁)
  rw [neg_neg] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only []
  congr 1
  have hx0 : nativeCenteredKineticPositions x (Sum.inl 0) = 0 := rfl
  have hx1 : nativeCenteredKineticPositions x (Sum.inl 1) = -x := rfl
  unfold planeOrdinaryPhase
  rw [Fin.prod_univ_two, hx0, hx1]
  have h0 : o4WardSamplingPhase ((packet7InitialRadius G / 2)⁻¹ •
      (packet7C3Parameters G).chartInv (jetLabelSign (β 0) • p 0)) 0 = 1 := by
    simp [o4WardSamplingPhase, momentumPairing]
  rw [h0, one_mul]
  unfold o4WardSamplingPhase
  congr 2
  simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- The kinetic measure has finite variation. -/
theorem kineticMeasure_isFiniteMeasure (G : AdaptedInfraredCutoffData) (c₀ z : ℂ) (w : ℤˣ) :
    IsFiniteMeasure ((volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => c₀ * nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z w q))).map
        nativeCenteredKineticPositions).variation := by
  obtain ⟨hint, -⟩ := planeInverseFourier_integrable_and_pairing
    (contDiff_kineticMultiplier (packet7C3Parameters G) c₀ z w)
    (hasCompactSupport_kineticMultiplier (packet7C3Parameters G) c₀ z w)
  have : IsFiniteMeasure (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => c₀ * nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z w q))).variation := by
    rw [Measure.variation_withDensityᵥ hint]
    refine ⟨?_⟩
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      hasFiniteIntegral_iff_enorm.mp hint.2
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

/-- The constant `a² t³` of the kinetic multiplier of the selected seed words, with
`a = (√(t³ √Δ))⁻¹` and `t = (c/2)`. -/
@[expose] noncomputable def kineticMultiplierConst (G : AdaptedInfraredCutoffData) : ℂ :=
  ((((Real.sqrt ((packet7InitialRadius G / 2) ^ 3 * (packet7C3Parameters G).sqrtDisc) : ℝ) : ℂ))⁻¹) ^ 2 *
    ((packet7InitialRadius G / 2 : ℝ) : ℂ) ^ 3

/-- The kinetic measure of the selected seed words: the plane kinetic density pushed by
`nativeCenteredKineticPositions`. -/
@[expose] noncomputable def kineticSeedMeasure (G : AdaptedInfraredCutoffData) (z : ℂ) (w : ℤˣ) :
    VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  (volume.withDensityᵥ (shellInverseFourierInterpolation
    (fun q => kineticMultiplierConst G * nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0
      z w q))).map nativeCenteredKineticPositions

open Classical in
/-- The plane label term of a kinetic label of the depth-zero seed words: the signed permutation
sum of the multiplier at the plane momentum of the second slot, on the permutations that match the
colours of the label. -/
theorem planeLabelTerm_kinetic (G : AdaptedInfraredCutoffData) (z γ : ℂ)
    (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : ℤˣ) (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    planeLabelTerm G nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
        (nativeCenteredZeroMeasure z γ Uo (kineticSeedMeasure G z)) 2 (Sum.inr w) β p =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        (if (fun x => planeColourOfLabel G (β (π x))) = nativeCenteredZeroColors (Sum.inr w) then
          -(1 + z)⁻¹ * (kineticMultiplierConst G *
            nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z w
              ((packet7InitialRadius G / 2)⁻¹ •
                (packet7C3Parameters G).chartInv (jetLabelSign (β (π 1)) • p (π 1))))
        else 0) := by
  rw [planeLabelTerm_eq_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hmeas : nativeCenteredZeroMeasure z γ Uo (kineticSeedMeasure G z) (Sum.inr w) =
      (-(1 + z)⁻¹) • kineticSeedMeasure G z w := rfl
  have hh : nativeCenteredZeroDegree (Sum.inr w : NativeCenteredZeroIndex) = 2 := rfl
  unfold planePermLeaf planeColourLeaf
  rw [dite_eq_left hh]
  split_ifs with h1 h2 h2
  · congr 1
    rw [hmeas]
    refine (planeLatticeLeaf_nil_eq G (f := 2) _ (β ∘ π) (p ∘ π)).trans ?_
    have hfinK : IsFiniteMeasure (kineticSeedMeasure G z w).variation :=
      kineticMeasure_isFiniteMeasure G (kineticMultiplierConst G) z w
    refine (integral_complex_smul_vectorMeasure (kineticSeedMeasure G z w) _ _
      (measurable_planeOrdinaryPhase G (β ∘ π) (p ∘ π))
      (norm_planeOrdinaryPhase_le G (β ∘ π) (p ∘ π))).trans ?_
    rw [show ∫ᵛ y, planeOrdinaryPhase G (β ∘ π) (p ∘ π) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; kineticSeedMeasure G z w] = _ from
      kineticPhase_integral G (kineticMultiplierConst G) z w (β ∘ π) (p ∘ π)]
    rfl
  · exact absurd (funext fun x => h1 x) h2
  · exact absurd (fun x => congrFun h2 x) h1
  · simp

private theorem perm_fin_two (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π
  decide

private theorem decide_units_eq_iff (a b : ℤˣ) : decide (a = 1) = decide (b = 1) ↔ a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp

private theorem units_iff_one (a b : ℤˣ) : ((a = 1 ↔ 1 = b) ↔ a = b) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp

private theorem units_iff_one' (a b : ℤˣ) : ((a = 1 ↔ b = 1) ↔ a = b) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp

private theorem one_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide

/-- On the quadratic labels of a flavour, a kinetic label matches the colours exactly for the
swap and the oriented chirality of the flavour. -/
theorem colourMatch_quadratic (G : AdaptedInfraredCutoffData) (w : Fin 2) (w' : ℤˣ)
    (π : Equiv.Perm (Fin 2)) :
    ((fun x => planeColourOfLabel G (jetQuadraticLabels w (π x))) =
        nativeCenteredZeroColors (Sum.inr w')) ↔
      (π = Equiv.swap 0 1 ∧ w' = packet7C3Chirality (referenceLatticeOrientedFlavor G w)) := by
  rcases perm_fin_two π with rfl | rfl
  · show ((fun x => planeColourOfLabel G (jetQuadraticLabels w ((1 : Equiv.Perm (Fin 2)) x))) =
      fun l : Fin 2 => (decide (w' = 1), decide (l = 0))) ↔ _
    rw [funext_iff, Fin.forall_fin_two]
    simp [jetQuadraticLabels, planeColourOfLabel_black, nativeCenteredZeroColors, one_ne_swap]
  · show ((fun x => planeColourOfLabel G (jetQuadraticLabels w (Equiv.swap (0 : Fin 2) 1 x))) =
      fun l : Fin 2 => (decide (w' = 1), decide (l = 0))) ↔ _
    rw [funext_iff, Fin.forall_fin_two]
    simp [jetQuadraticLabels, planeColourOfLabel_black, planeColourOfLabel_white,
      nativeCenteredZeroColors, decide_units_eq_iff, units_iff_one, units_iff_one', eq_comm]

/-- On the reversed quadratic labels of a flavour, a kinetic label matches the colours exactly for
the identity and the oriented chirality of the flavour. -/
theorem colourMatch_quadratic_swapped (G : AdaptedInfraredCutoffData) (w : Fin 2) (w' : ℤˣ)
    (π : Equiv.Perm (Fin 2)) :
    ((fun x => planeColourOfLabel G (![jetWhiteLabel w, jetBlackLabel w] (π x))) =
        nativeCenteredZeroColors (Sum.inr w')) ↔
      (π = 1 ∧ w' = packet7C3Chirality (referenceLatticeOrientedFlavor G w)) := by
  rcases perm_fin_two π with rfl | rfl
  · show ((fun x => planeColourOfLabel G (![jetWhiteLabel w, jetBlackLabel w]
      ((1 : Equiv.Perm (Fin 2)) x))) =
      fun l : Fin 2 => (decide (w' = 1), decide (l = 0))) ↔ _
    rw [funext_iff, Fin.forall_fin_two]
    simp [planeColourOfLabel_black, planeColourOfLabel_white, units_iff_one, units_iff_one',
      eq_comm]
  · show ((fun x => planeColourOfLabel G (![jetWhiteLabel w, jetBlackLabel w]
      (Equiv.swap (0 : Fin 2) 1 x))) =
      fun l : Fin 2 => (decide (w' = 1), decide (l = 0))) ↔ _
    rw [funext_iff, Fin.forall_fin_two]
    simp [planeColourOfLabel_black, planeColourOfLabel_white, nativeCenteredZeroColors]

private theorem kinetic_algebra (t s z ζi om χ1 χ2 : ℂ) (ht : t ≠ 0) (hs : s ≠ 0) :
    (t * s) * (-1 * (-ζi * (((t ^ 3 * s)⁻¹) * t ^ 3 *
      (1 * ((t⁻¹ * χ1) * (z * Complex.I * s) + (t⁻¹ * χ2) * (-z * om * s)))))) =
      -(ζi * (z * (s * (-Complex.I * χ1 + om * χ2)))) := by
  field_simp
  ring

/-- The value of the kinetic multiplier at the plane momentum of a lattice momentum in the strict
disc: the product of the physical factor, the multiplier constant and the multiplier is `z` times
minus the linear dispersion. -/
theorem kineticMultiplier_value (G : AdaptedInfraredCutoffData) (z : ℂ) (w : Fin 2) (p₀ : ℝ × ℝ)
    (hp : momentumNorm (G.A p₀) < 2 * infraredScale G.shell 0) :
    (packet7C3SeedPhysicalFactor G 2 : ℂ) * (kineticMultiplierConst G *
      nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z
        (packet7C3Chirality (referenceLatticeOrientedFlavor G w))
        ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv p₀)) =
      -(z * linearDispersion G.shell w p₀) := by
  set Q := packet7C3Parameters G with hQ
  set om := packet7C3Chirality (referenceLatticeOrientedFlavor G w) with hom
  have hsd : 0 < Q.sqrtDisc := Q.sqrtDisc_pos
  have ht : 0 < packet7InitialRadius G / 2 := packet7C3PositionScale_pos G
  have hcut := kineticCutoff_eq_one G p₀ hp
  have hdisp : linearDispersion G.shell w p₀ =
      (Q.sqrtDisc : ℂ) * (-Complex.I * (Q.chartInv p₀).1 + ((om : ℤ) : ℂ) * (Q.chartInv p₀).2) := by
    rw [← dispersion_orientedChirality_eq G w p₀, ← hom, ← Q.dispersion_chart om (Q.chartInv p₀),
      Q.chart_chartInv]
  rw [packet7C3SeedPhysicalFactor_two G, hdisp]
  unfold kineticMultiplierConst nativeCenteredKineticSymbol
  rw [hcut]
  have hx : ((packet7InitialRadius G / 2) ^ 3 * Q.sqrtDisc) ≥ 0 := by positivity
  have hsq : ((((Real.sqrt ((packet7InitialRadius G / 2) ^ 3 * Q.sqrtDisc) : ℝ) : ℂ))⁻¹) ^ 2 =
      ((((packet7InitialRadius G / 2) : ℝ) : ℂ) ^ 3 * (Q.sqrtDisc : ℂ))⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hx]
    push_cast
    rfl
  rw [hsq]
  have h1 := kinetic_algebra ((packet7InitialRadius G / 2 : ℝ) : ℂ) (Q.sqrtDisc : ℂ) z 1 ((om : ℤ) : ℂ)
    (Q.chartInv p₀).1 (Q.chartInv p₀).2 (by exact_mod_cast ht.ne') (by exact_mod_cast hsd.ne')
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_inv]
  simp only [← hQ]
  push_cast at h1 ⊢
  linear_combination h1

open Classical in
/-- **The kinetic label sum on the quadratic labels.**  At the diagonal pair of a flavour in the
strict disc, the sum over the two kinetic labels of the physical factor times the plane label term
is `-(1+z)⁻¹ z` times the linear dispersion. -/
theorem kineticLabelSum_quadratic (G : AdaptedInfraredCutoffData) (z γ : ℂ)
    (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (p₀ : ℝ × ℝ) (hp : momentumNorm (G.A p₀) < 2 * infraredScale G.shell 0) :
    ∑ w' : ℤˣ, (packet7C3SeedPhysicalFactor G 2 : ℂ) *
        planeLabelTerm G nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure z γ Uo (kineticSeedMeasure G z)) 2 (Sum.inr w')
          (jetQuadraticLabels w) (fun _ => p₀) =
      -((1 + z)⁻¹ * (z * linearDispersion G.shell w p₀)) := by
  set om := packet7C3Chirality (referenceLatticeOrientedFlavor G w) with hom
  rw [Finset.sum_eq_single om]
  · rw [planeLabelTerm_kinetic, Finset.sum_eq_single (Equiv.swap 0 1)]
    · rw [if_pos ((colourMatch_quadratic G w om _).mpr ⟨rfl, rfl⟩)]
      have hs : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤˣ) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      have h1 : jetLabelSign (jetQuadraticLabels w 0) = 1 := by
        simp [jetQuadraticLabels, jetBlackLabel, jetLabelSign]
      have h2 := kineticMultiplier_value G z w p₀ hp
      rw [← hom] at h2
      simp only [Equiv.swap_apply_right, h1, hs, one_smul]
      calc _ = -(1 + z)⁻¹ * (-1 : ℂ) * ((packet7C3SeedPhysicalFactor G 2 : ℂ) * (kineticMultiplierConst G *
            nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z om
              ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv p₀))) := by
            simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring
        _ = _ := by rw [h2]; ring
    · intro π _ hπ
      rw [if_neg (fun h => hπ ((colourMatch_quadratic G w om π).mp h).1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w' _ hw'
    rw [planeLabelTerm_kinetic, Finset.sum_eq_zero, mul_zero]
    intro π _
    rw [if_neg (fun h => hw' ((colourMatch_quadratic G w w' π).mp h).2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
/-- The kinetic label sum on the reversed quadratic labels is the negative of that on the
quadratic labels. -/
theorem kineticLabelSum_quadratic_swapped (G : AdaptedInfraredCutoffData) (z γ : ℂ)
    (Uo : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (p₀ : ℝ × ℝ) (hp : momentumNorm (G.A p₀) < 2 * infraredScale G.shell 0) :
    ∑ w' : ℤˣ, (packet7C3SeedPhysicalFactor G 2 : ℂ) *
        planeLabelTerm G nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
          (nativeCenteredZeroMeasure z γ Uo (kineticSeedMeasure G z)) 2 (Sum.inr w')
          ![jetWhiteLabel w, jetBlackLabel w] (fun _ => p₀) =
      (1 + z)⁻¹ * (z * linearDispersion G.shell w p₀) := by
  set om := packet7C3Chirality (referenceLatticeOrientedFlavor G w) with hom
  rw [Finset.sum_eq_single om]
  · rw [planeLabelTerm_kinetic, Finset.sum_eq_single (1 : Equiv.Perm (Fin 2))]
    · rw [if_pos ((colourMatch_quadratic_swapped G w om _).mpr ⟨rfl, rfl⟩)]
      have h1 : jetLabelSign (![jetWhiteLabel w, jetBlackLabel w] 1) = 1 := by
        simp [jetBlackLabel, jetLabelSign]
      have h2 := kineticMultiplier_value G z w p₀ hp
      rw [← hom] at h2
      simp only [Equiv.Perm.coe_one, id_eq, h1, one_smul, Equiv.Perm.sign_one, Units.val_one,
        Int.cast_one, one_mul]
      calc _ = -(1 + z)⁻¹ * ((packet7C3SeedPhysicalFactor G 2 : ℂ) * (kineticMultiplierConst G *
            nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0 z om
              ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv p₀))) := by
            ring
        _ = _ := by rw [h2]; ring
    · intro π _ hπ
      rw [if_neg (fun h => hπ ((colourMatch_quadratic_swapped G w om π).mp h).1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w' _ hw'
    rw [planeLabelTerm_kinetic, Finset.sum_eq_zero, mul_zero]
    intro π _
    rw [if_neg (fun h => hw' ((colourMatch_quadratic_swapped G w w' π).mp h).2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end TiltedIsing.Impl.Reference.Packet7R1
