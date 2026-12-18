-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import all TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import all TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # Diagonal C.3 kinetic readouts in both chiralities -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory

/-- The two orientations of the diagonal fixed-chirality two-point
test, including their exterior signs. The measure is anchored at an
external field and the phase is evaluated in the dilated length units. -/
@[expose] noncomputable def packet7C3ChiralUVQuadraticTest (χ : Bool) (q : ℝ × ℝ) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) : ℂ :=
  let D := fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1) - x (.inl 0)
  if β 0 = (χ, true) ∧ β 1 = (χ, false) then
    twoPointFourier (μ.map D) q
  else if β 0 = (χ, false) ∧ β 1 = (χ, true) then
    -twoPointFourier (μ.map D) (-q)
  else 0

private theorem chiralRetainedProbe_apply (c L T : ℝ) (a : ℂ) (n : ℤ × ℤ)
    (hn : n ∈ irModes c L) (w : ℤˣ) (β : Bool × Bool) (p : Bool) (x : ℝ × ℝ) :
    packet7C3RetainedPositionProbe c L T a β x (phiIdx (irEquiv c L (⟨n, hn⟩, w)) p) =
      if decide (w = 1) = β.1 ∧ p = !β.2 then
        (if β.2 then -a⁻¹ else a⁻¹) * ((T : ℂ)^2)⁻¹ *
          Complex.exp (referenceDensityTorusRawFourierPhase T n (if β.2 then x else -x))
      else 0 := by
  classical
  unfold packet7C3RetainedPositionProbe
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, phiIdx_inj,
    EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero]
  by_cases hp : p = (!β.2)
  · simp only [hp, eq_self, and_true, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> ring
  · simp [hp]

/-- The diagonal retained two-point coordinate reads the two ordered
allocations with opposite signs. The inverse field conversion contributes
two powers of `a⁻¹` and the Fourier probes use the transported period. -/
theorem packet7C3RetainedPositionProbe_quadratic_chiral
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (w : ℤˣ) (β₀ β₁ : Bool × Bool) (x y : ℝ × ℝ) :
    let j := irEquiv c L (⟨n, hn⟩, w)
    (-((T : ℂ)^4)) * (basis _).coord {phiIdx j false, phiIdx j true}
      (ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a β₀ x) *
        ExteriorAlgebra.ι ℂ (packet7C3RetainedPositionProbe c L T a β₁ y)) =
      a⁻¹ ^ 2 *
        (if β₀ = (decide (w = 1), true) ∧ β₁ = (decide (w = 1), false) then
          twoPointFourierPhase (adaptedMode T n) (y-x)
        else if β₀ = (decide (w = 1), false) ∧ β₁ = (decide (w = 1), true) then
          -twoPointFourierPhase (adaptedMode T n) (x-y)
        else 0) := by
  intro j
  rw [nativeExteriorCoord_pair]
  dsimp only [j]
  simp only [chiralRetainedProbe_apply]
  have hT' := Complex.ofReal_ne_zero.mpr hT.ne'
  have hscale (e f : ℂ) :
      (T : ℂ)^4 * (a⁻¹ * ((T : ℂ)^2)⁻¹ * e * (a⁻¹ * ((T : ℂ)^2)⁻¹ * f)) =
        a⁻¹ ^ 2 * (e * f) := by
    field_simp
  rcases β₀ with ⟨w₀, b₀⟩
  rcases β₁ with ⟨w₁, b₁⟩
  generalize decide (w = 1) = chirality
  cases chirality <;> cases w₀ <;> cases w₁ <;> cases b₀ <;> cases b₁ <;>
    simp [← rawPhase_mul_opposite]
  all_goals first
    | (linear_combination (norm := ring_nf) hscale
        (Complex.exp (referenceDensityTorusRawFourierPhase T n y))
        (Complex.exp (referenceDensityTorusRawFourierPhase T n (-x))); done)
    | linear_combination (norm := ring_nf) hscale
        (Complex.exp (referenceDensityTorusRawFourierPhase T n x))
        (Complex.exp (referenceDensityTorusRawFourierPhase T n (-y)))

/-- Restoring the translation multiplies the anchored Fourier test by
exactly the area. The external probe factors and the physical two-point
readout remove this area and leave `a⁻² * L²/T²`. -/
theorem packet7C3WardRetainedQuadraticPair_eq_pinned_chiral
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℝ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let j := irEquiv c L (⟨n, hn⟩, w)
    let B := ContinuousLinearMap.mul ℝ ℂ
    (-(L : ℂ)^2) * (∫ᵛ y, (basis _).coord {phiIdx j false, phiIdx j true}
      (ExteriorAlgebra.ιMulti ℂ 2
        (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
      ∂[B; referenceUV_restoreCoefficient T μ]) =
      (((a : ℂ)⁻¹) ^ 2 * ((L : ℂ) / (T : ℂ))^2) * packet7C3ChiralUVQuadraticTest (decide (w = 1)) (adaptedMode T n) β μ := by
  intro j B
  let F (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    (basis _).coord {phiIdx j false, phiIdx j true} (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
  let D (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := y (.inl 1) - y (.inl 0)
  let Q (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    if β 0 = (decide (w = 1), true) ∧ β 1 = (decide (w = 1), false) then
      twoPointFourierPhase (adaptedMode T n) (D y)
    else if β 0 = (decide (w = 1), false) ∧ β 1 = (decide (w = 1), true) then
      -twoPointFourierPhase (-adaptedMode T n) (D y)
    else 0
  have hF (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : (-((T : ℂ)^4)) * F y = ((a : ℂ)⁻¹) ^ 2 * Q y := by
    dsimp only [F]
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    have hsuc : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
    simpa only [j, Q, D, Matrix.vecTail, Function.comp_apply, hsuc, wardPhase_neg (adaptedMode T n) (y (.inl 0)) (y (.inl 1))] using
      packet7C3RetainedPositionProbe_quadratic_chiral c L T hT a n hn w (β 0) (β 1)
        (y (.inl 0)) (y (.inl 1))
  have hScale :
      (-((T : ℂ)^4)) * (∫ᵛ y, F y ∂[B; referenceUV_restoreCoefficient T μ]) =
      ((a : ℂ)⁻¹) ^ 2 * (∫ᵛ y, Q y ∂[B; referenceUV_restoreCoefficient T μ]) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_inv,
      ← Complex.ofReal_pow, ← Complex.real_smul, ← Complex.real_smul,
      ← VectorMeasure.integral_fun_smul, ← VectorMeasure.integral_fun_smul]
    apply congrArg (fun (f : (Fin 2 ⊕ Fin 0 → ℝ × ℝ) → ℂ) =>
      ∫ᵛ y, f y ∂[B; referenceUV_restoreCoefficient T μ])
    funext y
    simpa only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv] using hF y
  have hQ :
      (∫ᵛ y, Q y ∂[B; referenceUV_restoreCoefficient T μ]) =
      (T : ℂ)^2 * packet7C3ChiralUVQuadraticTest (decide (w = 1)) (adaptedMode T n) β μ := by
    simp only [Q, packet7C3ChiralUVQuadraticTest]
    split_ifs
    · exact restoredTwoPointFourier_eq_area_mul_pinned T hT n μ
    · let m := (-n.1-1, -n.2-1)
      have h := restoredTwoPointFourier_eq_area_mul_pinned T hT m μ
      change (∫ᵛ y, twoPointFourierPhase (adaptedMode T m) (D y)
        ∂[B; referenceUV_restoreCoefficient T μ]) = _ at h
      rw [show adaptedMode T m = -adaptedMode T n from wardAdaptedMode_reflect T n] at h
      change (∫ᵛ y, (-(fun y => twoPointFourierPhase (-adaptedMode T n) (D y))) y
        ∂[B; referenceUV_restoreCoefficient T μ]) = _
      rw [VectorMeasure.integral_neg, h, mul_neg]
    · simp
  have hT' := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [hQ] at hScale
  change (-((L : ℂ)^2)) * (∫ᵛ y, F y ∂[B; referenceUV_restoreCoefficient T μ]) = _
  apply mul_left_cancel₀ (a := (T : ℂ)^4) (pow_ne_zero _ hT')
  calc
    _ = (L : ℂ)^2 * ((-((T : ℂ)^4)) *
        (∫ᵛ y, F y ∂[B; referenceUV_restoreCoefficient T μ])) := by ring
    _ = _ := by
      rw [hScale]
      field_simp

/-- Each positive coupling order of the actual C.3 ordinary UV action
in the diagonal two-point readout is the sum of the corresponding
anchored measures. The period is `s*L` and the surviving conversion
factor in the original units is `s * √Δ`. -/
theorem packet7C3WardUVOrder_twoPoint_eq_pinned_chiral
    {r : ℕ} (hr : 0 < r) (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius G) L) (w : ℤˣ)
    (hside : 1 ≤ (packet7InitialRadius G / 2)*L) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let T := s*L
    let j := irEquiv c L (⟨n, hn⟩, w)
    let S := ({phiIdx j false, phiIdx j true} : Finset (Fin (4*irDim c L)))
    (-((L : ℂ)^2)) * packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r Fin.elim0 Fin.elim0 S =
      ((g / (P.discriminant : ℂ))^r * ((s : ℂ) * (P.sqrtDisc : ℂ))) *
        ∑ β : Fin 2 → Bool × Bool, packet7C3ChiralUVQuadraticTest (decide (w = 1)) (adaptedMode T n) β
          (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r Fin.elim0 β (.inl 0)) := by
  classical
  intro s c P T j S
  let a : ℝ := (Real.sqrt (s^3 * P.sqrtDisc))⁻¹
  let hT : 0 < T := mul_pos hs hL
  let v := nativeUVTorusPotential T s hT hs
  let B := ContinuousLinearMap.mul ℝ ℂ
  let U (β : Fin 2 → Bool × Bool) :=
    nativeUVC3TopCoefficient T s hT hs top 0 M r Fin.elim0 β (.inl 0)
  have hcard : S.card = 2 := Finset.card_pair (phiIdx_false_lt_true j).ne
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv : Continuous v := (H T hT hside).continuous
  have he : ∀ x, v (-x) = v x := (H T hT hside).even
  let couplingNonempty : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
  have hRead (u : Finset (Fin (4*irDim c L))) {f : ℕ} (hf : u.card = f)
      (p : Fin f ⊕ Fin 0) :
      packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r Fin.elim0 Fin.elim0 u =
        (g / (P.discriminant : ℂ))^r *
          ∑ β : Fin f → Bool × Bool, ∫ᵛ y, (basis _).coord u
            (ExteriorAlgebra.ιMulti ℂ f
              (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
            ∂[B; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β p] := by
    subst f
    have h := packet7C3WardUVOrder_eq_restoredPairings (r := r) (q := 0) G g L hL k hs hk top M
      hM htop Fin.elim0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) u p hv he
    have hc₀ : (fun i : Fin 0 => decide ((Fin.elim0 i : ℤˣ) = 1)) = Fin.elim0 :=
      Subsingleton.elim _ _
    simpa only [P, c, T, s, v, hT, a, B, hc₀, packet7C3WardRetainedTest, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul, mul_one, Nat.factorial_zero, Nat.cast_one, Complex.ofReal_inv] using h
  rw [hRead S hcard (.inl 0)]
  rw [mul_left_comm, Finset.mul_sum]
  have hRow (β : Fin 2 → Bool × Bool) :
      (-((L : ℂ)^2)) * (∫ᵛ y, (basis _).coord S
        (ExteriorAlgebra.ιMulti ℂ 2
          (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
        ∂[B; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β (.inl 0)]) =
      (((a : ℂ)⁻¹) ^ 2 * ((L : ℂ)/(T : ℂ))^2) * packet7C3ChiralUVQuadraticTest (decide (w = 1)) (adaptedMode T n) β (U β) := by
    have hrest : nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β (.inl 0) =
        referenceUV_restoreCoefficient T (U β) :=
      nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r) T hT s hs hv top 0 M
        Fin.elim0 β (.inl 0)
    rw [hrest]
    have hfinite : IsFiniteMeasure (U β).variation := by
      unfold U
      exact topCoefficient_finiteVariation (r := r) T hT s hs hv top 0 M Fin.elim0 β (.inl 0)
    exact packet7C3WardRetainedQuadraticPair_eq_pinned_chiral c L T hT a n hn w β (U β)
  rw [Finset.sum_congr rfl (fun β _ => hRow β), ← Finset.mul_sum, ← mul_assoc]
  congr 2
  have hsq : ((a : ℂ)⁻¹)^2 = ((s^3 * P.sqrtDisc : ℝ) : ℂ) := by
    have hp : 0 ≤ s^3 * P.sqrtDisc := mul_nonneg (pow_nonneg hs.le _) P.sqrtDisc_pos.le
    simp only [a, Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow, Real.sq_sqrt hp]
  rw [hsq]
  have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
  have hL' := Complex.ofReal_ne_zero.mpr hL.ne'
  change ((s^3 * P.sqrtDisc : ℝ) : ℂ) * ((L : ℂ) / ((s*L : ℝ) : ℂ))^2 = _
  push_cast
  field_simp

end TiltedIsing.Impl.Reference
