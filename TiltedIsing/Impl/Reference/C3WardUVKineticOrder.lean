-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVKineticReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # The finite-order C.3 kinetic input in pinned Fourier coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory

/-- The two orientations of the diagonal positive-chirality two-point
test, including their exterior signs. The measure is anchored at an
external field and the phase is evaluated in the dilated length units. -/
noncomputable def packet7C3UVQuadraticTest (q : ℝ × ℝ) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) : ℂ :=
  let D := fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1) - x (.inl 0)
  if β 0 = (true, true) ∧ β 1 = (true, false) then
    twoPointFourier (μ.map D) q
  else if β 0 = (true, false) ∧ β 1 = (true, true) then
    -twoPointFourier (μ.map D) (-q)
  else 0

private theorem wardAdaptedMode_reflect (T : ℝ) (n : ℤ × ℤ) :
    adaptedMode T (-n.1-1, -n.2-1) = -adaptedMode T n := by
  ext <;> simp only [adaptedMode, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring

private theorem wardPhase_neg (q x y : ℝ × ℝ) :
    twoPointFourierPhase q (x-y) = twoPointFourierPhase (-q) (y-x) := by
  unfold twoPointFourierPhase
  congr 1
  simp only [dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- Restoring the translation multiplies the anchored Fourier test by
exactly the area. The external probe factors and the physical two-point
readout remove this area and leave `a⁻² * L²/T²`. -/
theorem packet7C3WardRetainedQuadraticPair_eq_pinned
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℝ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let j := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
    let B := ContinuousLinearMap.mul ℝ ℂ
    (-(L : ℂ)^2) * (∫ᵛ y, (basis _).coord {phiIdx j false, phiIdx j true}
      (ExteriorAlgebra.ιMulti ℂ 2
        (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
      ∂[B; referenceUV_restoreCoefficient T μ]) =
      (((a : ℂ)⁻¹) ^ 2 * ((L : ℂ) / (T : ℂ))^2) * packet7C3UVQuadraticTest (adaptedMode T n) β μ := by
  intro j B
  let F (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    (basis _).coord {phiIdx j false, phiIdx j true} (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y (.inl i))))
  let D (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := y (.inl 1) - y (.inl 0)
  let Q (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    if β 0 = (true, true) ∧ β 1 = (true, false) then
      twoPointFourierPhase (adaptedMode T n) (D y)
    else if β 0 = (true, false) ∧ β 1 = (true, true) then
      -twoPointFourierPhase (-adaptedMode T n) (D y)
    else 0
  have hF (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : (-((T : ℂ)^4)) * F y = ((a : ℂ)⁻¹) ^ 2 * Q y := by
    dsimp only [F]
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    have hsuc : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
    simpa only [j, Q, D, Matrix.vecTail, Function.comp_apply, hsuc, wardPhase_neg (adaptedMode T n) (y (.inl 0)) (y (.inl 1))] using
      packet7C3RetainedPositionProbe_quadratic c L T hT a n hn (β 0) (β 1)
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
      (T : ℂ)^2 * packet7C3UVQuadraticTest (adaptedMode T n) β μ := by
    simp only [Q, packet7C3UVQuadraticTest]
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
theorem packet7C3WardUVOrder_twoPoint_eq_pinned
    {r : ℕ} (hr : 0 < r) (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius G) L)
    (hside : 1 ≤ (packet7InitialRadius G / 2)*L) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let T := s*L
    let j := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
    let S := ({phiIdx j false, phiIdx j true} : Finset (Fin (4*irDim c L)))
    (-((L : ℂ)^2)) * packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r Fin.elim0 Fin.elim0 S =
      ((g / (P.discriminant : ℂ))^r * ((s : ℂ) * (P.sqrtDisc : ℂ))) *
        ∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest (adaptedMode T n) β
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
      (((a : ℂ)⁻¹) ^ 2 * ((L : ℂ)/(T : ℂ))^2) * packet7C3UVQuadraticTest (adaptedMode T n) β (U β) := by
    have hrest : nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β (.inl 0) =
        referenceUV_restoreCoefficient T (U β) :=
      nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r) T hT s hs hv top 0 M
        Fin.elim0 β (.inl 0)
    rw [hrest]
    have hfinite : IsFiniteMeasure (U β).variation := by
      unfold U
      exact topCoefficient_finiteVariation (r := r) T hT s hs hv top 0 M Fin.elim0 β (.inl 0)
    exact packet7C3WardRetainedQuadraticPair_eq_pinned c L T hT a n hn β (U β)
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
