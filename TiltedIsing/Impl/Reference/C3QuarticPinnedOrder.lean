-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
public import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

/-! # The physical quartic coefficient in pinned C.3 Fourier coordinates -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- The signed Fourier test of a pinned four-field coefficient. -/
noncomputable def packet7C3QuarticPinnedTest
    (c L T : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Fin 4 → Bool × Bool)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) : ℂ :=
  packet7C3QuarticLabelSign c L n hn β *
    ∫ᵛ x, packet7C3QuarticFourierPhase T n (fun i => (β i).2) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

private theorem quarticPhase_continuous (T : ℝ) (n : ℤ × ℤ) (ε : Fin 4 → Bool) :
    Continuous (packet7C3QuarticFourierPhase T n ε) := by
  unfold packet7C3QuarticFourierPhase
  apply continuous_finsetProd
  intro i _
  cases ε i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    unfold referenceDensityTorusRawFourierPhase <;> fun_prop

private theorem quarticPhase_norm (T : ℝ) (n : ℤ × ℤ) (ε : Fin 4 → Bool)
    (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    ‖packet7C3QuarticFourierPhase T n ε x‖ = 1 := by
  unfold packet7C3QuarticFourierPhase
  rw [norm_prod]
  simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one]

/-- The restored quartic probe contributes the Haar area after the
balanced labels cancel the antiperiodic restoration signs. -/
theorem packet7C3RetainedQuarticPair_eq_pinned
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℂ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) (β : Fin 4 → Bool × Bool)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    (∫ᵛ x, (basis _).coord (packet7C3QuarticSupport c L n hn)
      (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]) =
      ((a⁻¹ * ((T : ℂ)^2)⁻¹)^4 * (T : ℂ)^2) *
        packet7C3QuarticPinnedTest c L T n hn β μ := by
  let F := packet7C3QuarticFourierPhase T n (fun i => (β i).2)
  let E := packet7C3QuarticLabelSign c L n hn β
  let K := (a⁻¹ * ((T : ℂ)^2)⁻¹)^4
  have hF : (fun x => (basis _).coord (packet7C3QuarticSupport c L n hn)
      (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i))))) =
      (fun x => (K*E) * F x) := by
    funext x
    rw [packet7C3RetainedPositionProbe_quartic]
    exact (mul_assoc K E (F x)).symm
  rw [hF]
  rcases packet7C3QuarticLabelSign_zero_or_balanced c L n hn β with h | h
  · simp [E, h, packet7C3QuarticPinnedTest]
  let restoredFinite : IsFiniteMeasure (referenceUV_restoreCoefficient T μ).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T μ)
  have hint : (referenceUV_restoreCoefficient T μ).Integrable F := by
    refine Integrable.of_bound (quarticPhase_continuous T n _).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun x => (quarticPhase_norm T n _ x).le
  rw [referenceUV_pair_const_mul _ _ hint,
    packet7C3QuarticFourierPhase_restored_eq_area_mul_pinned T hT n _ h μ]
  unfold packet7C3QuarticPinnedTest
  dsimp only [E]
  ring

/-- Every positive coupling order of the actual C.3 quartic at the
transported period is a signed sum of pinned four-field Fourier tests.
The physical conversion is precisely `Δ * (g/Δ)^r`. -/
theorem packet7C3WardUVOrder_quartic_eq_pinned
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
    let S := packet7C3QuarticSupport c L n hn
    (L : ℂ)^6 * packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r Fin.elim0 Fin.elim0 S =
      ((g / (P.discriminant : ℂ))^r * (P.discriminant : ℂ)) *
        ∑ β : Fin 4 → Bool × Bool, packet7C3QuarticPinnedTest c L T n hn β
          (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r Fin.elim0 β (.inl 0)) := by
  classical
  intro s c P T S
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let hT : 0 < T := mul_pos hs hL
  let v := nativeUVTorusPotential T s hT hs
  let B := ContinuousLinearMap.mul ℝ ℂ
  let U (β : Fin 4 → Bool × Bool) :=
    nativeUVC3TopCoefficient T s hT hs top 0 M r Fin.elim0 β (.inl 0)
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv : Continuous v := (H T hT hside).continuous
  have he : ∀ x, v (-x) = v x := (H T hT hside).even
  let couplingNonempty : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
  have hRead (u : Finset (Fin (4*irDim c L))) {f : ℕ} (hf : u.card = f)
      (p : Fin f ⊕ Fin 0) :
      packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r Fin.elim0 Fin.elim0 u =
        (g / (P.discriminant : ℂ))^r *
          ∑ β : Fin f → Bool × Bool, ∫ᵛ x, (basis _).coord u
            (ExteriorAlgebra.ιMulti ℂ f
              (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i))))
            ∂[B; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β p] := by
    subst f
    have h := packet7C3WardUVOrder_eq_restoredPairings (r := r) (q := 0) G g L hL k hs hk top M
      hM htop Fin.elim0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) u p hv he
    have hc₀ : (fun i : Fin 0 => decide ((Fin.elim0 i : ℤˣ) = 1)) = Fin.elim0 :=
      Subsingleton.elim _ _
    simpa only [P, c, T, s, v, hT, a, B, hc₀, packet7C3WardRetainedTest, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul, mul_one, Nat.factorial_zero, Nat.cast_one, Complex.ofReal_inv] using h
  rw [hRead S (packet7C3QuarticSupport_card c L n hn) (.inl 0)]
  have hRow (β : Fin 4 → Bool × Bool) :
      (∫ᵛ x, (basis _).coord S (ExteriorAlgebra.ιMulti ℂ 4
          (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i))))
        ∂[B; nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β (.inl 0)]) =
      ((a⁻¹ * ((T : ℂ)^2)⁻¹)^4 * (T : ℂ)^2) * packet7C3QuarticPinnedTest c L T n hn β (U β) := by
    have hRestore : nativeUVC3TopFullCoefficient (r := r) T hT v top 0 M Fin.elim0 β (.inl 0) =
        referenceUV_restoreCoefficient T (U β) :=
      nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r) T hT s hs hv top 0 M
        Fin.elim0 β (.inl 0)
    rw [hRestore]
    have hfinite : IsFiniteMeasure (U β).variation :=
      topCoefficient_finiteVariation (r := r) T hT s hs hv top 0 M Fin.elim0 β (.inl 0)
    exact packet7C3RetainedQuarticPair_eq_pinned c L T hT a n hn β (U β)
  rw [Finset.sum_congr rfl (fun β _ => hRow β), ← Finset.mul_sum]
  have hsq : (a⁻¹)^2 = ((s^3 * P.sqrtDisc : ℝ) : ℂ) := by
    have hp : 0 ≤ s^3 * P.sqrtDisc := mul_nonneg (pow_nonneg hs.le _) P.sqrtDisc_pos.le
    simp only [a, inv_inv, ← Complex.ofReal_pow, Real.sq_sqrt hp]
  have hDisc : (P.sqrtDisc : ℂ)^2 = (P.discriminant : ℂ) := by exact_mod_cast P.sqrtDisc_sq
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hScale : (L : ℂ)^6 * ((a⁻¹ * ((T : ℂ)^2)⁻¹)^4 * (T : ℂ)^2) =
      (P.discriminant : ℂ) := by
    rw [mul_pow, show (a⁻¹)^4 = ((a⁻¹)^2)^2 by ring, hsq]
    dsimp only [T]
    push_cast
    rw [mul_pow, hDisc]
    field_simp [hs', hL']
  linear_combination ((g / (P.discriminant : ℂ))^r *
    ∑ β : Fin 4 → Bool × Bool, packet7C3QuarticPinnedTest c L T n hn β (U β)) * hScale

end TiltedIsing.Impl.Reference
