-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingRootedColumns

/-! # The mixed signed limit at a receiving depth -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

universe u

private theorem weightedRetainedMass_enorm {P : Type*} (f : Finset P) (x : P → ℂ) (a : ℂ) :
    ‖∑ p ∈ f, ‖a * x p‖‖ₑ = ‖a‖ₑ * ∑ p ∈ f, ‖x p‖ₑ := by
  rw [Real.enorm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [← Real.enorm_of_nonneg (norm_nonneg _), enorm_norm, enorm_mul]

/-- The two native absolute masses pay for the signed weights in the
single rooted fibre on the common ordinary tail. -/
theorem routeBRootedPositiveTest_weightedNorm_summable_of_joinedColumnMass
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J) (R : NativePositionWordLabels K)
    (V₀ : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V₁ : NativePositionWords L) (V₂ : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j r : ℕ) (a x y : ℂ) :
    let T₁ {M : Type} [AddCommMonoid M] (test : ℂ → M) :=
      routeBRootedPositiveTest (nativeColumnLabels O L) (nativeColumnWords O L V₀ (V₁ 1)) D g w j r a test
    let T₂ {M : Type} [AddCommMonoid M] (test : ℂ → M) :=
      routeBRootedPositiveTest (nativeColumnLabels O R) (nativeColumnWords O R V₀ (V₂ 1)) D g w j r a test
    let A := nativePositionSumWordLabels L R
    let T {M : Type} [AddCommMonoid M] (test : ℂ → M) := routeBRootedPositiveTest (nativeColumnLabels O A)
      (nativeColumnWords O A V₀ (nativePositionSumWords V₁ V₂ 1)) D g w j r a test
    (∑' p, T₁ (fun z => ‖z‖ₑ) p) < ⊤ → (∑' p, T₂ (fun z => ‖z‖ₑ) p) < ⊤ →
    Summable (fun p => T (p.1.elim (fun _ z => ‖x*z‖) (fun _ z => ‖y*z‖)) p) := by
  classical
  intro T₁ T₂ A T h₁ h₂
  have h₁' : Summable (fun p => T₁ (fun z => ‖x*z‖) p) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have he (p : J 1 × (Fin r → I 0)) :
        ‖T₁ (fun z => ‖x*z‖) p‖ₑ = ‖x‖ₑ * T₁ (fun z => ‖z‖ₑ) p := by
      unfold T₁ routeBRootedPositiveTest
      exact weightedRetainedMass_enorm _ _ x
    have hMass : (∑' p : J 1 × (Fin r → I 0), ‖T₁ (fun z => ‖x*z‖) p‖ₑ) < ⊤ := calc
      _ = (∑' p : J 1 × (Fin r → I 0), ‖x‖ₑ * T₁ (fun z => ‖z‖ₑ) p) := tsum_congr he
      _ = ‖x‖ₑ * ∑' p, T₁ (fun z => ‖z‖ₑ) p := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top enorm_lt_top h₁
    exact hMass.ne
  have h₂' : Summable (fun p => T₂ (fun z => ‖y*z‖) p) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have he (p : K 1 × (Fin r → I 0)) :
        ‖T₂ (fun z => ‖y*z‖) p‖ₑ = ‖y‖ₑ * T₂ (fun z => ‖z‖ₑ) p := by
      unfold T₂ routeBRootedPositiveTest
      exact weightedRetainedMass_enorm _ _ y
    have hMass : (∑' p : K 1 × (Fin r → I 0), ‖T₂ (fun z => ‖y*z‖) p‖ₑ) < ⊤ := calc
      _ = (∑' p : K 1 × (Fin r → I 0), ‖y‖ₑ * T₂ (fun z => ‖z‖ₑ) p) := tsum_congr he
      _ = ‖y‖ₑ * ∑' p, T₂ (fun z => ‖z‖ₑ) p := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top enorm_lt_top h₂
    exact hMass.ne
  exact (routeBRootedPositiveTest_hasSum_join_nativeColumns O L R V₀ V₁ V₂ D g w j r a
    (fun z => ‖x*z‖) (fun z => ‖y*z‖) _ _ h₁'.hasSum h₂'.hasSum).summable

/-- The aggregate native limit is the sum of the lattice's signed
positive orders whenever its joined fibres have the matched values. -/
theorem routeB_joinedPositiveProbe_tendsto_of_signedFibres
    {I J K : Fin 2 → Type u}
    (O : NativePositionWordLabels I) (L : NativePositionWordLabels J) (R : NativePositionWordLabels K)
    (V₀ : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V₁ : NativePositionWords L) (V₂ : NativePositionWords R)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (a x y d : ℂ)
    (left right : ℝ → ℂ) (order : ℕ → ℂ) :
    let T₁ (n : ℕ) {M : Type} [AddCommMonoid M] (test : ℂ → M) :=
      routeBRootedPositiveTest (nativeColumnLabels O L) (nativeColumnWords O L V₀ (V₁ 1)) D g w j (n+1) a test
    let T₂ (n : ℕ) {M : Type} [AddCommMonoid M] (test : ℂ → M) :=
      routeBRootedPositiveTest (nativeColumnLabels O R) (nativeColumnWords O R V₀ (V₂ 1)) D g w j (n+1) a test
    let A := nativePositionSumWordLabels L R
    let T (n : ℕ) {M : Type} [AddCommMonoid M] (test : ℂ → M) := routeBRootedPositiveTest (nativeColumnLabels O A)
      (nativeColumnWords O A V₀ (nativePositionSumWords V₁ V₂ 1)) D g w j (n+1) a test
    (∑' n, ∑' p, T₁ n (fun z => ‖z‖ₑ) p) < ⊤ → (∑' n, ∑' p, T₂ n (fun z => ‖z‖ₑ) p) < ⊤ →
    Tendsto left atTop (𝓝 (∑' n, ∑' p, T₁ n id p)) →
    Tendsto right atTop (𝓝 (∑' n, ∑' p, T₂ n id p)) →
    (∀ n, Summable (fun p => T n (p.1.elim (fun _ z => ‖x*z‖) (fun _ z => ‖y*z‖)) p) →
      HasSum (fun p => (-(d * p.1.elim (fun _ => x) (fun _ => y))) * T n id p) (order (n+1))) →
    Tendsto (fun t => (-(d*x)) * left t + (-(d*y)) * right t) atTop (𝓝 (∑' n, order (n+1))) := by
  classical
  intro T₁ T₂ A T h₁ h₂ hLeft hRight hFibre
  have hLeftAbs (n : ℕ) : Summable (T₁ n id) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    exact ((ENNReal.tsum_le_tsum fun p => enorm_sum_le _ _).trans_lt
      (ENNReal.lt_top_of_tsum_ne_top h₁.ne n)).ne
  have hRightAbs (n : ℕ) : Summable (T₂ n id) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    exact ((ENNReal.tsum_le_tsum fun p => enorm_sum_le _ _).trans_lt
      (ENNReal.lt_top_of_tsum_ne_top h₂.ne n)).ne
  have hOrder (n : ℕ) : order (n+1) = (-(d*x)) * (∑' p, T₁ n id p) +
      (-(d*y)) * (∑' p, T₂ n id p) := by
    apply (hFibre n (routeBRootedPositiveTest_weightedNorm_summable_of_joinedColumnMass
      O L R V₀ V₁ V₂ D g w j (n+1) a x y
      (ENNReal.lt_top_of_tsum_ne_top h₁.ne n) (ENNReal.lt_top_of_tsum_ne_top h₂.ne n))).unique
    refine (routeBRootedPositiveTest_hasSum_join_nativeColumns O L R V₀ V₁ V₂ D g w j (n+1) a
      (fun z => (-(d*x))*z) (fun z => (-(d*y))*z) _ _ ?_ ?_).congr_fun ?_
    · simpa only [T₁, routeBRootedPositiveTest, id, Finset.mul_sum] using (hLeftAbs n).hasSum.mul_left (-(d*x))
    · simpa only [T₂, routeBRootedPositiveTest, id, Finset.mul_sum] using (hRightAbs n).hasSum.mul_left (-(d*y))
    · rintro ⟨l | l, p⟩ <;> simp only [T, A, routeBRootedPositiveTest, Sum.elim_inl,
        Sum.elim_inr, id, Finset.mul_sum]
  have hL : Summable (fun n => ∑' p, T₁ n id p) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    exact ((ENNReal.tsum_le_tsum fun n =>
      enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun _ => enorm_sum_le _ _)).trans_lt h₁).ne
  have hR : Summable (fun n => ∑' p, T₂ n id p) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    exact ((ENNReal.tsum_le_tsum fun n =>
      enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun _ => enorm_sum_le _ _)).trans_lt h₂).ne
  rw [tsum_congr hOrder, (hL.mul_left _).tsum_add (hR.mul_left _), tsum_mul_left, tsum_mul_left]
  exact (hLeft.const_mul _).add (hRight.const_mul _)

end TiltedIsing.Impl.Reference.Packet7R1
