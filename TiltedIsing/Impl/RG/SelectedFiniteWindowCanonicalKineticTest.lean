-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticDilation
public import TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticDilation
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftReadout
import TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import all TiltedIsing.Impl.Reference.GMT20UVKineticReadout

/-! # Signed mode tests on the dilated finite-window UV seed -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private theorem quadraticTest_wrapped (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (n : ℤ × ℤ) (β : Fin 2 → Bool × Bool) (a : Slots 2 0)
    (μ : VM 2 0) [IsFiniteMeasure μ.variation] :
    packet7C3UVQuadraticTest (adaptedMode L n) β
      (referenceUV_wrappedCoefficientReanchor L a μ) =
        packet7C3UVQuadraticTest (adaptedMode L n) β μ := by
  unfold packet7C3UVQuadraticTest
  dsimp only
  split_ifs
  · exact wrappedTwoPointFourier_eq_pinned L hL n a μ
  · rw [← adaptedMode_reflect L n]
    exact congrArg Neg.neg (wrappedTwoPointFourier_eq_pinned L hL _ a μ)
  · rfl

private theorem quadraticTest_smul (q : ℝ × ℝ) (β : Fin 2 → Bool × Bool) (d : ℝ)
    (μ : VM 2 0) :
    packet7C3UVQuadraticTest q β (d • μ) = (d : ℂ) * packet7C3UVQuadraticTest q β μ := by
  unfold packet7C3UVQuadraticTest
  dsimp only
  simp only [VectorMeasure.map_smul, twoPointFourier,
    VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
  split_ifs <;> simp only [mul_neg, mul_zero]

/-- The signed test of the actual finite-window UV seed in native spatial units. -/
theorem finiteWindow_quadraticTest_eq_canonical (w : Window) (r : ℕ) (hr : 0 < r)
    (β : Fin 2 → Bool × Bool) (n : ℤ × ℤ)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hSide : 1 ≤ (packet7InitialRadius w.D / 2) * w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n)
    (hμ : IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    letI : Fact (0 < T) := ⟨mul_pos hs w.pos⟩
    let P := packet7C3Parameters w.D
    packet7C3UVQuadraticTest (adaptedMode w.L n) β
      (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane =
      -((1 / (P.discriminant : ℂ))^r * ((s : ℂ) * (P.sqrtDisc : ℂ))) *
        packet7C3UVQuadraticTest (adaptedMode T n) β
          (nativeUVC3TopCoefficient T s (mul_pos hs w.pos) hs top 0 M r Fin.elim0 β (.inl 0)) := by
  intro s T hs P
  let hT : Fact (0 < T) := ⟨mul_pos hs w.pos⟩
  letI : Fact (0 < w.L) := ⟨w.pos⟩
  let a : Slots 2 0 := .inl 0
  let F := lift w r (Fin.elim0 : Fin 0 → Bool) β a
  let G := nativeUVC3TopCoefficient T s (mul_pos hs w.pos) hs top 0 M r Fin.elim0 β a
  let d : ℝ := (-(s / P.sqrtDisc)) ^ ((4*r-2)/2) * ((s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1))
  letI : IsFiniteMeasure F.plane.variation := hμ
  have hW : referenceUV_wrappedCoefficientReanchor w.L a F.plane = F.torus :=
    finiteWindow_lift_wrappedProjection w r Fin.elim0 β a hL ⟨1, rfl⟩
  letI : IsFiniteMeasure F.torus.variation := by
    rw [← hW]
    exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le w.L a F.plane)
  have hD : F.torus.map (fun x => s • x) = d • G :=
    finiteWindow_quadraticTorus_map_smul w r hr β a k top M hM hL hSide hN hk htop
  have hd : (d : ℂ) =
      -((1 / (P.discriminant : ℂ)) ^ r * ((s : ℂ) * (P.sqrtDisc : ℂ))) := by
    rw [show d = -(s * P.sqrtDisc) / (P.sqrtDisc ^ 2) ^ r from
      finiteWindow_quadraticDilationFactor_eq s P.sqrtDisc hs.ne' P.sqrtDisc_pos.ne' r hr,
      P.sqrtDisc_sq]
    push_cast
    ring
  calc
    _ = packet7C3UVQuadraticTest (adaptedMode w.L n) β F.torus := by
      rw [← hW, quadraticTest_wrapped w.L w.pos]
    _ = packet7C3UVQuadraticTest (adaptedMode T n) β (F.torus.map (fun x => s • x)) :=
      (finiteWindow_quadraticTest_map_smul w.L s w.pos hs n β F.torus).symm
    _ = _ := by rw [hD, quadraticTest_smul, hd]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
