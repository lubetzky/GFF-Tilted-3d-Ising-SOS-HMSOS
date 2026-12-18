-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVKineticOrder
public import TiltedIsing.Impl.Reference.C3WardUVKineticMoment
import all TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import Mathlib.Tactic

/-! # Four-mode readout of the signed ordinary C.3 UV order -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- Both surviving signed assignments have the same sign in the
second centred difference. The order with reflected momentum picks up
one more minus sign from the difference itself. -/
theorem packet7C3UVQuadraticTest_fourMode (T : ℝ) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
    let K n := packet7C3UVQuadraticTest (adaptedMode T n) β μ
    ((T : ℂ) / (4 * Real.pi)) * (K (0, 0) - K (0, -1) + K (-1, 0) - K (-1, -1)) =
      if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
          (β 0 = (true, false) ∧ β 1 = (true, true)) then
        twoPointFourierMeshTwo T (μ.map D)
      else 0 := by
  intro D K
  have h₀ : -adaptedMode T (0, 0) = adaptedMode T (-1, -1) :=
    (wardAdaptedMode_reflect T (0, 0)).symm
  have h₁ : -adaptedMode T (0, -1) = adaptedMode T (-1, 0) :=
    (wardAdaptedMode_reflect T (0, -1)).symm
  have h₂ : -adaptedMode T (-1, 0) = adaptedMode T (0, -1) :=
    (wardAdaptedMode_reflect T (-1, 0)).symm
  have h₃ : -adaptedMode T (-1, -1) = adaptedMode T (0, 0) :=
    (wardAdaptedMode_reflect T (-1, -1)).symm
  unfold K packet7C3UVQuadraticTest
  by_cases hA : β 0 = (true, true) ∧ β 1 = (true, false)
  · simp [hA, twoPointFourierMeshTwo, Complex.real_smul, D]
  by_cases hB : β 0 = (true, false) ∧ β 1 = (true, true)
  · have hab : (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
        (β 0 = (true, false) ∧ β 1 = (true, true)) := Or.inr hB
    simp only [ite_eq_right hA, ite_eq_left hB, ite_eq_left hab, h₀, h₁, h₂, h₃, twoPointFourierMeshTwo,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, D]
    congr 1
    abel
  · simp [hA, hB]

/-- The finite kinetic mesh of each native UV order is the sum of
signed-displacement meshes, with one factor of the length conversion
cancelled by the centred difference. -/
theorem packet7C3WardUVOrder_gradTwo_eq_pinned
    {r : ℕ} (hr : 0 < r) (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (hmode : ∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius G) L)
    (hside : 1 ≤ (packet7InitialRadius G / 2)*L) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let T := s*L
    let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
    let R (n : ℤ × ℤ) (hn : n ∈ irModes c L) :=
      let j := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
      (-((L : ℂ)^2)) * packet7C3WardUVOrder G g L ((M : ℤ)+k+1) r Fin.elim0 Fin.elim0
        {phiIdx j false, phiIdx j true}
    ((L : ℂ) / (4 * Real.pi)) *
      (R (0,0) (hmode _ (by simp)) - R (0,-1) (hmode _ (by simp)) +
        R (-1,0) (hmode _ (by simp)) - R (-1,-1) (hmode _ (by simp))) =
      ((g / (P.discriminant : ℂ))^r * (P.sqrtDisc : ℂ)) *
        ∑ β : Fin 2 → Bool × Bool,
          if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
              (β 0 = (true, false) ∧ β 1 = (true, true)) then
            twoPointFourierMeshTwo T
              ((nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r
                Fin.elim0 β (.inl 0)).map D)
          else 0 := by
  intro s c P T D R
  let U (β : Fin 2 → Bool × Bool) :=
    nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r Fin.elim0 β (.inl 0)
  let K n β := packet7C3UVQuadraticTest (adaptedMode T n) β (U β)
  let z := (g / (P.discriminant : ℂ))^r
  let a := (P.sqrtDisc : ℂ)
  have hR (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
      R n hn = (z * ((s : ℂ) * a)) * ∑ β, K n β :=
    packet7C3WardUVOrder_twoPoint_eq_pinned hr G g L hL k hs hk top M hM htop n hn hside
  simp only [hR, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hScale : (L : ℂ) / (4 * Real.pi) * (z * ((s : ℂ) * a)) =
      (z * a) * ((T : ℂ) / (4 * Real.pi)) := by
    change (L : ℂ) / (4 * Real.pi) * (z * ((s : ℂ) * a)) =
      (z * a) * (((s*L : ℝ) : ℂ) / (4 * Real.pi))
    rw [Complex.ofReal_mul]
    ring
  rw [← mul_assoc, hScale, mul_assoc (z*a), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun β _ => packet7C3UVQuadraticTest_fourMode T β (U β)

end TiltedIsing.Impl.Reference
