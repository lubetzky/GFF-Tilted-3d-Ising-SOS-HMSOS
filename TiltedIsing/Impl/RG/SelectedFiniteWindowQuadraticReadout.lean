-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftReadout
public import TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
import TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import all TiltedIsing.Impl.Reference.C3WardUVKineticOrder

/-! # Signed diagonal quadratic readout of the projected finite window -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private theorem quadraticLift_finite (w : Window) (r : ℕ) (hL : 1 ≤ w.L)
    (β : Fin 2 → Bool × Bool) :
    IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation := by
  classical
  let mass (z : (Fin 2 → Bool × Bool) × Slots 2 0) :=
    (ordered w r (Fin.elim0 : Fin 0 → Bool) z.1 z.2).variation univ
  let m := Finset.univ.sup fun z => (mass z).toNNReal
  have hOrdered (γ : Fin 2 → Bool × Bool) (o : Slots 2 0) :
      (ordered w r (Fin.elim0 : Fin 0 → Bool) γ o).variation univ ≤ (m : ℝ≥0∞) := by
    letI := ordered_finiteVariation w r (Fin.elim0 : Fin 0 → Bool) γ o hL
    have hf : mass (γ,o) ≠ ⊤ := (measure_lt_top _ _).ne
    change mass (γ,o) ≤ (m : ℝ≥0∞)
    rw [← ENNReal.coe_toNNReal hf]
    exact_mod_cast (Finset.le_sup (s := Finset.univ) (f := fun z => (mass z).toNNReal)
      (Finset.mem_univ (γ,o)))
  exact ⟨(nativeWindowLift_preserves_variation_bound w r 2 m hOrdered β (.inl 0)).trans_lt
    ENNReal.coe_lt_top⟩

/-- At the actual physical period the quadratic seed readout equals the sum of the signed
diagonal Fourier tests on the projected torus coefficient. -/
theorem finiteWindowSeedCoeff_quadratic_eq_torus (w : Window) (hL : 1 ≤ w.L)
    (r : ℕ) (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius w.D) w.L) :
    let i := irEquiv (packet7InitialRadius w.D) w.L (⟨n, hn⟩, 1)
    (w.L : ℂ)^2 * seedCoeff w w.L r {phiIdx i false, phiIdx i true} =
      ∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest (adaptedMode w.L n) β
        (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).torus := by
  classical
  intro i
  letI : Fact (0 < w.L) := ⟨w.pos⟩
  rw [seedCoeff_pair_of_finite w w.pos r n hn (quadraticLift_finite w r hL)]
  refine Finset.sum_congr rfl fun β _ => ?_
  let v := lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)
  letI : IsFiniteMeasure v.plane.variation := quadraticLift_finite w r hL β
  have hp : referenceUV_wrappedCoefficientReanchor w.L (.inl 0) v.plane = v.torus :=
    finiteWindow_lift_wrappedProjection w r Fin.elim0 β (.inl 0) hL (by decide)
  have hf (k : ℤ × ℤ) :
      let D := fun x : Pos 2 0 => x (.inl 1) - x (.inl 0)
      twoPointFourier (v.torus.map D) (adaptedMode w.L k) =
        twoPointFourier (v.plane.map D) (adaptedMode w.L k) := by
    rw [← hp]
    exact wrappedTwoPointFourier_eq_pinned w.L w.pos k (.inl 0) v.plane
  change packet7C3UVQuadraticTest (adaptedMode w.L n) β v.plane =
    packet7C3UVQuadraticTest (adaptedMode w.L n) β v.torus
  unfold packet7C3UVQuadraticTest
  rw [← wardAdaptedMode_reflect w.L n]
  simp only [hf]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
