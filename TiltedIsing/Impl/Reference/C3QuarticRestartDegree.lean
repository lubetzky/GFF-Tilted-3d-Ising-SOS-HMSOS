-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import all TiltedIsing.Impl.Reference.C3WardVacuumIncomingReadout
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

/-! # The bare order bounds the degree of the selected C.3 restart -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem selectedTopCoefficient_eq_zero_of_degree_gt
    {f m : ℕ} (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (top : NativeUVC3TopDilation) (h M r : ℕ) (hf : 4 * (r+m) < f)
    (χ : Fin m → Bool) (β : Fin f → Bool × Bool) (pin : Fin f ⊕ Fin m) :
    nativeUVC3TopCoefficient L w hL hw top h M r χ β pin = 0 := by
  classical
  have noSelection : IsEmpty {s // s ∈ referenceUV_bareSelections r m f} :=
    ⟨fun s => by
      obtain ⟨s, hs⟩ := s
      rw [referenceUV_bareSelections_eq_empty_of_degree_gt hf] at hs
      exact Finset.notMem_empty s hs⟩
  simp [nativeUVC3TopCoefficient, referenceUV_symmetrizeCoefficient,
    nativeUVC3TopOrderedCoefficient]

/-- The actual UV coupling coefficient vanishes above the number of
bare slots at all sufficiently large upper cutoffs. In particular
the linear term has degree at most four. -/
theorem packet7C3WardUVOrdinaryOrder_tendsto_zero_of_degree_gt
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hSide : 1 ≤ (packet7InitialRadius G / 2)*L) (r : ℕ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L)))
    (hu : 4 * (r+1) < u.card) :
    Tendsto (fun N : ℤ =>
      packet7C3WardUVOrder G g L N (r+1) Fin.elim0 Fin.elim0 u) atTop (𝓝 0) := by
  obtain ⟨hs,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier G
  let s := packet7InitialRadius G / 2
  let T := s*L
  have hT : 0 < T := mul_pos hs hL
  let periodPositive : Fact (0 < T) := ⟨hT⟩
  obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  let v := nativeUVTorusPotential T s hT hs
  have hv : Continuous v := (H T hT hSide).continuous
  have hev : ∀ x, v (-x) = v x := (H T hT hSide).even
  let pin : Fin u.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (k+2)] with N hN
  let M := (N-k-1).toNat
  have hM : 1 ≤ M := by dsimp only [M]; omega
  have hindex : (M : ℤ)+k+1 = N := by dsimp only [M]; omega
  rw [← hindex, wardOrdinaryOrder_eq_restoredPinned G g L hL k hs hk top M hM (hTop L hL M)
    r u pin hv hev]
  have hz (β : Fin u.card → Bool × Bool) :
      nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β pin = 0 :=
    selectedTopCoefficient_eq_zero_of_degree_gt T s hT hs top 0 M (r+1)
      (by simpa only [add_zero] using hu) Fin.elim0 β pin
  have hrestore : referenceUV_restoreCoefficient (f := u.card) (q := 0) T 0 = 0 := by
    simpa only [Finset.sum_empty] using referenceUV_restoreCoefficient_finsetSum T
      (∅ : Finset Unit) (fun _ => (0 : VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ))
      (fun _ h => (Finset.notMem_empty _ h).elim)
  simp only [s, T] at hz hrestore
  simp only [hz, hrestore, VectorMeasure.integral_zero_vectorMeasure, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.Reference
