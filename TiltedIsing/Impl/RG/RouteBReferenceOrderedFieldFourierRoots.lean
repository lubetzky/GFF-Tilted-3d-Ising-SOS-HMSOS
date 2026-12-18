-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

/-! # Resummation of the jointly tested lattice field roots -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The Fourier test of the signed untrimmed successor can be summed in
root order over the actual lattice field, source and jet tuples. Tests
whose jet multiplier vanishes give zero without requiring an unweighted
bound at that tuple. -/
theorem packet9RouteB_orderedField_fourier_hasSum_of_rootMass
    {p₀ : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p₀) (U : SourceWord → Raw)
    {f m : ℕ} (hf : 2 ≤ f) (col : Fin m → Fin 3)
    (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) :
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let s := nativeUVC3LatticeSlots f m hf
    let x (y : I) := y.2.val ∘ s.symm
    let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)), col l))
    let a (y : I) := fun l => (α l,y.1 l)
    let test (y : I) := (jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
    let row (v : I × OrderedFieldRoot) :=
      orderedFieldRoot G U (e v.1) v.2 f (a v.1) (x v.1 ∘ Sum.inl) * test v.1
    Summable (fun v => ‖row v‖) →
    HasSum (fun y => orderedField G U (e y) f (a y) (x y ∘ Sum.inl) * test y)
      (∑' r : OrderedFieldRoot, ∑' y : I, row (y,r)) := by
  intro I s x e a test row hMass
  have hFibre (y : I) :
      (∑' r : OrderedFieldRoot, row (y,r)) = orderedField G U (e y) f (a y) (x y ∘ Sum.inl) * test y := by
    by_cases h : test y = 0
    · simp only [row, h, mul_zero, tsum_zero]
    · have hTest : ‖test y‖ ≠ 0 := norm_ne_zero_iff.mpr h
      have hRaw : Summable (fun r => ‖orderedFieldRoot G U (e y) r f (a y) (x y ∘ Sum.inl)‖) := by
        apply (summable_mul_right_iff hTest).mp
        simpa only [row, norm_mul] using hMass.prod_factor y
      simp only [row, tsum_mul_right, ← orderedField_eq_tsum_roots_of_summable G U (e y) f
        (a y) (x y ∘ Sum.inl) hRaw]
  have hReindex : (∑' v, row v) = ∑' r : OrderedFieldRoot, ∑' y : I, row (y,r) :=
    ((Equiv.prodComm OrderedFieldRoot I).tsum_eq row).symm.trans hMass.of_norm.prod_symm.tsum_prod
  have hSum := hMass.of_norm.hasSum.prod_fiberwise fun y => (hMass.of_norm.prod_factor y).hasSum
  rw [hReindex] at hSum
  exact hSum.congr_fun fun y => (hFibre y).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
