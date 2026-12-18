-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness

/-! # The transported scalar shell on the full Haar cell -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The source-only shell sum is an equality of restored measures. All
source frequencies are already available as tests on the fixed
fermion carrier, so this includes mass on the source diagonals. -/
theorem nativeUVC3TopFullCoefficient_eq_scalarShellContraction
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (h k : ℤ)
    (hh : h ≤ (M+1 : ℕ)) (hk : k ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (hu : u.card = 0)
    (j : Fin u.card ⊕ Fin q) (α : Fin u.card → Bool × Bool) :
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j =
      nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h k v χ u α := by
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j
  let ν := nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h k v χ u α
  have : IsFiniteMeasure W.variation := topFullCoefficient_finiteVariation L hL v hv top h M χ α j
  have hW := nativeUVC3TopFullCoefficient_ae_central L hL v hv χ α top h M j (r := r)
  obtain ⟨hfin, hν⟩ := nativeUVC3TopConnectedShellContraction_finite_central
    (r := r) L hL top M (M+1) h k v hv χ u α
  have : IsFiniteMeasure ν.variation := hfin
  apply referenceUV_torusLiftKernel_ext_of_labeledFourierTests L α hW hν
  intro p l
  let p' : Fin u.card → ReferenceDensityRetainedMode L hL (M+1) :=
    fun i => (Nat.not_lt_zero i.val (hu ▸ i.isLt)).elim
  have hp (i : Fin u.card) : (p' i).val = p i :=
    (Nat.not_lt_zero i.val (hu ▸ i.isLt)).elim
  simpa only [hp] using
    nativeUVC3TopFullCoefficient_pair_fourier_eq_shellContraction
      (r := r) L hL top M (M+1) h k hh hk le_rfl v hv χ u j α p' l

end TiltedIsing.Impl.Reference
