-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitive
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.JetKernelLowFourierCutoff
import Mathlib.Tactic

/-! # Ordered Fourier test of a quadratic primitive -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory

private theorem planeWave_orderedProduct {n : ℕ} {R : ℝ}
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ)
    (hq : ∀ i, ‖(⟨(q i).1, (q i).2⟩ : ℂ)‖ ≤ R)
    (b : Fin n → JetMultiIndex) (x : Fin n → Pt) :
    let φ (i : Fin n) := JetLowFunction.planeWave R (α i) ((⟨(q i).1, (q i).2⟩ : ℂ)) (hq i)
    jetTranslatedJetProduct φ b 0 x = jetSymbolPhase α q x * jetWordMultiplier α b q := by
  intro φ
  unfold jetTranslatedJetProduct jetSymbolPhase jetWordMultiplier
  simp only [zero_add, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [JetLowFunction.jet_value_eq_integral_phase]
  simp [φ, JetLowFunction.planeWave, Complex.inner,
    momentumPairing, rgIntegerDisplacement, mul_comm]

/-- The effect of one raw ordered quadratic input on two slow Fourier
legs equals its local test and its samples at their actual output
jet words. The same identity applies inside an independent sample
window by retaining the signed tail. -/
theorem physicalT3_ordinaryQuadraticPrimitive_fourier_eq_local_add_sample
    [JetSamplingKernel] {R : ℝ} (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k) (hR : R ≤ JetSamplingKernel.plateau D k)
    (hπ : R ≤ Real.pi)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (hq : ∀ i, momentumNorm (q i) ≤ R)
    (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2) (z : Pt) :
    let r := 2 - ∑ i, (b i).order
    let localValue := jetWordMultiplier α b q *
      (1 + if (∑ i, (b i).order) = 0 then
        jetDirectionalMultiplier (α 1) ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ ((⟨(q 1).1, (q 1).2⟩ : ℂ)) else 0)
    let row (m : JetMultiIndex) (y : Pt) :=
      if hm : m.order = r then
        jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
          jetTaylorSampling D k m.order z y *
          (jetSymbolPhase α q ![0, y] * jetWordMultiplier α (jetQuadraticOutputWord b m
            (jetQuadraticTaylor_add_order_le b m hb hm)) q)
      else 0
    (∀ m, Summable fun y => ‖row m y‖) ∧
    (∀ W : Finset Pt, jetSymbolPhase α q ![0, z] * jetWordMultiplier α b q =
      localValue + (∑ m : JetMultiIndex, ∑ y ∈ W, row m y) +
        ∑ m : JetMultiIndex, ∑' y : {y : Pt // y ∉ W}, row m y.val) := by
  intro r localValue row
  have hqc (i : Fin 2) : ‖(⟨(q i).1, (q i).2⟩ : ℂ)‖ ≤ R := by
    rw [jetComplexCoordinates_norm]
    exact hq i
  let φ (i : Fin 2) := JetLowFunction.planeWave R (α i) ((⟨(q i).1, (q i).2⟩ : ℂ)) (hqc i)
  have hjet (i : Fin 2) : ((φ i).jet (b i)).value 0 = jetLegMultiplier (α i) (b i) (q i) := by
    rw [JetLowFunction.jet_value_eq_integral_phase]
    simp [φ, JetLowFunction.planeWave]
  have hdir :
      (((φ 1).jet (b 1)).directional ⟨(z.1 : ℝ), (z.2 : ℝ)⟩).value 0 =
        jetDirectionalMultiplier (α 1) ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ ((⟨(q 1).1, (q 1).2⟩ : ℂ)) *
          jetLegMultiplier (α 1) (b 1) (q 1) := by
    rw [JetLowFunction.value_eq_integral_phase]
    simp [JetLowFunction.directional, JetLowFunction.jet_spectralMeasure,
      JetLowFunction.jet_density, φ, JetLowFunction.planeWave]
  have hlocal : ((φ 0).jet (b 0)).value 0 *
      (((φ 1).jet (b 1)).value 0 + if (∑ i, (b i).order) = 0 then
        (((φ 1).jet (b 1)).directional ⟨(z.1 : ℝ), (z.2 : ℝ)⟩).value 0 else 0) =
        localValue := by
    simp only [hjet, hdir, localValue, jetWordMultiplier, Fin.prod_univ_two]
    split_ifs <;> ring
  have hprod (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      jetTranslatedJetProduct φ m 0 x = jetSymbolPhase α q x * jetWordMultiplier α m q :=
    planeWave_orderedProduct α q hqc m x
  have h := physicalT3_ordinaryQuadraticPrimitive_eq_local_add_sample D k hd hR hπ α φ b hb 0 z
  dsimp only at h
  simpa only [hprod, hlocal, row] using h

end TiltedIsing.Impl.RG.Packet3

