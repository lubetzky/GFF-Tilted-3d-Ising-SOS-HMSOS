-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfOperator
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfCoordinate
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import Mathlib.Tactic

/-! # Exact signed local action of the single-child operator -/

public section

namespace TiltedIsing.Impl.RG

/-- Canonical signed single-child local summand, including the
inverse field ratio and with the zero-jet positions still indexed. -/
@[expose] noncomputable def sourceRGRawSelfLocalTerm {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (U : SourceRGRawKernel) (w w' : Fin 2)
    (z : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → ℤ × ℤ)) : ℂ :=
  ζ⁻¹ * sourceRGRawColorContraction g 1 z.1.datum (fun _ => U) 2
    ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] z.2

/-- The signed normalized self readout equals the joint color and
position sum whenever the counted local terms are absolutely summable. -/
theorem sourceRGRawSelfLocalTerm_tsum_eq_readout {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (U : SourceRGRawKernel) (w w' : Fin 2)
    (h : Summable (fun z => ‖sourceRGRawSelfLocalTerm g ζ U w w' z‖)) :
    (∑' z, sourceRGRawSelfLocalTerm g ζ U w w' z) =
      ζ⁻¹ * sourceRGRawBilinearReadout
        (fun n α x => ∑' z : JetKernelOneStepCanonicalSelfIndex,
          sourceRGRawColorContraction g 1 z.datum (fun _ => U) n α x) w w' := by
  rw [← (Equiv.prodComm _ _).tsum_eq (sourceRGRawSelfLocalTerm g ζ U w w')]
  simp only [Equiv.prodComm_apply]
  rw [h.of_norm.prod_symm.tsum_prod]
  simp only [sourceRGRawSelfLocalTerm, tsum_mul_left, sourceRGRawBilinearReadout]
  rfl

/-- A fixed disc mass of the marked field supplies the absolute
canonical local self series at the shell's common degree reserve. -/
theorem sourceRGRawSelfLocalTerm_summable_of_discMass {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ) (ζ : ℂ)
    (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (U : SourceRGRawKernel) (w w' : Fin 2)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    Summable (fun z => ‖sourceRGRawSelfLocalTerm g ζ U w w' z‖) := by
  obtain ⟨hF, hP, -⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  have hD := ((hP.comp_injective (show Function.Injective (fun f : ℕ => f + 2) from
    fun _ _ h => Nat.add_right_cancel h)).mul_left s)
  have hD' : Summable (fun f : ℕ =>
      s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
        ∑' y, sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0 U y) :=
    hD.congr fun f => by
      let F (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
      let P (n : ℕ) := ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) * ∑' y, F n y
      conv_rhs => rw [mul_assoc]
      change s * (if 2 ≤ f + 2 then P (f + 2 - 2) else 0) = s * P f
      rw [ite_eq_left (by omega : 2 ≤ f + 2), Nat.add_sub_cancel]
  obtain ⟨hrow, hsum, -⟩ :=
    sourceRGRawSelfLocalSeries_le_of_degreeMass G hρ ζ U w w' hreserve hF hD'
  exact (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hrow, hsum⟩

private theorem sourceRGRawSelfUnitLocalTerm_mass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (i : SourceRGRawSourceIndex) (w w' : Fin 2) :
    let B := (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
    let T := sourceRGRawSelfLocalTerm g ζ (sourceRGRawWeightedCoordinateKernel κ ρ s i) w w'
    Summable (fun z => ‖T z‖) ∧ (∑' z, ‖T z‖) ≤ B := by
  intro B T
  by_cases hi : i.1 = 0
  · let U := sourceRGRawWeightedCoordinateKernel κ ρ s i
    have hU (n : ℕ) (hn : n ≠ 2) (α : Fin n → JetLeg) x : U n α x = 0 := by
      unfold U sourceRGRawWeightedCoordinateKernel sourceRGRawSector
      exact dite_eq_right (by simpa only [hi, mul_zero, zero_add] using hn)
    have hT z : T z = 0 := by
      change ζ⁻¹ * sourceRGRawColorContraction g 1 z.1.datum (fun _ => U) 2
        ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] z.2 = 0
      rw [sourceRGRawColorContraction_self_eq_zero_of_quadratic g _ U hU (by norm_num : 0 < 2), mul_zero]
    have hB₀ : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      linarith
    simpa only [hT, norm_zero, tsum_zero, summable_zero, true_and] using
      (show 0 ≤ B by dsimp only [B]; positivity)
  · let U := sourceRGRawWeightedCoordinateKernel κ ρ s i
    let F (f : ℕ) := sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0 U
    let D (f : ℕ) := s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
      ∑' y, F f y
    have hF f : Summable (F f) := (sampledSelf_unitDegreeMass hρ G.scale_pos i hi f).1
    have hD f : D f = if f = 2 * i.1 then 1 else 0 :=
      (sampledSelf_unitDegreeMass hρ G.scale_pos i hi f).2
    have hsD : HasSum D 1 := by
      simpa only [hD (2 * i.1), ite_true] using
        (hasSum_single (f := D) (2 * i.1) (fun f hf => by rw [hD, ite_eq_right hf]))
    obtain ⟨hrow, hsum, hbound⟩ :=
      sourceRGRawSelfLocalSeries_le_of_degreeMass G hρ ζ U w w' hreserve hF hsD.summable
    have hT : Summable (fun z => ‖T z‖) :=
      (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hrow, hsum⟩
    refine ⟨hT, ?_⟩
    rw [hT.tsum_prod]
    change _ ≤ B * ∑' f, D f at hbound
    rwa [hsD.tsum_eq, mul_one] at hbound

/-- The signed single-child local operator evaluates the physically
normalized local self contraction of the weighted representative.
The zero-weight marginal contact makes no contribution
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceSelfLocalOperator_apply_of_weightedCoordinates
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    (hρ : 0 < ρ) (ζ : ℂ) (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2)
    (result : Fin 2 → Fin 2 → ℂ)
    (hresult : HasSum (fun i => v i • sourceRGRawSelfLocalColumn g ζ κ ρ s i) result)
    (w w' : Fin 2) :
    result w w' =
      (∑' z, sourceRGRawSelfLocalTerm g ζ W w w' z) := by
  let I := SourceRGRawSourceIndex
  let X := JetKernelOneStepCanonicalSelfIndex × (Fin 2 → ℤ × ℤ)
  let Q (i : I) := sourceRGRawSelfLocalTerm g ζ (sourceRGRawWeightedCoordinateKernel κ ρ s i) w w'
  let F (p : I × X) := v p.1 * Q p.1 p.2
  let B := (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
  have hQ (i : I) : Summable (fun z => ‖Q i z‖) ∧ (∑' z, ‖Q i z‖) ≤ B :=
    sourceRGRawSelfUnitLocalTerm_mass G hρ ζ hreserve i w w'
  have hvabs : Summable (fun i : I => ‖v i‖) := by simpa using v.2.summable
  have hF : Summable (fun p => ‖F p‖) := by
    apply (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
    simp only [F, norm_mul, tsum_mul_left]
    exact ⟨fun i => (hQ i).1.mul_left _, (hvabs.mul_right B).of_nonneg_of_le
      (fun _ => by positivity) (fun i => mul_le_mul_of_nonneg_left (hQ i).2 (norm_nonneg _))⟩
  have he (z : X) : sourceRGRawSelfLocalTerm g ζ W w w' z = ∑' i : I, F (i, z) := by
    unfold sourceRGRawSelfLocalTerm
    rw [hmsosSampledOneSourceColorContraction_self_eq_columns_of_weightedCoordinates
      G hs hρ V hV W v hv z.1 (by norm_num : 0 < 2), ← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold F Q sourceRGRawSelfLocalTerm
    ring
  have hcol (i : I) : (∑' z, F (i, z)) =
      v i * sourceRGRawSelfLocalColumn g ζ κ ρ s i w w' := by
    change (∑' z : X, v i * Q i z) = _
    rw [tsum_mul_left]
    rw [sourceRGRawSelfLocalTerm_tsum_eq_readout g ζ _ w w' (hQ i).1]
    rfl
  let row : (Fin 2 → Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := ContinuousLinearMap.proj w
  let cell : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj w'
  have hsum := hresult.mapL (cell.comp row)
  change HasSum (fun i => v i * sourceRGRawSelfLocalColumn g ζ κ ρ s i w w') (result w w') at hsum
  calc
    _ = ∑' i, ∑' z, F (i, z) := hsum.tsum_eq.symm.trans (tsum_congr fun i => (hcol i).symm)
    _ = ∑' p : I × X, F p := hF.of_norm.tsum_prod.symm
    _ = ∑' p : X × I, F (p.2, p.1) := ((Equiv.prodComm X I).tsum_eq F).symm
    _ = _ := hF.of_norm.prod_symm.tsum_prod.trans (tsum_congr fun z => (he z).symm)

end TiltedIsing.Impl.RG
