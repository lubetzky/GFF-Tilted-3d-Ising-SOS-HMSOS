-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfSeries
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfColumnMass
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import Mathlib.Tactic

/-! # The bounded physical single-child remainder operator -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- A nonquadratic unit coordinate has unit weighted input mass
at its complete field degree and zero mass at other degrees. -/
theorem sampledSelf_unitDegreeMass
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (i : SourceRGRawSourceIndex) (hi : i.1 ≠ 0) (f : ℕ) :
    let F := sourceRGChildMassTerm True (⟨0, by omega⟩ : Fin (f + 2)) κ s 0
      (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    Summable F ∧
      s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) * (∑' y, F y) =
        if f = 2 * i.1 then 1 else 0 := by
  intro F
  by_cases hf : f = 2 * i.1
  · subst f
    let y₀ (j : Fin (2 * i.1 + 2)) := (i.2.1 j, i.2.2 j)
    let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ s i
    let M := jetPositionWeight κ s (Fin.cons 0 i.2.2) *
      ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder i.2.1 * (w : ℂ)⁻¹‖)
    have he (y) : F y = if y = y₀ then M else 0 := by
      have hp : ((fun j => (y j).1) = i.2.1 ∧ (fun j => (y j).2) = i.2.2) ↔ y = y₀ := by
        constructor
        · rintro ⟨hα, hx⟩
          exact funext fun j => Prod.ext (congrFun hα j) (congrFun hx j)
        · rintro rfl
          exact ⟨rfl, rfl⟩
      unfold F sourceRGChildMassTerm sourceRGRawWeightedCoordinateKernel sourceRGRawSector
      simp only [ite_true, hp]
      by_cases hy : y = y₀
      · subst y
        simp [y₀, M, w]
      · simp [hy]
    have hsum : HasSum F M := by
      simpa only [he y₀, ite_true] using
        (hasSum_single (f := F) y₀ (fun y hy => by rw [he, ite_eq_right hy]))
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq, ite_eq_left rfl]
    have hjet : i.1 + jetWordOrder i.2.1 ≠ 0 := by omega
    have hw : w = (ρ ^ (2 * i.1 + 2) / ((2 * i.1 + 2).factorial : ℝ)) *
        s ^ (i.1 + jetWordOrder i.2.1) * jetPositionWeight κ s (Fin.cons 0 i.2.2) := by
      simp only [w, sourceRGRawAnchoredRemainderWeight, sourceRGRawRemainderWeight,
        sourceRGRawSourceWeight, ite_eq_right hjet, mul_one, jetPositionWeight,
        zero_mul, Real.exp_zero]
    have hwpos : 0 < w := by
      rw [hw]
      unfold jetPositionWeight
      positivity
    have hroot : Real.sqrt s ^ (2 * i.1 + 2) = s ^ (i.1 + 1) := by
      rw [show 2 * i.1 + 2 = 2 * (i.1 + 1) by omega, pow_mul, Real.sq_sqrt hs.le]
    unfold M
    rw [norm_mul, norm_pow, Complex.norm_real, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hwpos.le, mul_pow, hroot, hw]
    rw [pow_succ s i.1, pow_add s i.1]
    field_simp [hs.ne', hρ.ne', (Real.exp_pos
      (κ * Real.sqrt (s * jetPositionDiameter (Fin.cons 0 i.2.2)))).ne', jetPositionWeight]
  · have hz (y : Fin (f + 2) → JetLeg × (ℤ × ℤ)) : F y = 0 := by
      have hne : f + 2 ≠ 2 * i.1 + 2 := by omega
      have hzero (α : Fin (f + 2) → JetLeg) (x : Fin (f + 2) → ℤ × ℤ) :
          sourceRGRawWeightedCoordinateKernel κ ρ s i (f + 2) α x = 0 := by
        unfold sourceRGRawWeightedCoordinateKernel sourceRGRawSector
        exact dite_eq_right hne
      simp only [F, sourceRGChildMassTerm, ite_true, hzero, mul_zero, norm_zero]
    have hzero : F = 0 := funext hz
    rw [hzero]
    refine ⟨?_, by simp [hf]⟩
    change Summable (fun _ : Fin (f + 2) → JetLeg × (ℤ × ℤ) => (0 : ℝ))
    exact summable_zero

/-- Uniform absolute mass of the signed single-child datum columns
before the internal datum sum is taken (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfRemainderColumn_mass_of_shellReserve
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {s c₁ cΓ ρ : ℝ} (ζ : ℂ),
      JetKernelTreeShellControl g κ s c₁ cΓ → 0 < ρ →
      let a := Real.sqrt (‖ζ⁻¹‖ / 2)
      let τ := Real.sqrt cΓ / ρ
      a + τ ≤ 4 / 5 →
      ∀ i : SourceRGRawSourceIndex,
        let T (z : JetKernelOneStepCanonicalSelfIndex) (k : SourceRGRawSourceIndex) :=
          (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) k : ℂ) *
            sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum
              (fun _ => sourceRGRawWeightedCoordinateKernel κ ρ s i))
              (2 * k.1 + 2) k.2.1 k.2.2
        (∀ z, Summable (fun k => ‖T z k‖)) ∧
        Summable (fun z => ∑' k, ‖T z k‖) ∧
        (∑' z, ∑' k, ‖T z k‖) ≤ 2 * C * jetKernelOneStepSelfConstant * τ ^ 2 := by
  obtain ⟨C, hC, hseries⟩ := sourceRGRawSelfRemainderSeries_le_of_degreeMass hκ
  refine ⟨C, hC, ?_⟩
  intro p g s c₁ cΓ ρ ζ G hρ a τ hreserve
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hB : 0 ≤ 2 * C * jetKernelOneStepSelfConstant * τ ^ 2 := by positivity
  let T (i : SourceRGRawSourceIndex) (z : JetKernelOneStepCanonicalSelfIndex)
      (k : SourceRGRawSourceIndex) :=
    (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) k : ℂ) *
      sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum
        (fun _ => sourceRGRawWeightedCoordinateKernel κ ρ s i)) (2 * k.1 + 2) k.2.1 k.2.2
  have hcol (i : SourceRGRawSourceIndex) :
      (∀ z, Summable (fun k => ‖T i z k‖)) ∧
      Summable (fun z => ∑' k, ‖T i z k‖) ∧
      (∑' z, ∑' k, ‖T i z k‖) ≤ 2 * C * jetKernelOneStepSelfConstant * τ ^ 2 := by
    by_cases hi : i.1 = 0
    · have hquad (n : ℕ) (hn : n ≠ 2) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
          sourceRGRawWeightedCoordinateKernel κ ρ s i n α x = 0 := by
        unfold sourceRGRawWeightedCoordinateKernel sourceRGRawSector
        exact dite_eq_right (by simpa only [hi, mul_zero, zero_add] using hn)
      have hz z k : T i z k = 0 := by
        simp only [T, sourceRGRawNormalize,
          sourceRGRawColorContraction_self_eq_zero_of_quadratic g z _ hquad
            (by omega : 0 < 2 * k.1 + 2) k.2.1 k.2.2, mul_zero]
      refine ⟨fun z => ?_, ?_, ?_⟩
      · simp only [hz, norm_zero, summable_zero]
      · simp only [hz, norm_zero, tsum_zero, summable_zero]
      · simpa only [hz, norm_zero, tsum_zero] using hB
    · let U := sourceRGRawWeightedCoordinateKernel κ ρ s i
      let F (f : ℕ) := sourceRGChildMassTerm True (⟨0, by omega⟩ : Fin (f + 2)) κ s 0 U
      let D (f : ℕ) := s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
        ∑' y, F f y
      have hF f : Summable (F f) := (sampledSelf_unitDegreeMass hρ G.scale_pos i hi f).1
      have hD f : D f = if f = 2 * i.1 then 1 else 0 :=
        (sampledSelf_unitDegreeMass hρ G.scale_pos i hi f).2
      have hsD : HasSum D 1 := by
        simpa only [hD (2 * i.1), ite_true] using
          (hasSum_single (f := D) (2 * i.1) (fun f hf => by rw [hD, ite_eq_right hf]))
      obtain ⟨hz, hs, hbound⟩ := hseries G hρ ζ U hreserve hF hsD.summable
      change (∑' z, ∑' k, ‖T i z k‖) ≤
        2 * C * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, D f at hbound
      rw [hsD.tsum_eq, mul_one] at hbound
      exact ⟨hz, hs, hbound⟩
  exact hcol

/-- The signed remainder columns at a shell assemble to a complex
linear operator on the full weighted coefficient space. The bound is
uniform whenever the common degree budget fits the shell Gram bound.
Quadratic inputs are killed exactly, including the free carry
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfRemainderOperator_of_shellReserve
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      {s c₁ cΓ ρ : ℝ} (ζ : ℂ),
      JetKernelTreeShellControl g κ s c₁ cΓ → 0 < ρ →
      let a := Real.sqrt (‖ζ⁻¹‖ / 2)
      let τ := Real.sqrt cΓ / ρ
      a + τ ≤ 4 / 5 →
      ∃ L : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace,
        ‖L‖ ≤ 2 * C * jetKernelOneStepSelfConstant * τ ^ 2 ∧
        (∀ v k, HasSum (fun i => v i * sourceRGRawSelfRemainderColumn g ζ κ ρ s i k) (L v k)) ∧
        ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → L v = 0 := by
  obtain ⟨C, hC, hmass⟩ := sourceRGRawSelfRemainderColumn_mass_of_shellReserve hκ
  refine ⟨C, hC, ?_⟩
  intro p g s c₁ cΓ ρ ζ G hρ a τ hreserve
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hB : 0 ≤ 2 * C * jetKernelOneStepSelfConstant * τ ^ 2 := by positivity
  have hcol := hmass ζ G hρ hreserve
  exact sourceRGRawSelfRemainderOperator_of_datumMass g ζ κ ρ s hB
    (fun i => (hcol i).1) (fun i => (hcol i).2.1) (fun i => (hcol i).2.2)

/-- A single source degree threshold gives the `1 / 64` remainder bound
on every shell of every causal sampled member with the same spatial
and Gram constants. The pairing and field normalization are those of
the selected member. The history-certification weight is independent
of the source chart degree weight (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceSelfRemainder_of_causalShellBounds
    {κ c₁ cΓ : ℝ} (hκ : 0 < κ) (hΓ : 0 ≤ cΓ) :
    ∃ ρ₀ > 0, ∀ ρ ≥ ρ₀, ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      (∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)) →
      ∃ L : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace,
        (∀ j, ‖L j‖ ≤ 1 / 64) ∧
        (∀ j v k, HasSum (fun i => v i *
          sourceRGRawSelfRemainderColumn (sourceRGPairing D O.normalizedShells j)
            (O.prescribedHistory.normalization j) κ ρ (infraredScale D.shell j) i k) (L j v k)) ∧
        ∀ j v, (∀ i, i.1 ≠ 0 → v i = 0) → L j v = 0 := by
  obtain ⟨C, hC, hoperator⟩ := sourceRGRawSelfRemainderOperator_of_shellReserve hκ
  obtain ⟨ρ₀, hρ₀, hdegree⟩ := hmsosSampledOneSourceDegreeReserve_of_gramBound cΓ C hΓ hC.le
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ D κFlow ρFlow K O hflow hnorm hsmall hshell
  have hstep (j : ℕ) :
      ∃ L : SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace,
        ‖L‖ ≤ 1 / 64 ∧
        (∀ v k, HasSum (fun i => v i *
          sourceRGRawSelfRemainderColumn (sourceRGPairing D O.normalizedShells j)
            (O.prescribedHistory.normalization j) κ ρ (infraredScale D.shell j) i k) (L v k)) ∧
        ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → L v = 0 := by
    let ζ := O.prescribedHistory.normalization j
    let s := infraredScale D.shell j
    let g := sourceRGPairing D O.normalizedShells j
    have hg : Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ) := (hshell j).1.2
    obtain ⟨G⟩ := hg
    obtain ⟨_, _, hreserve, _, hsmallSelf⟩ := hdegree ρ hρ O hflow hnorm hsmall j
    obtain ⟨L, hL, hcol, hfree⟩ := hoperator ζ G (hρ₀.trans_le hρ) hreserve
    have hL' : ‖L‖ ≤ (1 / 64 : ℝ) := by linarith only [hL, hsmallSelf]
    exact ⟨L, hL', hcol, hfree⟩
  choose L hL hcolumn hquadratic using hstep
  exact ⟨L, hL, hcolumn, hquadratic⟩

/-- The four signed local columns define a bounded map on the full
weighted source space. This uses the same degree reserve as the
single-child remainder, and the map kills every quadratic free
state (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawSelfLocalOperator_of_shellReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ ρ : ℝ} (ζ : ℂ)
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ) :
    let a := Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρ
    a + τ ≤ 4 / 5 →
    ∃ L : SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ),
      ‖L‖ ≤ (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * τ ^ 2 ∧
      (∀ v, HasSum (fun i => v i • sourceRGRawSelfLocalColumn g ζ κ ρ s i) (L v)) ∧
      ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → L v = 0 := by
  intro a τ hreserve
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let B := (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * τ ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  apply sourceRGRawSelfLocalOperator_of_columnBound g ζ κ ρ s hB
  intro i
  by_cases hi : i.1 = 0
  · rw [sourceRGRawSelfLocalColumn_eq_zero_of_quadratic g ζ κ ρ s i hi, norm_zero]
    exact hB
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro w
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro w'
  let U := sourceRGRawWeightedCoordinateKernel κ ρ s i
  let F (f : ℕ) := sourceRGChildMassTerm True (⟨0, by omega⟩ : Fin (f + 2)) κ s 0 U
  let D (f : ℕ) := s * ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
    ∑' y, F f y
  have hF f : Summable (F f) := (sampledSelf_unitDegreeMass hρ G.scale_pos i hi f).1
  have hD f : D f = if f = 2 * i.1 then 1 else 0 :=
    (sampledSelf_unitDegreeMass hρ G.scale_pos i hi f).2
  have hsD : HasSum D 1 := by
    simpa only [hD (2 * i.1), ite_true] using
      (hasSum_single (f := D) (2 * i.1) (fun f hf => by rw [hD, ite_eq_right hf]))
  let α : Fin 2 → JetLeg :=
    ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
  let T (z : JetKernelOneStepCanonicalSelfIndex) (x : Fin 2 → ℤ × ℤ) :=
    ζ⁻¹ * sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 α x
  obtain ⟨hrow, hs, hbound⟩ :=
    sourceRGRawSelfLocalSeries_le_of_degreeMass G hρ ζ U w w' hreserve hF hsD.summable
  change (∑' z, ∑' x, ‖T z x‖) ≤ B * ∑' f, D f at hbound
  rw [hsD.tsum_eq, mul_one] at hbound
  have habs : Summable (fun p : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → ℤ × ℤ) =>
      ‖T p.1 p.2‖) := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow, hs⟩
  have hnormSum : ‖∑' x, ∑' z, T z x‖ ≤ B := by
    have he : (∑' p : (Fin 2 → ℤ × ℤ) × JetKernelOneStepCanonicalSelfIndex, T p.2 p.1) =
        ∑' x, ∑' z, T z x := habs.of_norm.prod_symm.tsum_prod
    rw [← he]
    refine (norm_tsum_le_tsum_norm habs.prod_symm).trans ?_
    calc
      _ = ∑' p : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → ℤ × ℤ), ‖T p.1 p.2‖ :=
        (Equiv.prodComm _ _).tsum_eq _
      _ = _ := habs.tsum_prod
      _ ≤ B := hbound
  simpa only [T, α, tsum_mul_left, sourceRGRawSelfLocalColumn, Pi.smul_apply,
    smul_eq_mul, sourceRGRawBilinearReadout, sourceRGRawSelfColumn] using hnormSum

/-- Choose the degree threshold before the causal member. For any
fixed chart degree above it, the bound on the local operator is fixed
before the member, shell, and source direction. Its columns use the
member's normalized shells and its prescribed field ratios
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceSelfLocal_of_causalShellBounds
    {κ c₁ cΓ : ℝ} (hΓ : 0 ≤ cΓ) :
    ∃ ρ₀ > 0, ∀ ρ ≥ ρ₀, ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
      (∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)) →
      ∃ L : ℕ → SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ),
        (∀ j, ‖L j‖ ≤ (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) ∧
        (∀ j v, HasSum (fun i => v i •
          sourceRGRawSelfLocalColumn (sourceRGPairing D O.normalizedShells j)
            (O.prescribedHistory.normalization j) κ ρ (infraredScale D.shell j) i) (L j v)) ∧
        ∀ j v, (∀ i, i.1 ≠ 0 → v i = 0) → L j v = 0 := by
  obtain ⟨ρ₀, hρ₀, hdegree⟩ :=
    hmsosSampledOneSourceDegreeReserve_of_gramBound cΓ 0 hΓ le_rfl
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ D κFlow ρFlow K O hflow hnorm hsmall hshell
  have hstep (j : ℕ) :
      ∃ L : SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ),
        ‖L‖ ≤ (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ∧
        (∀ v, HasSum (fun i => v i •
          sourceRGRawSelfLocalColumn (sourceRGPairing D O.normalizedShells j)
            (O.prescribedHistory.normalization j) κ ρ (infraredScale D.shell j) i) (L v)) ∧
        ∀ v, (∀ i, i.1 ≠ 0 → v i = 0) → L v = 0 := by
    obtain ⟨G⟩ := (hshell j).1.2
    obtain ⟨_, _, hreserve, _, _⟩ := hdegree ρ hρ O hflow hnorm hsmall j
    exact sourceRGRawSelfLocalOperator_of_shellReserve _
      G (hρ₀.trans_le hρ) hreserve
  choose L hL hsum hfree using hstep
  exact ⟨L, hL, hsum, hfree⟩

/-- On the selected causal flow, construct both signed single-child
blocks with one degree reserve. The common local bound and degree
threshold depend only on the shared shell controls. The free quadratic
trajectory is in the kernel of both blocks (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceSelfBlocks_of_causalShellBounds
    {κ c₁ cΓ : ℝ} (hκ : 0 < κ) (hΓ : 0 ≤ cΓ) :
    ∃ ρ₀ > 0, ∃ B : ℝ, 1 ≤ B ∧
      ∀ ρ ≥ ρ₀, ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow K : ℝ}
        (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
        O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
        (∀ j, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)) →
        ∃ (localMap : ℕ → SourceRGRawSourceSpace →L[ℂ] (Fin 2 → Fin 2 → ℂ))
          (remainderMap : ℕ → SourceRGRawSourceSpace →L[ℂ] SourceRGRawSourceSpace),
          (∀ j, ‖localMap j‖ ≤ B ∧ ‖remainderMap j‖ ≤ 1 / 64) ∧
          (∀ j v, HasSum (fun i => v i •
            sourceRGRawSelfLocalColumn (sourceRGPairing D O.normalizedShells j)
              (O.prescribedHistory.normalization j) κ ρ (infraredScale D.shell j) i)
            (localMap j v)) ∧
          (∀ j v k, HasSum (fun i => v i *
            sourceRGRawSelfRemainderColumn (sourceRGPairing D O.normalizedShells j)
              (O.prescribedHistory.normalization j) κ ρ (infraredScale D.shell j) i k)
            (remainderMap j v k)) ∧
          ∀ j v, (∀ i, i.1 ≠ 0 → v i = 0) → localMap j v = 0 ∧ remainderMap j v = 0 := by
  obtain ⟨ρL, hρL, hLocal⟩ :=
    hmsosSampledOneSourceSelfLocal_of_causalShellBounds (κ := κ) (c₁ := c₁) hΓ
  obtain ⟨ρR, hρR, hRemainder⟩ :=
    hmsosSampledOneSourceSelfRemainder_of_causalShellBounds (c₁ := c₁) hκ hΓ
  let B := max 1 ((4 / ρL ^ 2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρL) ^ 2)
  refine ⟨max ρL ρR, hρL.trans_le (le_max_left _ _), B, le_max_left _ _, ?_⟩
  intro ρ hρ D κFlow ρFlow K O hflow hnorm hsmall hshell
  have hρL' := (le_max_left ρL ρR).trans hρ
  have hρR' := (le_max_right ρL ρR).trans hρ
  obtain ⟨L, hL, hLsum, hLzero⟩ := hLocal ρ hρL' O hflow hnorm hsmall hshell
  obtain ⟨R, hR, hRsum, hRzero⟩ := hRemainder ρ hρR' O hflow hnorm hsmall hshell
  have hρpos := hρL.trans_le hρL'
  have hc : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have h₁ : 4 / ρ ^ 2 ≤ 4 / ρL ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hρL)
      (pow_le_pow_left₀ hρL.le hρL' 2)
  have h₂ : (Real.sqrt cΓ / ρ) ^ 2 ≤ (Real.sqrt cΓ / ρL) ^ 2 := by
    apply pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hρpos.le)
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hρL hρL'
  have hbound : (4 / ρ ^ 2) * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 ≤ B := by
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hc) h₂ (sq_nonneg _) (by positivity)
  exact ⟨L, R, fun j => ⟨(hL j).trans hbound, hR j⟩, hLsum, hRsum,
    fun j v hv => ⟨hLzero j v hv, hRzero j v hv⟩⟩

end TiltedIsing.Impl.RG
