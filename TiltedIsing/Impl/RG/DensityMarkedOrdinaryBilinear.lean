-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMarkedOrdinaryContraction
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumZeroJet
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticProjectionIdentity
import TiltedIsing.Impl.RG.DensityOuterAbsoluteMass
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The outgoing bilinear read of a signed marked datum is unchanged by
adapted replacement of its ordinary background. -/
theorem sourceRGRawColorContraction_bilinearReadout_eq_of_markedDiscMass_and_ordinaryAction
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    {K L : JetKernel D.shell.p} (hAct : (sourceRGActionSetoid D j).r K L)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (w w' : Fin 2) :
    let g := sourceRGPairing D shells j
    let C (V : JetKernel D.shell.p) :=
      sourceRGRawColorContraction g (r + 1) d (Function.update (fun _ => V.value) root U)
    sourceRGRawBilinearReadout (C K) w w' = sourceRGRawBilinearReadout (C L) w w' := by
  intro g C
  by_cases hd : d.external = 2
  · let A (V : JetKernel D.shell.p) := jetKernelOneStepAlternatingContraction
      (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (Function.update (fun _ => V.value) root U))
    let b : Fin d.external → Fin 4 := fun i => ![jetBlackLabel w, jetWhiteLabel w'] (Fin.cast hd i)
    have he (V : JetKernel D.shell.p) : sourceRGRawBilinearReadout (C V) w w' =
        ∑' x, C V d.external (fun i => (b i, JetMultiIndex.zero)) x := by
      change (∑' x, sourceRGRawSector (A V) 2 ![(jetBlackLabel w, JetMultiIndex.zero),
        (jetWhiteLabel w', JetMultiIndex.zero)] x) =
          ∑' x, sourceRGRawSector (A V) d.external (fun i => (b i, JetMultiIndex.zero)) x
      simp only [sourceRGRawSector_bilinear_tsum hd (A V) w w', b]
      apply tsum_congr
      intro x
      rw [sourceRGRawSector, dite_eq_left rfl]
    rw [he K, he L]
    have h₀ : (0 : ℂ) ∈ jetAdaptedLowRegion D (j + 1) := by
      have hp : 0 ≤ infraredScale D.shell (j + 1) :=
        div_nonneg D.shell.dStar.property.le (by positivity)
      change momentumNorm (D.A (0 : ℝ × ℝ)) ≤ _
      rw [map_zero]
      simpa [momentumNorm] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp
    apply sourceRGRaw_zeroJetPositionSum_eq_of_fullLowPairing
      (R := Real.pi) (S := jetAdaptedLowRegion D (j + 1)) (C K) (C L) Real.pi_pos.le h₀ b
    intro φ hφ
    exact sourceRGRawColorContraction_tested_eq_of_markedDiscMass_and_ordinaryAction
      D shells j H hs hρ d root hAct hK hL U hU le_rfl φ hφ
  · have hz (V : JetKernel D.shell.p) α x : C V 2 α x = 0 := dite_eq_right (Ne.symm hd)
    simp only [sourceRGRawBilinearReadout, hz, tsum_zero]

private theorem sourceRGRawMarkedContraction_bilinearReadout_eq_self_add_canonical
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V U : SourceRGRawKernel) (w w' : Fin 2) :
    let I := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
    let A : Fin 2 → JetLeg := ![(jetBlackLabel w, JetMultiIndex.zero),
      (jetWhiteLabel w', JetMultiIndex.zero)]
    let self (x : Fin 2 → ℤ × ℤ) := ∑' z : JetKernelOneStepCanonicalSelfIndex,
      sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 A x
    let branch : SourceRGRawKernel := fun n α x =>
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
          sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V) i U) n α x
    let T := sourceRGRawCanonicalLocalTerm g 1 V U w w'
    Summable self → Summable (branch 2 A) → Summable (fun v => ‖T v‖) →
    sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V U) w w' =
      (∑' x, self x) + ∑' i : I, ∑' x, T (i, x) := by
  intro I A self branch T hSelf hBranch hMass
  have hSwap : sourceRGRawBilinearReadout branch w w' = ∑' i : I, ∑' x, T (i, x) := by
    rw [← hMass.of_norm.tsum_prod]
    simpa only [inv_one, one_mul] using
      sourceRGRawBilinearReadout_branching_eq_tsum_of_canonicalMass g 1 V U w w' hMass
  change (∑' x, (self x + branch 2 A x)) = _
  rw [hSelf.tsum_add hBranch]
  exact congrArg ((∑' x, self x) + ·) hSwap

/-- The complete signed marked contraction has the same local bilinear
readout after replacement of the ordinary background. The ordinary norm
reserves provide absolute summability over all arities and positions. -/
theorem sourceRGRawMarkedContraction_bilinearReadout_eq_of_ordinaryAction_and_reserve
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {K L : JetKernel D.shell.p} (hAct : (sourceRGActionSetoid D j).r K L)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (hKsmall : (c₁ / cΓ) * (K.normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 2)
    (hLsmall : (c₁ / cΓ) * (L.normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (w w' : Fin 2) :
    let g := sourceRGPairing D shells j
    sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g K.value U) w w' =
      sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g L.value U) w w' := by
  intro g
  obtain ⟨G⟩ := H.1.2
  let I := Σ r : ℕ, Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)
  let A : Fin 2 → JetLeg := ![(jetBlackLabel w, JetMultiIndex.zero),
    (jetWhiteLabel w', JetMultiIndex.zero)]
  let self (x : Fin 2 → ℤ × ℤ) := ∑' z : JetKernelOneStepCanonicalSelfIndex,
    sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 A x
  let branch (V : JetKernel D.shell.p) : SourceRGRawKernel := fun n α x =>
    ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
      ((r + 2).factorial : ℂ)⁻¹ * ∑ i : Fin (r + 2),
        sourceRGRawColorContraction g (r + 2) d (Function.update (fun _ => V.value) i U) n α x
  let T (V : JetKernel D.shell.p) := sourceRGRawCanonicalLocalTerm g 1 V.value U w w'
  have hSqrt : Real.sqrt (1 / 2 : ℝ) ≤ 11 / 15 := Real.sqrt_le_iff.mpr (by norm_num)
  have hSelfReserve : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5 := by
    linarith only [hSqrt, hReserve]
  have hSelf : Summable self :=
    (sourceRGRawSelfCorrection_absoluteMass_le_of_discMass G hρ hSelfReserve U w w' hU).1.of_norm
  have hTerms (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
      (hVsmall : (c₁ / cΓ) * (V.normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 2) :
      Summable (fun v => ‖T V v‖) := by
    have h := (sourceRGRawLocalSeries_le_of_correctionMass G hρ 1
      (by simpa only [inv_one, norm_one] using hReserve) V hV hVsmall U w w' hU).1
    exact (sourceRGRawCanonicalLocalTerm_summable_of_countedMass g 1 V.value U w w' h).1
  have hRead (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
      (hVsmall : (c₁ / cΓ) * (V.normAt κ ρ (infraredScale D.shell j)).toReal ≤ 1 / 2) :
      sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value U) w w' =
        (∑' x, self x) + ∑' i : I, ∑' x, T V (i, x) := by
    have hBranch : Summable (branch V 2 A) :=
      (sourceRGRawMarkedBranching_absoluteMass_le_of_correctionMass
        G hρ hReserve V hV hVsmall U w w' hU).1.of_norm
    have hMass := hTerms V hV hVsmall
    exact sourceRGRawMarkedContraction_bilinearReadout_eq_self_add_canonical
      g V.value U w w' hSelf hBranch hMass
  refine (hRead K hK hKsmall).trans ((congrArg ((∑' x, self x) + ·) ?_).trans
    (hRead L hL hLsmall).symm)
  apply tsum_congr
  rintro ⟨r, d, i⟩
  simp only [T, sourceRGRawCanonicalLocalTerm, inv_one, one_mul, tsum_mul_left]
  exact congrArg (((r + 2).factorial : ℂ)⁻¹ * ·)
    (sourceRGRawColorContraction_bilinearReadout_eq_of_markedDiscMass_and_ordinaryAction
      D shells j H hs hρ (r := r + 1) d i hAct hK hL U hU w w')

end TiltedIsing.Impl.RG
