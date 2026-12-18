-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceGlobalGevrey
public import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization

import Mathlib.Tactic

/-!
# Uniform global Gevrey bounds for the dressed source family

The source's local corrections have one Gevrey bound on the whole parameter ball. This module
periodizes those corrections with moving centers and combines them with the fixed bare symbol,
retaining common constants (§5.4.3 [`sec:physical-matching`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff
open scoped Topology
open Filter

private theorem uniformGevreyTwoFamily_comp_linearMap
    {ι : Type*} {f : ι → ℝ × ℝ → ℂ}
    (hf : UniformGevreyTwoFamily ι ℂ f)
    (L : ι → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (T : ℝ)
    (hT : 0 ≤ T) (hL : ∀ i, ‖L i‖ ≤ T) :
    UniformGevreyTwoFamily ι ℂ (fun i q => f i (L i q)) := by
  obtain ⟨C, R, hC, hR, hsm, hbound⟩ := hf
  let S : ℝ := R * (T + 1)
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨C, S, hC, hS, ?_, ?_⟩
  · intro i
    exact ContDiff.comp_continuousLinearMap (f := f i) (g := L i) (hsm i)
  · intro i n q
    have hfN : ContDiff ℝ (n : ℕ∞ω) (f i) := (hsm i).of_le (by simp)
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
      (f := f i) (i := n) (L i) hfN q (show (n : ℕ∞ω) ≤ (n : ℕ∞ω) by rfl)
    have hnorm : ‖iteratedFDeriv ℝ n (fun z => f i (L i z)) q‖ ≤
        ‖iteratedFDeriv ℝ n (f i) (L i q)‖ * ‖L i‖ ^ n := by
      change ‖iteratedFDeriv ℝ n (f i ∘ L i) q‖ ≤ _
      rw [hcomp]
      calc
        _ ≤ ‖iteratedFDeriv ℝ n (f i) (L i q)‖ * ∏ _k : Fin n, ‖L i‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = _ := by simp
    have hpow : R ^ n * ‖L i‖ ^ n ≤ S ^ n := by
      have hnorm : ‖L i‖ ≤ T + 1 := by linarith [hL i]
      calc
        R ^ n * ‖L i‖ ^ n ≤ R ^ n * (T + 1) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg (L i)) hnorm n) (by positivity)
        _ = S ^ n := by simp [S, mul_pow]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n (f i) (L i q)‖ * ‖L i‖ ^ n := hnorm
      _ ≤ (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) * ‖L i‖ ^ n :=
        mul_le_mul_of_nonneg_right (hbound i n (L i q)) (by positivity)
      _ = C * (R ^ n * ‖L i‖ ^ n) * (Nat.factorial n : ℝ) ^ 2 := by ring
      _ ≤ C * S ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC.le) (sq_nonneg _)

private theorem uniformGevreyTwoFamily_postcompose
    {ι : Type*} {f : ι → ℝ × ℝ → ℂ}
    (hf : UniformGevreyTwoFamily ι ℂ f)
    (L : ℂ →L[ℝ] ℂ) :
    UniformGevreyTwoFamily ι ℂ (fun i q => L (f i q)) := by
  obtain ⟨C, R, hC, hR, hsm, hbound⟩ := hf
  let C' : ℝ := C * (‖L‖ + 1)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', R, hC', hR, ?_, ?_⟩
  · intro i
    exact L.contDiff.comp (hsm i)
  · intro i n q
    have hfN : ContDiffAt ℝ (n : ℕ∞ω) (f i) q :=
      (hsm i).contDiffAt.of_le (by simp)
    have hcomp := L.iteratedFDeriv_comp_left (x := q) hfN le_rfl
    change ‖iteratedFDeriv ℝ n (L ∘ f i) q‖ ≤ _
    rw [hcomp]
    calc
      ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ n (f i) q)‖ ≤
          ‖L‖ * ‖iteratedFDeriv ℝ n (f i) q‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ (‖L‖ + 1) *
          (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) := by
        have hLn : ‖L‖ ≤ ‖L‖ + 1 := by linarith [norm_nonneg L]
        have hbase : 0 ≤ C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by positivity
        calc
          _ ≤ ‖L‖ * (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hbound i n q) (norm_nonneg L)
          _ ≤ (‖L‖ + 1) * (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hLn hbase
      _ = C' * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by simp [C']; ring

private theorem uniformGevreyTwoFamily_reflectStar
    {ι : Type*} {f : ι → ℝ × ℝ → ℂ}
    (hf : UniformGevreyTwoFamily ι ℂ f) :
    UniformGevreyTwoFamily ι ℂ (fun i q => star (f i (-q.1, -q.2))) := by
  let N : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hN : ∀ q, N q = (-q.1, -q.2) := by
    intro q
    ext <;> simp [N]
  have hNnorm : ‖N‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : 0 ≤ (1 : ℝ))
    intro q
    rw [hN]
    have hq₁ : |q.1| ≤ ‖q‖ := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using
        (le_max_left |q.1| |q.2| : |q.1| ≤ max |q.1| |q.2|)
    have hq₂ : |q.2| ≤ ‖q‖ := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using
        (le_max_right |q.1| |q.2| : |q.2| ≤ max |q.1| |q.2|)
    simpa [Prod.norm_def, Real.norm_eq_abs] using max_le hq₁ hq₂
  have hpre := uniformGevreyTwoFamily_comp_linearMap hf (fun _ => N) 1
    (by norm_num) (by intro i; exact hNnorm)
  let J : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearMap
  have hpost := uniformGevreyTwoFamily_postcompose hpre J
  have hfun : (fun i q => J (f i (N q))) =
      (fun i q => star (f i (-q.1, -q.2))) := by
    funext i q
    simp [J, hN, Complex.conjLIE_apply]
  rw [hfun] at hpost
  exact hpost

private theorem uniformGevreyTwoFamily_periodicChartDifference
    {ι : Type*} (f : ι → ℝ × ℝ → ℂ)
    (p : ι → ℝ × ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hf : UniformGevreyTwoFamily ι ℂ f)
    (hzero : ∀ i q, R < momentumNorm q → f i q = 0) :
    UniformGevreyTwoFamily ι ℂ
      (fun i k => f i (physicalTorusChartDifference k (p i))) := by
  obtain ⟨C, B, hC, hB, hsm, hbound⟩ := hf
  refine ⟨C, B, hC, hB, ?_, ?_⟩
  · intro i
    let W : ℝ × ℝ → ℂ := fun k => f i (physicalTorusChartDifference k (p i))
    have hWAt : ∀ k, ContDiffAt ℝ ∞ W k := by
      intro k
      by_cases h₁ : physicalChartFloorCoordinate1 (p i) k =
          (⌊physicalChartFloorCoordinate1 (p i) k⌋ : ℤ)
      · have hz := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
          (f := f i) R hR hRpi (hzero i) k (p i) (Or.inl h₁)
        exact contDiff_const.contDiffAt.congr_of_eventuallyEq hz
      · by_cases h₂ : physicalChartFloorCoordinate2 (p i) k =
            (⌊physicalChartFloorCoordinate2 (p i) k⌋ : ℤ)
        · have hz := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
            (f := f i) R hR hRpi (hzero i) k (p i) (Or.inr h₂)
          exact contDiff_const.contDiffAt.congr_of_eventuallyEq hz
        · obtain ⟨m, n, _, hwrap⟩ :=
            physicalTorusChartDifference_eventually_affine k (p i) h₁ h₂
          let G : ℝ × ℝ → ℂ := fun z => f i
            (z - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
          have hG : ContDiff ℝ ∞ G := (hsm i).comp (by fun_prop)
          have hEq : W =ᶠ[𝓝 k] G := by
            filter_upwards [hwrap] with z hz
            exact congrArg (f i) hz
          exact hG.contDiffAt.congr_of_eventuallyEq hEq
    exact contDiff_iff_contDiffAt.mpr hWAt
  · intro i n k
    let W : ℝ × ℝ → ℂ := fun z => f i (physicalTorusChartDifference z (p i))
    change ‖iteratedFDeriv ℝ n W k‖ ≤ C * B ^ n * (Nat.factorial n : ℝ) ^ 2
    by_cases h₁ : physicalChartFloorCoordinate1 (p i) k =
        (⌊physicalChartFloorCoordinate1 (p i) k⌋ : ℤ)
    · have hz := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
        (f := f i) R hR hRpi (hzero i) k (p i) (Or.inl h₁)
      rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
      simp
      positivity
    · by_cases h₂ : physicalChartFloorCoordinate2 (p i) k =
          (⌊physicalChartFloorCoordinate2 (p i) k⌋ : ℤ)
      · have hz := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
          (f := f i) R hR hRpi (hzero i) k (p i) (Or.inr h₂)
        rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
        simp
        positivity
      · obtain ⟨m, b, _, hwrap⟩ :=
          physicalTorusChartDifference_eventually_affine k (p i) h₁ h₂
        let G : ℝ × ℝ → ℂ := fun z => f i
          (z - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (b : ℝ)))
        have hEq : W =ᶠ[𝓝 k] G := by
          filter_upwards [hwrap] with z hz
          exact congrArg (f i) hz
        rw [(hEq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds]
        have htranslate : iteratedFDeriv ℝ n G k = iteratedFDeriv ℝ n (f i)
            (k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (b : ℝ))) := by
          have hG : G = fun z => f i
              (z - (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (b : ℝ)))) := by
            funext z
            dsimp [G]
            congr 1
            simp only [sub_eq_add_neg]
            abel
          rw [hG]
          have harg : k - (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (b : ℝ))) =
              k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (b : ℝ)) := by
            simp only [sub_eq_add_neg]
            abel
          rw [← harg]
          exact iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := f i) n
            (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (b : ℝ))) k
        rw [htranslate]
        exact hbound i n _

private theorem uniformGevreyTwoFamily_sub
    {ι : Type*} {f g : ι → ℝ × ℝ → ℂ}
    (hf : UniformGevreyTwoFamily ι ℂ f)
    (hg : UniformGevreyTwoFamily ι ℂ g) :
    UniformGevreyTwoFamily ι ℂ (fun i q => f i q - g i q) := by
  obtain ⟨Cf, Rf, hCf, hRf, hfs, hfb⟩ := hf
  obtain ⟨Cg, Rg, hCg, hRg, hgs, hgb⟩ := hg
  let C := Cf + Cg
  let R := max Rf Rg
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : 0 < R := lt_of_lt_of_le hRf (le_max_left _ _)
  refine ⟨C, R, hC, hR, ?_, ?_⟩
  · intro i
    exact (hfs i).sub (hgs i)
  · intro i n q
    have hfN : ContDiffAt ℝ (n : ℕ∞ω) (f i) q :=
      (hfs i).contDiffAt.of_le (by simp)
    have hgN : ContDiffAt ℝ (n : ℕ∞ω) (g i) q :=
      (hgs i).contDiffAt.of_le (by simp)
    have hp : Rf ^ n ≤ R ^ n := pow_le_pow_left₀ hRf.le (le_max_left _ _) n
    have hq : Rg ^ n ≤ R ^ n := pow_le_pow_left₀ hRg.le (le_max_right _ _) n
    change ‖iteratedFDeriv ℝ n (fun z => f i z - g i z) q‖ ≤ _
    have hfun : (fun z => f i z - g i z) = f i - g i := by
      funext z
      rfl
    rw [hfun]
    rw [iteratedFDeriv_sub_apply (i := n) hfN hgN]
    calc
      ‖iteratedFDeriv ℝ n (f i) q - iteratedFDeriv ℝ n (g i) q‖ ≤
          ‖iteratedFDeriv ℝ n (f i) q‖ + ‖iteratedFDeriv ℝ n (g i) q‖ := norm_sub_le _ _
      _ ≤ Cf * R ^ n * (Nat.factorial n : ℝ) ^ 2 +
          Cg * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        let fact : ℝ := (Nat.factorial n : ℝ)
        have hfact : 0 ≤ fact ^ 2 := sq_nonneg fact
        have hCfBound : Cf * Rf ^ n * fact ^ 2 ≤ Cf * R ^ n * fact ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp hCf.le) hfact
        have hCgBound : Cg * Rg ^ n * fact ^ 2 ≤ Cg * R ^ n * fact ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq hCg.le) hfact
        calc
          _ ≤ Cf * Rf ^ n * fact ^ 2 + Cg * Rg ^ n * fact ^ 2 :=
            add_le_add (hfb i n q) (hgb i n q)
          _ ≤ Cf * R ^ n * fact ^ 2 + Cg * R ^ n * fact ^ 2 :=
            add_le_add hCfBound hCgBound
          _ = Cf * R ^ n * (Nat.factorial n : ℝ) ^ 2 +
              Cg * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by rfl
      _ = C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by simp [C]; ring

@[expose] noncomputable def dressedSourceFamilyParameter
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    DressedSourceParameter F.toSourceFamily.s₀.1 F.toSourceFamily.bStar :=
  F.sourceParameter y

@[expose] noncomputable def dressedSourceFamilySetup
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : PhysicalDispersionSetup :=
  dressedDispersionSourceFamilySetup F.toSourceFamily (dressedSourceFamilyParameter F y)

private noncomputable def dressedSourceFamilyPlusLocal
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) : ℂ :=
  (physicalDispersionAdaptedCutoff (dressedSourceFamilySetup F y) q : ℂ) *
    physicalDispersionJetPlus (dressedSourceFamilySetup F y) q

private noncomputable def dressedSourceFamilyMinusLocal
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) : ℂ :=
  (physicalDispersionAdaptedCutoff (dressedSourceFamilySetup F y) q : ℂ) *
    physicalDispersionJetMinus (dressedSourceFamilySetup F y) q

private theorem dressedSourceFamilyMinusLocal_eq_star_reflect
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    dressedSourceFamilyMinusLocal F y q = star (dressedSourceFamilyPlusLocal F y (-q.1,-q.2)) := by
  let P := dressedSourceFamilySetup F y
  have hcutEven : physicalDispersionAdaptedCutoff P (-q.1,-q.2) =
      physicalDispersionAdaptedCutoff P q := by
    have hcoord : physicalDispersionCoordinateMap P (-q.1,-q.2) =
        -physicalDispersionCoordinateMap P q := by
      ext <;> simp [physicalDispersionCoordinateMap, physicalDispersionLinearPlus,
        Complex.neg_re, Complex.neg_im] <;> ring
    unfold physicalDispersionAdaptedCutoff
    rw [hcoord]
    have hs : ((-(physicalDispersionCoordinateMap P q).1) / P.s0.1,
        (-(physicalDispersionCoordinateMap P q).2) / P.s0.1) =
        -((physicalDispersionCoordinateMap P q).1 / P.s0.1,
          (physicalDispersionCoordinateMap P q).2 / P.s0.1) := by
      ext <;> simp <;> ring
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [hs]
    exact P.chiEven _
  change (physicalDispersionAdaptedCutoff P q : ℂ) *
      physicalDispersionJetMinus P q = _
  calc
    _ = (physicalDispersionAdaptedCutoff P (-q.1,-q.2) : ℂ) *
        star (physicalDispersionJetPlus P (-q.1,-q.2)) := by
      rw [hcutEven, physicalDispersionJetMinus]
    _ = star ((physicalDispersionAdaptedCutoff P (-q.1,-q.2) : ℂ) *
        physicalDispersionJetPlus P (-q.1,-q.2)) := by simp [map_mul, Complex.conj_ofReal]

private theorem dressedSourceFamilyPlusLocal_zero_outside
    (F : DressedDispersionSourceFamilySmall) :
    ∀ y q, (dressedSourceChartControl F.source).matrixBound * F.s₀.1 <
      momentumNorm q → dressedSourceFamilyPlusLocal F y q = 0 := by
  let C := dressedSourceChartControl F.source
  let R := C.matrixBound * F.s₀.1
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have heps := dressedSourceContinuityEpsilon_spec F.source
  have hsChart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := heps.2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := heps.2.1
      _ = C.scaleBound := rfl
  intro y q hq
  by_contra hn
  have hcutP : physicalDispersionAdaptedCutoff (dressedSourceFamilySetup F y) q ≠ 0 := by
    intro hz
    apply hn
    simp [dressedSourceFamilyPlusLocal, hz]
  have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q ≠ 0 := by
    have heq := dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily
      (dressedSourceFamilyParameter F y) q
    intro hz
    apply hcutP
    have heq' : physicalDispersionAdaptedCutoff (dressedSourceFamilySetup F y) q =
        dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q := by
      simpa [dressedSourceFamilySetup, dressedSourceFamilyParameter,
        DressedDispersionSourceFamilySmall.sourceParameter,
        DressedDispersionSourceFamilySmall.toSourceFamily] using heq
    rw [heq', hz]
  have hsupport := C.plusSupport F.s₀.1 F.s₀.property hsChart F.bStar F.bStar_pos
    hbChart y.1 y.2 q hcut
  exact (not_lt_of_ge hsupport) hq

private theorem dressedSourceFamilyMinusLocal_zero_outside
    (F : DressedDispersionSourceFamilySmall) :
    ∀ y q, (dressedSourceChartControl F.source).matrixBound * F.s₀.1 <
      momentumNorm q → dressedSourceFamilyMinusLocal F y q = 0 := by
  intro y q hq
  rw [dressedSourceFamilyMinusLocal_eq_star_reflect]
  have hneg : (dressedSourceChartControl F.source).matrixBound * F.s₀.1 <
      momentumNorm (-q.1,-q.2) := by simpa [momentumNorm] using hq
  rw [dressedSourceFamilyPlusLocal_zero_outside F y (-q.1,-q.2) hneg]
  simp

/-- Uniform global Gevrey-two control of the physical dressed dispersion, derived from the bare
source family. This is a family-level input for the full dressed-dispersion lemma, not that
aggregate node (§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.physicalDressedDispersion_uniformGevreyTwo
    (F : DressedDispersionSourceFamilySmall) :
    UniformGevreyTwoFamily (DressedSourceParameter F.s₀.1 F.bStar) ℂ
      (fun y k => physicalDressedDispersion (dressedSourceFamilySetup F y) k) := by
  let ι := DressedSourceParameter F.s₀.1 F.bStar
  let pplus : ι → ℝ × ℝ := fun y => physicalDispersionPlusCenter (dressedSourceFamilySetup F y)
  let pminus : ι → ℝ × ℝ := fun y => physicalDispersionMinusCenter (dressedSourceFamilySetup F y)
  let R : ℝ := (dressedSourceChartControl F.source).matrixBound * F.s₀.1
  have hR : 0 ≤ R := by
    dsimp [R]
    exact (mul_pos (dressedSourceChartControl F.source).matrixBound_pos F.s₀.property).le
  have hRpi : R < Real.pi := by
    have hepspi := dressedSourceContinuityEpsilon_support_scale F.source
    have hsmall := dressedDispersionSourceSmallScale_spec F.source
    have hs0 : F.s₀.1 ≤ Real.pi /
        ((dressedSourceChartControl F.source).matrixBound + 1) :=
      F.s₀_small.trans (hsmall.2.1.trans hepspi)
    have hK := (dressedSourceChartControl F.source).matrixBound_pos
    have hfrac : (dressedSourceChartControl F.source).matrixBound /
        ((dressedSourceChartControl F.source).matrixBound + 1) < 1 := by
      have hden : 0 < (dressedSourceChartControl F.source).matrixBound + 1 := by
        linarith [(dressedSourceChartControl F.source).matrixBound_pos]
      rw [div_lt_one hden]
      linarith
    have hprod : R ≤ Real.pi *
        ((dressedSourceChartControl F.source).matrixBound /
          ((dressedSourceChartControl F.source).matrixBound + 1)) := by
      dsimp [R]
      calc
        _ ≤ (dressedSourceChartControl F.source).matrixBound *
            (Real.pi / ((dressedSourceChartControl F.source).matrixBound + 1)) :=
              mul_le_mul_of_nonneg_left hs0 hK.le
        _ = _ := by ring
    exact hprod.trans_lt (by nlinarith [Real.pi_pos, hfrac])
  have hzeroPlus : ∀ y q, R < momentumNorm q → dressedSourceFamilyPlusLocal F y q = 0 := by
    simpa [R] using dressedSourceFamilyPlusLocal_zero_outside F
  have hzeroMinus : ∀ y q, R < momentumNorm q → dressedSourceFamilyMinusLocal F y q = 0 := by
    simpa [R] using dressedSourceFamilyMinusLocal_zero_outside F
  have hplus := F.physicalPlusLocal_uniformGevreyTwo
  have hminus := uniformGevreyTwoFamily_reflectStar hplus
  have hminusEq :
      (fun y q => dressedSourceFamilyMinusLocal F y q) =
        (fun y q => star (dressedSourceFamilyPlusLocal F y (-q.1,-q.2))) := by
    funext y q
    exact dressedSourceFamilyMinusLocal_eq_star_reflect F y q
  have hminusFamily : UniformGevreyTwoFamily ι ℂ
      (fun y q => dressedSourceFamilyMinusLocal F y q) := by
    rw [hminusEq]
    exact hminus
  have hplusPeriodic := uniformGevreyTwoFamily_periodicChartDifference
    (f := dressedSourceFamilyPlusLocal F) pplus R hR hRpi hplus hzeroPlus
  have hminusPeriodic := uniformGevreyTwoFamily_periodicChartDifference
    (f := dressedSourceFamilyMinusLocal F) pminus R hR hRpi hminusFamily hzeroMinus
  let bare : ι → ℝ × ℝ → ℂ := fun y q =>
    (dressedSourceFamilySetup F y).mu q
  have hmuEq (y : ι) : (dressedSourceFamilySetup F y).mu =
      fun q => F.source.chart.D.μ (physicalPlaneToComplex q) := by
    funext q
    rfl
  obtain ⟨hbareSmooth, ⟨Cb, Bb, hCb, hBb, hbareBound⟩⟩ :=
    F.source.bareMomentumGevreyTwo
  have hbareUniform : UniformGevreyTwoFamily ι ℂ bare := by
    refine ⟨Cb, Bb, hCb, hBb, ?_, ?_⟩
    · intro y
      change ContDiff ℝ ∞ (fun q => (dressedSourceFamilySetup F y).mu q)
      rw [hmuEq y]
      exact hbareSmooth
    · intro y n q
      change ‖iteratedFDeriv ℝ n (fun z => (dressedSourceFamilySetup F y).mu z) q‖ ≤ _
      rw [hmuEq y]
      exact hbareBound n q
  have hminusOne : UniformGevreyTwoFamily ι ℂ (fun y k =>
      dressedSourceFamilyMinusLocal F y
        (physicalTorusChartDifference k (pminus y))) := hminusPeriodic
  have hplusOne : UniformGevreyTwoFamily ι ℂ (fun y k =>
      dressedSourceFamilyPlusLocal F y
        (physicalTorusChartDifference k (pplus y))) := hplusPeriodic
  have hsubPlus := uniformGevreyTwoFamily_sub hbareUniform hplusOne
  have hsubBoth := uniformGevreyTwoFamily_sub hsubPlus hminusOne
  have hformula : (fun y k => physicalDressedDispersion (dressedSourceFamilySetup F y) k) =
      (fun y k => (bare y k -
        dressedSourceFamilyPlusLocal F y (physicalTorusChartDifference k (pplus y))) -
        dressedSourceFamilyMinusLocal F y
          (physicalTorusChartDifference k (pminus y))) := by
    funext y k
    simp [bare, pplus, pminus, dressedSourceFamilyPlusLocal,
      dressedSourceFamilyMinusLocal, dressedSourceFamilySetup,
      physicalDressedDispersion, physicalDispersionPlusCenter,
      physicalDispersionMinusCenter, physicalDispersionPoint,
      physicalDispersionPlusPoint,
      Complex.equivRealProd]
  rw [hformula]
  exact hsubBoth

end TiltedIsing.Impl.RG

/-! ## Uniform dressed-dispersion Gevrey helper, not the aggregate node -/

/-
Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.physicalDressedDispersion_uniformGevreyTwo
    (F : DressedDispersionSourceFamilySmall) :
    UniformGevreyTwoFamily (DressedSourceParameter F.s₀.1 F.bStar) ℂ
      (fun y k => physicalDressedDispersion (dressedSourceFamilySetup F y) k)
```

* Bare periodic Gevrey source hypothesis: `F.source.bareMomentumGevreyTwo`, from §5.4.1 [`sec:infrared-scales`].
* Moving parameter quantifier: `y : DressedSourceParameter F.s₀.1 F.bStar`, §5.4.3 [`sec:physical-matching`].
* Plus local chart correction and its common factorial-square derivative bounds:
  `F.physicalPlusLocal_uniformGevreyTwo`, §5.4.3 [`sec:physical-matching`].
* Minus paired correction: the conjugate reflection identity, with the same derivative bounds,
  eq. (5.21) [`eq:physical-dispersion`].
* Moving centers and torus chart extension: `pplus`, `pminus`, and `physicalTorusChartDifference`,
  with the uniform support radius from the source chart control, §5.4.3 [`sec:physical-matching`].
* Dressed dispersion conclusion: the displayed uniform Gevrey family, §5.4.3 [`sec:physical-matching`].

This helper supplies a family-level Gevrey input. It does not assert the aggregate
`lem:dressed-dispersion-family` node.
-/

