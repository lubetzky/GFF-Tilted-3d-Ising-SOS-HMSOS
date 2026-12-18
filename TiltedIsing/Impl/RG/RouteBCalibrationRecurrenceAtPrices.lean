-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPeriodInputs
public import TiltedIsing.Impl.RG.RouteBCalibrationFiniteMarkedAtPrices
public import TiltedIsing.Impl.RG.RouteBUniformItem5ScalarExhaustion

import all TiltedIsing.Impl.RG.RouteBCalibrationFiniteMarkedAtPrices
import TiltedIsing.Impl.RG.RouteBCalibrationProductionAtPrices
import TiltedIsing.Impl.RG.RouteBRecurrenceCommonReserves
import TiltedIsing.Impl.RG.RouteBRecurrenceUniform
import TiltedIsing.Impl.RG.RouteBRecurrenceUniformActivity
import Mathlib.Tactic

/-! # Route B tail recurrence at the admitted receiving prices -/

public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

open Item5PrescribedExpansion

/-- One activity cutoff serves every physical chart and source order at
the fixed receiving prices. The reference shell limits hold on the
transported annular profiles above a common dilation floor. -/
theorem packet9RouteBUniformSubwordRecurrence_of_calibrationAtPrices_and_shellLimits
    {c₁ cΓ b δ₀ B₀ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hδ₀ : 0 < δ₀) (hB₀ : 1 ≤ B₀) :
    ∃ δRec : ℝ, 0 < δRec ∧ δRec ≤ δ₀ ∧
    ∀ {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    (AD : AdaptedInfraredCutoffData) {u : ℝ} {c : Fin 3 → Bool → ℂ},
    (∀ (m : ℕ), 3 ≤ m → ∀ ε R S, ∃ k₀ : ℕ+,
      ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ (k : ℕ+), k₀ ≤ k →
        Packet9PlaneShellLimits (physicalNativeShellChart AD) u
          (fun i ω => packet9TransportedSourceR c (a i) k ω)) →
    ∀ {κ₀ rate τ CU : ℝ},
    0 < rate →
    rate ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose →
    0 ≤ τ → rate + 12 * τ ≤ κ₀ →
    (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ →
    1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    let G := physicalKernelChart AD false
    Item5FiniteUnitBound G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) δ₀ CU →
    (∀ m, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b δ₀ B₀ m E ET S ST) →
    (∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∃ (k₀ : ℕ+) (lam Q δ : ℝ) (Y P : Item5PrescribedExpansion G),
        0 < lam ∧ 0 ≤ Q ∧
        Packet9RouteBLowShellCalibration B (physicalNativeShellChart AD) u c G Y P m ε R S k₀
          lam Q κ₀ (2 * b) δRec c₁ cΓ 1 1 1 1 δ) →
    Packet9RouteBUniformSubwordRecurrence B (physicalNativeShellChart AD) u c := by
  have hB₀₀ : 0 ≤ B₀ := zero_le_one.trans hB₀
  let ell := (1 / 192 : ℝ)
  have hell : 0 < ell := by norm_num [ell]
  have hell' : ell ≤ 1 / 192 := le_rfl
  have hα : decay (3 / 4) < decay (1 / 4) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  obtain ⟨δRec, hδRec, hδε, hAct⟩ := packet9_uniformActivityThreshold hδ₀
    (Cz := 1) (H := B₀ + (6 * b ^ 2 + 5 * b ^ 4)) zero_le_one
    (by positivity) (div_nonneg h₁.le hΓ.le) hα hell
  refine ⟨δRec, hδRec, hδε, ?_⟩
  intro ν B AD u c hShellLimits κ₀ rate τ CU hrate hrateMax hτ hspace hGram hb hdegree
    G hUnit hPred hCal
  let D := physicalNativeShellChart AD
  have hValid (j : ℕ) : G.sampler.Valid G.shell (j + 1) :=
    jetF54SamplingKernel_valid D (j + 1)
  have hκ₀ : 0 < κ₀ := hrate.trans_le (by linarith only [hτ, hspace])
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hPredChoice := hPred
  choose E ET S ST hS hST hCommon using hPredChoice
  intro m hm e R Sclass
  obtain ⟨kCal, lam, Q, δ, Y, P, hlam, hQ, hδ, hδRec', hY, hP, hPY, hRead⟩ :=
    hCal (m + 1) hm e R Sclass
  have hδle : δ ≤ δ₀ := hδRec'.trans hδε
  obtain ⟨hSmall, hOrd, hProd, hGap⟩ := hAct δ hδ hδRec'
  obtain ⟨kObs, θ, κObs, τObs, hθ, hκObs, hτObs, hθ₂, hθm, hObsRate, hObs⟩ :=
    packet9_uniformSpatialObservationReserves G.shell m hκ₀
  let κ' := min rate κObs
  let τ' := min τ τObs
  have hκ' : 0 ≤ κ' := le_min hrate.le hκObs.le
  have hτ' : 0 ≤ τ' := le_min hτ hτObs.le
  have hRate : (κ' + τ') * Real.sqrt (Real.sqrt 2) ≤ θ * κ₀ :=
    (mul_le_mul_of_nonneg_right (add_le_add (min_le_right ..) (min_le_right ..))
      (Real.sqrt_nonneg _)).trans hObsRate
  have hCommon' q := packet9_commonPredecessorBounds_of_le_spatialWeights
    (min_le_left rate κObs) (min_le_left τ τObs) hb₀.le
    (raiseMarkedPredecessorConstants (hCommon q) (le_max_right 1 (E q)) (le_max_right 1 (ET q)))
  obtain ⟨C, cap, hC, hcap, hRec⟩ := packet9RouteBSubwordRecurrence_uniform_of_admissible
    m e R Sclass lam hCommon' h₁ hΓ hδ hδle hQ hB₀₀
    (fun q => zero_le_one.trans (le_max_left 1 (E q))) hS hκ' hb hτ' zero_le_one
    zero_le_one hRate hκ₀.le hθ.le hθ₂ hθm hell hell' hdegree
    ((le_max_right δ (1 * δ^2)).trans hSmall) hOrd hProd hGap
  obtain ⟨_, _, hFinite⟩ := finiteMarkedBounds_of_calibrationPredecessors
    G hValid h₁ hΓ hrate hτ hspace hGram hb hB₀ hdegree hUnit hPred (m + 1) (by omega)
  have hMarked j : P.MarkedHasSum Y (m + 1) j := by
    have hPprod := physical_production_tendsto_of_calibrationPredecessors AD P
      hrate hrateMax hτ hspace hGram hb hB₀ h₁ hΓ one_pos zero_le_one hδ hδle hdegree (hP j) hPred
    have hYprod := physical_production_tendsto_of_calibrationPredecessors AD Y
      hrate hrateMax hτ hspace hGram hb hB₀ h₁ hΓ one_pos zero_le_one hδ hδle hdegree (hY j) hPred
    exact (markedProduction_of_higherOrderLimits P Y hValid (by omega) hb₀
      (hFinite P Y δ Q j hδ hδle (hP j) (hY j) (hPY j)) hPprod hYprod).1
  obtain ⟨kRef, hLimit⟩ := hShellLimits (m + 1) hm e R Sclass
  refine ⟨max kObs (max kCal kRef), C, b, θ, decay (3 / 4), (fun _ => κ'), (fun _ => τ'), cap,
    hC, (decay_pos _).le, hα, hcap, ?_⟩
  intro profiles hp k hk K A Jp X J hLow hHigh
  obtain ⟨hkObs, hkBoth⟩ := max_le_iff.mp hk
  obtain ⟨hkCal, hkRef⟩ := max_le_iff.mp hkBoth
  let readout : Packet9RouteBTailReadout D u A Jp X :=
    ⟨G, rfl, rfl, Y, P, lam, hlam, hMarked, hRead profiles hp k hkCal,
      hLimit profiles hp k hkRef⟩
  exact ⟨readout, hRec Y P hY hP hPY profiles hp k J (hObs k hkObs J hHigh) hLow hHigh⟩

/-- One activity cutoff serves every physical chart and source order at
the fixed receiving prices. Choose it before supplying admitted runs
or the reference telescope. -/
theorem packet9RouteBUniformSubwordRecurrence_of_calibrationAtPrices_uniformActivity
    {c₁ cΓ b δ₀ B₀ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hδ₀ : 0 < δ₀) (hB₀ : 1 ≤ B₀) :
    ∃ δRec : ℝ, 0 < δRec ∧ δRec ≤ δ₀ ∧
    ∀ {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    (AD : AdaptedInfraredCutoffData) {u : ℝ} {c : Fin 3 → Bool → ℂ}
    {W : GMT20WardTorusParameters} {χ : ReferenceLatticeProfile}
    {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {hT : ∀ i, (T i).det ≠ 0} {g : ℂ},
    Packet9ReferenceTestedTelescope (physicalNativeShellChart AD) u W χ T hT c g →
    ∀ {κ₀ rate τ CU : ℝ},
    0 < rate →
    rate ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose →
    0 ≤ τ → rate + 12 * τ ≤ κ₀ →
    (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ →
    1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    let G := physicalKernelChart AD false
    Item5FiniteUnitBound G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) δ₀ CU →
    (∀ m, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b δ₀ B₀ m E ET S ST) →
    (∀ m : ℕ, 3 ≤ m → ∀ ε R S,
      ∃ (k₀ : ℕ+) (lam Q δ : ℝ) (Y P : Item5PrescribedExpansion G),
        0 < lam ∧ 0 ≤ Q ∧
        Packet9RouteBLowShellCalibration B (physicalNativeShellChart AD) u c G Y P m ε R S k₀
          lam Q κ₀ (2 * b) δRec c₁ cΓ 1 1 1 1 δ) →
    Packet9RouteBUniformSubwordRecurrence B (physicalNativeShellChart AD) u c := by
  obtain ⟨δRec, hδRec, hδle, hRec⟩ :=
    packet9RouteBUniformSubwordRecurrence_of_calibrationAtPrices_and_shellLimits (b := b) h₁ hΓ hδ₀ hB₀
  refine ⟨δRec, hδRec, hδle, ?_⟩
  intro ν B AD u c W χ T hT g hRef
  exact hRec (B := B) AD (u := u) (c := c) (fun m hm ε R S => by
    obtain ⟨k₀, hAt⟩ := hRef m hm ε R S
    exact ⟨k₀, fun a ha k hk => (hAt a ha k hk).2.2.2.2.1⟩)

/-- The calibrated runs at the prescribed receiving prices supply the
uniform tail recurrence on the physical chart. One activity cutoff serves
all source orders. The observation order determines the smaller spatial
rates used for the subword caps. -/
theorem packet9RouteBUniformSubwordRecurrence_of_calibrationAtPrices
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    (AD : AdaptedInfraredCutoffData) {u : ℝ} {c : Fin 3 → Bool → ℂ}
    {W : GMT20WardTorusParameters} {χ : ReferenceLatticeProfile}
    {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {hT : ∀ i, (T i).det ≠ 0} {g : ℂ}
    (hRef : Packet9ReferenceTestedTelescope (physicalNativeShellChart AD) u W χ T hT c g)
    {c₁ cΓ κ₀ rate τ b δ₀ B₀ CU : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hrate : 0 < rate)
    (hrateMax : rate ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose)
    (hτ : 0 ≤ τ) (hspace : rate + 12 * τ ≤ κ₀)
    (hGram : (rate + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀)
    (hb : 1 ≤ b) (hδ₀ : 0 < δ₀) (hB₀ : 1 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    let G := physicalKernelChart AD false
    Item5FiniteUnitBound G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b (2 * b) δ₀ CU →
    (∀ m, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
      Item5CommonPredecessorBounds G κ₀ 1 1 1 1 c₁ cΓ 1 rate τ b δ₀ B₀ m E ET S ST) →
    ∃ δRec : ℝ, 0 < δRec ∧ δRec ≤ δ₀ ∧
      ((∀ m : ℕ, 3 ≤ m → ∀ ε R S,
        ∃ (k₀ : ℕ+) (lam Q δ : ℝ) (Y P : Item5PrescribedExpansion G),
          0 < lam ∧ 0 ≤ Q ∧
          Packet9RouteBLowShellCalibration B (physicalNativeShellChart AD) u c G Y P m ε R S k₀
            lam Q κ₀ (2 * b) δRec c₁ cΓ 1 1 1 1 δ) →
        Packet9RouteBUniformSubwordRecurrence B (physicalNativeShellChart AD) u c) := by
  intro G hUnit hPred
  obtain ⟨δRec, hδRec, hδε, hRec⟩ :=
    packet9RouteBUniformSubwordRecurrence_of_calibrationAtPrices_uniformActivity
      (b := b) h₁ hΓ hδ₀ hB₀
  exact ⟨δRec, hδRec, hδε, hRec AD hRef hrate hrateMax hτ hspace hGram hb hdegree hUnit hPred⟩

end TiltedIsing.Impl.RG.Weak51
end
