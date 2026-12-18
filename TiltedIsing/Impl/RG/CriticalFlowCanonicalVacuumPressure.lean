-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalUVCompensation
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalKineticPressure
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalRegularPressure
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalUVPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProvider
import TiltedIsing.Impl.RG.CriticalFlowCanonicalRegularGram
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawFreePressure
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # Smallness of the native canonical vacuum density -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Topology Transfer Weak51
open scoped ENNReal

/-- With the actual prepared planar norm and running-shell bounds, all four
pieces of the native vacuum density are arbitrarily small. The common UV
scale cap precedes the member, and the temperature threshold precedes the
weight, coefficient parameter and torus. The density is the literal complex
normalization used by the native canonical zero-source comparison
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]; Lemma 5.43 [`lem:pressure-equal-density`]). Uses the honeycomb-parity and free-liquid inputs. -/
theorem physicalT3_nativeVacuumDensity_small_of_preparedBounds
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (support ε : ℝ) (hSupport : 0 < support) (hε : 0 < ε) :
    ∃ cap > (0 : ℝ),
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
        s.val ≤ cap → b ≤ 1 →
      ∀ (κ ρ c₁ cΓ cGram M C₀ c₀ : ℝ),
        0 < κ → 0 < ρ → 0 ≤ c₁ → 0 < cGram → cΓ ≤ cGram → 0 ≤ M → 0 < C₀ → 0 < c₀ →
        4 * ((5/4) * Real.sqrt cGram / ρ) ≤ 1 →
      ∀ᶠ β : ℝ in atTop, let Fβ := F.slice β
      ∀ (hβ : β ∈ Fβ.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ Fβ.parameterRange)
        (_Q : RGCoefficientSplitCertificate Fβ β hβ ξ hξ),
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i y)
        let D := physicalNativeShellChart A
        ∀ (V : JetKernel A.shell.p)
          (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
          PhysicalT3ReferenceHistory A V u →
          (∀ j, SourceRGShellBounds D j κ c₁ cΓ (PhysicalT2BulkHistory.shells A V j)) →
          (∀ j, (PhysicalT2BulkHistory.input A V j).normAt κ ((5/4) * ρ) (infraredScale D.shell j) ≤
            ENNReal.ofReal (M * coefficientRgMovingScale C₀ c₀ β)) →
          ‖physicalT3NativeVacuumDensity Fβ β ξ P i y V u ρ cGram‖ ≤ ε := by
  let η := ε / 4
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨p, hp, hPressure⟩ := hmsosCanonicalFreePressure_lower W
  obtain ⟨capUV, hCapUV, hUV⟩ :=
    physicalT3_nativeUVPlanarOrders_small_on_member F hexistence hparity hSupport hp
  obtain ⟨capJet, hCapJet, hJet⟩ := physicalT3_nativeUVJetDensity_small_on_member support η hSupport hη
  obtain ⟨capKin, e₀, Ck, hCapKin, he₀, hCk, hKin⟩ :=
    physicalT3_nativeKineticDensity_le_on_member_of_quarticBound support hSupport
  refine ⟨min capUV (min capJet capKin), lt_min hCapUV (lt_min hCapJet hCapKin), ?_⟩
  intro s b P hs hb κ ρ c₁ cΓ cGram M C₀ c₀ hκ hρ hc₁ hGram hCost hM hC₀ hc₀ hReserve
  have hUV := hUV P (hs.trans (min_le_left ..)) (fun i => hPressure i.val i.property) η hη
  have hJet := hJet W s b P (hs.trans ((min_le_right ..).trans (min_le_left ..))) hb
  have hKin := hKin W s b P (hs.trans ((min_le_right ..).trans (min_le_right ..)))
  let m := 24 * M / ((5/4) * ρ)^4
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  let eMax := min e₀ (Real.sqrt (η / Ck))
  have heMax : 0 < eMax := lt_min he₀ (Real.sqrt_pos.2 (div_pos hη hCk))
  let a := (c₁ / cGram) * M
  let R := (8/3 : ℝ) * s.val^2 * M
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hlim : Tendsto (coefficientRgMovingScale C₀ c₀) atTop (𝓝 0) := firstBulkRate_tendsto_zero C₀ c₀ hc₀
  filter_upwards [hUV,
    hlim.eventually_le_const (div_pos heMax (show 0 < m+1 by positivity)),
    hlim.eventually_le_const (div_pos one_pos (show 0 < a+1 by positivity)),
    hlim.eventually_le_const (div_pos hη (show 0 < R+1 by positivity))] with β hUV hSmall hRegSmall hRegError
  intro Fβ hβ ξ hξ Q i y A D V u hHist hShell hNorm
  let δ := coefficientRgMovingScale C₀ c₀ β
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  have hMδ := mul_nonneg hM hδ
  have hρ' : 0 < (5/4 : ℝ) * ρ := by positivity
  obtain ⟨he, hQuartic⟩ := hHist.quartic_le_of_inputNorm hκ hρ' hM hδ
    (fun j => (hNorm j).trans_lt ENNReal.ofReal_lt_top)
    (fun j => ENNReal.toReal_le_of_le_ofReal hMδ (hNorm j))
  have heBound : m * δ ≤ eMax :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ).trans
      ((le_div_iff₀' (by positivity : 0 < m+1)).mp hSmall)
  have hkin := hKin i y V u hHist (m * δ) he (heBound.trans (min_le_left ..)) hQuartic
  have hkin' : Ck * (m * δ)^2 ≤ η := by
    have h := pow_le_pow_left₀ he (heBound.trans (min_le_right ..)) 2
    rw [Real.sq_sqrt (div_nonneg hη.le hCk.le)] at h
    exact (mul_le_mul_of_nonneg_left h hCk.le).trans_eq (mul_div_cancel₀ η hCk.ne')
  have hsmall' : (c₁/cGram) * (M * δ) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ).trans
      ((le_div_iff₀' (by positivity : 0 < a+1)).mp hRegSmall)
  have hNorm' (j : ℕ) : (PhysicalT2BulkHistory.input A V j).normAt κ ρ (infraredScale D.shell j) ≤
      ENNReal.ofReal (M * δ) := by
    have hs₀ : 0 ≤ infraredScale D.shell j := div_nonneg D.shell.dStar.property.le (by positivity)
    have hρle : ρ ≤ (5/4 : ℝ) * ρ := by linarith
    exact ((PhysicalT2BulkHistory.input A V j).normAt_le_of_degreeWeight_le hs₀ hρ.le hρle).trans (hNorm j)
  have hr := physicalT3_nativeRegularDensity_le_of_planarBounds A V κ ρ c₁ cΓ cGram (M * δ)
    hκ.le hρ hc₁ hGram hCost hMδ hsmall' hReserve hShell hNorm'
  have hscale : infraredScale D.shell 0 ≤ s.val := by
    change (P.O i y).shell.dStar.val / 2 / (2:ℝ)^0 ≤ s.val
    rw [(P.chart i y).1]
    change s.val / 2 / (2:ℝ)^0 ≤ s.val
    simp only [pow_zero, div_one]
    linarith [s.property]
  have hs₀ : 0 ≤ infraredScale D.shell 0 := div_nonneg D.shell.dStar.property.le (by positivity)
  have hReg : (8/3 : ℝ) * (infraredScale D.shell 0)^2 * (M * δ) ≤ η := calc
    _ ≤ R * δ := by
      have h := pow_le_pow_left₀ hs₀ hscale 2
      dsimp only [R]
      rw [mul_assoc ((8/3 : ℝ) * s.val^2) M δ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hMδ
    _ ≤ (R+1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ
    _ ≤ η := (le_div_iff₀' (by positivity : 0 < R+1)).mp hRegError
  obtain ⟨huSum, huBound⟩ := hUV hβ ξ hξ Q i y
  let uv := physicalT3NativeUVJetDensity (P.O i y) (sourceFastSetup (P.fast i) y)
  let v := ∑' k, physicalT3NativeUVPlanarOrder Fβ β ξ i.val
    (physicalVacuumNativeLatticeRow (P.fast i) y (P.O i y) 0) k
  let r := ∑' j, ∑' k, witnessLastModePlanarVacuumOrder D (PhysicalT2BulkHistory.shells A V j)
    ρ (infraredScale D.shell j) cGram k (PhysicalT2BulkHistory.input A V j)
  let z j := KernelChart.z (u j).1
  let Z := criticalComplexCumulativeNormalization z
  let k := ((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j
  change ‖(uv + v) + r + k‖ ≤ _
  calc
    _ ≤ ‖(uv + v) + r‖ + ‖k‖ := norm_add_le _ _
    _ ≤ (‖uv + v‖ + ‖r‖) + ‖k‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((η + η) + η) + η := add_le_add (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hJet i y) ((norm_tsum_le_tsum_norm huSum).trans huBound)))
      (hr.trans hReg)) (hkin.trans hkin')
    _ = ε := by dsimp only [η]; ring

/-- The full native pressure density uses the same value at any positive
Gram majorant for the ordinary shell terms. The UV and kinetic terms are
already independent of that majorant. -/
theorem physicalT3_nativeVacuumDensity_gram
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b)
    (V : JetKernel (movingNativeChart (P.O i y)).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i y)) false) j)
    {ρ c d : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hd : 0 < d) :
    physicalT3NativeVacuumDensity F β ξ P i y V u ρ c =
      physicalT3NativeVacuumDensity F β ξ P i y V u ρ d := by
  let A := movingNativeChart (P.O i y)
  let D := physicalNativeShellChart A
  have h (j k : ℕ) : witnessLastModePlanarVacuumOrder D (PhysicalT2BulkHistory.shells A V j)
        ρ (infraredScale D.shell j) c k (PhysicalT2BulkHistory.input A V j) =
      witnessLastModePlanarVacuumOrder D (PhysicalT2BulkHistory.shells A V j)
        ρ (infraredScale D.shell j) d k (PhysicalT2BulkHistory.input A V j) :=
    physicalT3_nativePlanarVacuumOrder_gram D _ hρ
      (div_pos D.shell.dStar.property (by positivity)) hc hd k _
  unfold physicalT3NativeVacuumDensity
  dsimp only
  dsimp only [A, D] at h
  simp only [h]

end TiltedIsing.Impl.RG.Packet3
