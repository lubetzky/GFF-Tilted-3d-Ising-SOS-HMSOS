-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightQuadraticBeta
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightSmallOuterComplexShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # Quadratic comparison with uniform physical chart constants -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

set_option backward.isDefEq.respectTransparency false in
/-- The quadratic endpoint comparison with its actual outer-chart
carry on the physical equal-weight HMSOS chart. Fix the witness once.
The cutoff ceiling, complex radius and comparison constant precede the
chart point and every prefix. The pure zero quartic history has scalar
ratios equal to one (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem hmsosEqualWeight_quadraticEndpoint_le_of_witness
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights)) :
    ∃ S r B : ℝ, 0 < S ∧ 0 < r ∧ 0 < B ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          criticalComplexScalarHistory D 0 = 0 ∧
          ∀ (H : SourceCriticalComplexHistory) (e : ℝ), 0 ≤ e → e ≤ r → H.InDomain e →
            ∀ j, let z := criticalComplexScalarHistory D H.lambda
              let ζ := 1 + z (j + 1)
              let Q : JetFlowLocalVector := (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, 0)
              let Z := JetKernel.zero D.shell.p
              ‖criticalComplexOutputReadout D H Z z false j -
                criticalComplexOutputReadout D (criticalComplexPureHistory H.lambda) Z z false j - Q‖ ≤
                B * e * ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) * ‖H.q k‖ := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨a, S, κ₀, c₁, Γ, _, e₀, B, ha, hS, hκ₀, hc₁, hΓ, _, he₀, hB, hchart⟩ :=
    hmsosEqualWeight_smallOuterComplexShells_of_witness W
  obtain ⟨κ₁, hκ₁, hchoose⟩ := jetFlow_choose_calculus_constants
  let κ := min κ₀ κ₁
  obtain ⟨C, hκ, hc, hG, bounds⟩ := hchoose ⟨κ, lt_min hκ₀ hκ₁⟩ (min_le_right _ _) c₁ Γ hc₁ hΓ
  let r := min (min e₀ a) (min C.ε₀ B⁻¹)
  let Cq := C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) * (C.CLoc + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.CLoc
  refine ⟨S, r, max Cq 1, hS,
    lt_min (lt_min he₀ ha) (lt_min C.epsilon_pos (inv_pos.mpr hB)),
    zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro c A hW hb hs y D P hscale hsymbol hmap hchi
  obtain ⟨hscalar, hshell⟩ := hchart A hW hb hs y D hscale hsymbol hmap hchi
  refine ⟨?_, ?_⟩
  · funext j
    have h := hscalar 0 0 le_rfl he₀.le (by simp) j
    exact norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))
  intro H e he her hH j z ζ Q Z
  have he₀' := her.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hea := her.trans ((min_le_left _ _).trans (min_le_right _ _))
  have heC := her.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hBe : B * e ≤ 1 := by
    calc
      _ ≤ B * B⁻¹ := mul_le_mul_of_nonneg_left
        (her.trans ((min_le_right _ _).trans (min_le_right _ _))) hB.le
      _ = _ := mul_inv_cancel₀ hB.ne'
  have hz i : ‖z i‖ ≤ e := (hscalar H.lambda e he he₀' hH.2 i).trans (by
    rw [pow_two, ← mul_assoc]
    exact mul_le_of_le_one_left he hBe)
  have hbase : 1 ≤ (2 : ℝ) ^ criticalHistoryExponent :=
    Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent])
  have hq i : ‖H.q i‖ ≤ e :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hbase)).trans (hH.1 i)
  have hκ' : C.κ ≤ κ₀ := by rw [hκ]; exact min_le_left _ _
  have hS' i (_ : i ≤ j) : JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z false i))
      C.κ (infraredScale D.shell i) C.c₁ C.cΓ := by
    rw [hc, hG]
    let T := Classical.choice (hshell z (fun k => (hz k).trans hea) i).1.1.2
    exact Classical.choice (coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le hκ')
  have h := coefficientRgComplexQuadraticEndpoint_le_of_sampledBounds C bounds D H z j e he heC
    (fun i _ => hq i) (fun i _ => hH.2 i) (fun i _ => hz i) hS'
  apply h.trans
  have hnon : 0 ≤ ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) * ‖H.q k‖ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he) hnon

end TiltedIsing.Impl.RG
