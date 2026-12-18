-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartFourier
public import TiltedIsing.Impl.Reference.GMT17NativeChartSampler
public import TiltedIsing.Impl.Reference.GMT17NativeChartStencil
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
import all TiltedIsing.Impl.Reference.GMT17NativeChartStencil
import Mathlib.Tactic

/-! # The checkerboard chart candidate and the kinetic insertion test

The Fermi points, sampler, product top, radial inner shells and
folded multiplier are fixed. The engineering datum of `KernelChart`
is passed separately since its scale is used for norms and the trim.
The chart's built-in sine insertion is tested against the actual
folded localization of (6.10), (6.17) and (6.21).
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Pull back the physical first jet by the inverse cell dual map. -/
noncomputable def chartCellUnit (ω a : Fin 2) : ℂ :=
  (chartNativeUnit ω 0 + (if a = 0 then 1 else -1) * chartNativeUnit ω 1) / 2

theorem chartCellUnit_ne : chartCellUnit 0 0 ≠ 0 := by
  intro h
  have hm := congrArg Complex.im h
  norm_num [chartCellUnit, chartNativeUnit, Complex.div_im] at hm

private theorem chartCellPhase_hasDerivAt (a : Fin 2) (r : Position) :
    HasDerivAt (fun t : ℝ => positionCharacter (-(t • jetMomentumBasis a)) r)
      (-Complex.I * ((if a = 0 then r.1 else r.2 : ℤ) : ℂ)) 0 := by
  let d : ℤ := if a = 0 then r.1 else r.2
  have he : (fun t : ℝ => positionCharacter (-(t • jetMomentumBasis a)) r) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (-Complex.I * (d : ℂ))) := by
    funext t
    unfold positionCharacter
    congr 1
    fin_cases a <;> simp [jetMomentumBasis, Prod.smul_def, smul_eq_mul, d] <;> ring
  rw [he]
  have hd := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const
    (-Complex.I * (d : ℂ))).cexp
  change HasDerivAt _ (-Complex.I * (d : ℂ)) 0
  simpa only [id_eq, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, Complex.exp_zero, one_mul] using hd

/-- The scalar first jet of the actual folded stencil in the cell units.
The sublattice phase does not affect the first jet at the zero. -/
theorem chartCellKineticSymbol_hasDerivAt (ω a : Fin 2) (z : ℂ) :
    HasDerivAt (fun t : ℝ => chartCellKineticSymbol ω z (t • jetMomentumBasis a))
      (z * chartCellUnit ω a) 0 := by
  have h₁ := ((chartCellPhase_hasDerivAt a (0 : Position)).sub
    (chartCellPhase_hasDerivAt a (-1, -1))).const_mul (chartNativeUnit ω 0 * z)
  have h₂ := ((chartCellPhase_hasDerivAt a (0, -1)).sub
    (chartCellPhase_hasDerivAt a (-1, 0))).const_mul (chartNativeUnit ω 1 * z)
  have h := (h₁.add h₂).const_mul (Complex.I / 2)
  convert h using 1
  · funext t
    exact chartCellKineticSymbol_eq ω z _
  · fin_cases ω <;> fin_cases a <;> norm_num [chartCellUnit, chartNativeUnit, Complex.I_mul_I, Complex.I_sq,
      mul_assoc, mul_neg, ← neg_mul] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The chart with the exact native endpoint, Fermi data,
folded line and sampler, and the common prescribed sine localization.
The engineering shell datum is a parameter of this candidate. -/
noncomputable def chartCellCandidate (D : InfraredShellData) : KernelChart where
  p := chartCellFermi
  shell := D
  sampler := chartCellSampler
  loc := .sine
  mult j h w q := chartCellMultiplier j (KernelChart.z h) w q
  unitJet := chartCellUnit
  unit_ne := chartCellUnit_ne

/-- Its bare endpoint has the unmodified ordered cell coefficients. -/
noncomputable def chartCellCandidateEndpoint (D : InfraredShellData) (a : ℝ) :
    JetKernel (chartCellCandidate D).p := chartCellBare a

theorem chartCellCandidate_pair_eq_plane (D : InfraredShellData) {j : ℕ} (h : Hist j)
    (ω : Fin 2) (x y : Position) :
    ((chartCellCandidate D).pair h).value ((jetBlackLabel ω, JetMultiIndex.zero), x)
        ((jetWhiteLabel ω, JetMultiIndex.zero), y) =
      chartChargeCovariance j (KernelChart.z h) (jetBlackLabel ω) (jetWhiteLabel ω)
        (chartCellSite 0 x) (chartCellSite 1 y) :=
  chartCellPairing_eq_plane j (KernelChart.z h) ω x y

private theorem chartSineSlope_value_far (p : Fin 2 → ℝ × ℝ) (w a : Fin 2)
    (l : Fin 2 → JetLeg) :
    (sineSlope p w a).value 2 l ![0, (-1, -1)] = 0 := by
  classical
  unfold sineSlope JetKernel.ofRelative JetKernel.ofOrdered jetAntisymmetrize
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro σ _
  simp only [jetRestoreRelative]
  let x : Fin 2 → Position := ![0, (-1, -1)]
  let v : Position := if a = 0 then (1, 0) else (0, 1)
  have hor : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hfar : x (σ 1) - x (σ 0) ≠ v ∧ x (σ 1) - x (σ 0) ≠ -v := by
    rcases hor (σ 0) with h₀ | h₀ <;> rcases hor (σ 1) with h₁ | h₁ <;>
      fin_cases a <;> norm_num [v, x, h₀, h₁, Prod.mk_sub_mk, Prod.mk.injEq]
    all_goals decide
  by_cases hs : 2 ≤ 1 + 1 ∧ Even (1 + 1) ∧ InfraredBalancedLabels
      (fun i => ((l ∘ σ) i).1)
  · rw [if_pos hs]
    change (Equiv.Perm.sign σ : ℂ) *
      ((if l ∘ σ = jetQuadraticWord w JetMultiIndex.zero then
          if x (σ 1) - x (σ 0) = v then Complex.I
          else if x (σ 1) - x (σ 0) = -v then -Complex.I else 0
        else 0) * _) = 0
    simp [hfar.1, hfar.2]
  · simp only [if_neg hs, mul_zero]

/-- The missing neighbor is a diagonal in cell coordinates. Any
`KernelChart.kin` in the fixed interface has zero coefficient there. -/
theorem chartKernelChart_kin_far (D : KernelChart) (j : ℕ) (z : ℂ)
    (l : Fin 2 → JetLeg) :
    (D.kin j z).value 2 l ![0, (-1, -1)] = 0 := by
  have hsite (c : JetLocalCoefficients) :
      (JetKernel.localize D.p (infraredScale D.shell j) c).value 2 l ![0, (-1, -1)] = 0 := by
    apply JetKernel.localize_isOnsite
    intro h
    have he := h 0 1
    exact (by decide : (0 : Position) ≠ (-1, -1)) he
  cases hloc : D.loc <;> simp [KernelChart.kin, KernelChart.embed, hloc, JetKernel.add,
    JetKernel.finSum, JetKernel.smul, hsite, chartSineSlope_value_far]

/-- The checkerboard kinetic subtraction cannot be the chart's built-in
sine subtraction, for any nonzero relative ratio. -/
theorem chartKernelChart_kin_ne_native (D : KernelChart) (j : ℕ) {z : ℂ} (hz : z ≠ 0) (ω : Fin 2) :
    (D.kin j z).value 2 (jetQuadraticWord ω JetMultiIndex.zero) ![0, (-1, -1)] ≠
      chartCellKineticRow ω z (-1, -1) := by
  rw [chartKernelChart_kin_far, chartCellKineticRow_four]
  simpa [chartNativeUnit] using hz

end TiltedIsing.Impl.Reference.GMT17Native
