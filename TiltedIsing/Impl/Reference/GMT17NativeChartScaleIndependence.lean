-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelHistory
import TiltedIsing.Impl.RG.JetKernelTrimming
import Mathlib.Tactic

/-! # The same native recursion on a fixed receiving scale family

The positive-shell native sampler radius is set by the physical folded
cutoff. A zero prescribed quadratic mass removes the only occurrence of
the auxiliary scale from the local input. In the subtraction the scale
in the dimensionless mass cancels its localization factor.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory

/-- The native momentum radius fixes the positive-shell plateau for
every shell datum allowed by the chart radius bound. -/
theorem chartCellSamplingRadius_eq_native (D : InfraredShellData) {k : ℕ} (hk : 1 ≤ k) :
    chartCellSamplingRadius D k = Real.sqrt 2 * (2 * Real.pi / 3) / (2 : ℝ) ^ k := by
  rw [chartCellSamplingRadius, max_eq_left hk, max_eq_right]
  change 2 * (D.dStar.val / (2 : ℝ) ^ k) ≤ _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hm := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * Real.pi / 3)
  linarith [D.chart_radius, Real.pi_pos]

private theorem chartCellTrim_eq_of_positive (D E : InfraredShellData) {k : ℕ} (hk : 1 ≤ k)
    (K : JetKernel chartCellFermi) :
    @JetKernel.trim chartCellSampler _ K D k = @JetKernel.trim chartCellSampler _ K E k := by
  letI sampler : JetSamplingKernel := chartCellSampler
  have hsample : chartCellSampler.kernel D k = chartCellSampler.kernel E k := by
    change shellInverseFourierInterpolation (jetCircularSamplingCutoff (chartCellSamplingRadius D k)) =
      shellInverseFourierInterpolation (jetCircularSamplingCutoff (chartCellSamplingRadius E k))
    rw [chartCellSamplingRadius_eq_native D hk, chartCellSamplingRadius_eq_native E hk]
  have hsampling (r : ℕ) (z y : Position) : jetTaylorSampling D k r z y = jetTaylorSampling E k r z y := by
    unfold jetTaylorSampling
    change _ = ∫ t in (0 : ℝ)..1, ((1 - t) ^ (r - 1) : ℝ) •
      chartCellSampler.kernel E k (t • rgIntegerDisplacement z - rgIntegerDisplacement y)
    conv_lhs => change ∫ t in (0 : ℝ)..1, ((1 - t) ^ (r - 1) : ℝ) •
      chartCellSampler.kernel D k (t • rgIntegerDisplacement z - rgIntegerDisplacement y)
    rw [hsample]
  have hcoeff : K.trimRelativeCoefficients D k = K.trimRelativeCoefficients E k := by
    funext n a x
    rcases n with _ | _ | _ | _ | n <;>
      simp only [JetKernel.trimRelativeCoefficients, JetKernel.quadraticTrimCoefficient,
        JetKernel.quarticTrimCoefficient, hsampling]
  change K.trim D k = K.trim E k
  rw [JetKernel.trim, JetKernel.trim, hcoeff]

private theorem chartTwoStartUnit_embed_eq_of_mass (D E : InfraredShellData) (k : ℕ)
    (c₁ c₂ : JetLocalCoefficients)
    (hν : ∀ w, (infraredScale D k : ℂ) * c₁.nu w = (infraredScale E k : ℂ) * c₂.nu w)
    (hv : c₁.slope = c₂.slope) (h₄ : c₁.quartic = c₂.quartic) :
    (chartTwoStartUnitCandidate D).embed k c₁ = (chartTwoStartUnitCandidate E).embed k c₂ := by
  change (JetKernel.localize chartCellFermi (infraredScale D k) ⟨c₁.nu, 0, c₁.quartic⟩).add
      (JetKernel.finSum fun wa : Fin 2 × Fin 2 =>
        (sineSlope chartCellFermi wa.1 wa.2).smul (c₁.slope wa.1 wa.2)) =
    (JetKernel.localize chartCellFermi (infraredScale E k) ⟨c₂.nu, 0, c₂.quartic⟩).add
      (JetKernel.finSum fun wa : Fin 2 × Fin 2 =>
        (sineSlope chartCellFermi wa.1 wa.2).smul (c₂.slope wa.1 wa.2))
  simp only [hv, h₄, JetKernel.localize, hν]

private theorem chartTwoStartUnit_kin_eq (D E : InfraredShellData) (k : ℕ) (z : ℂ) :
    (chartTwoStartUnitCandidate D).kin k z = (chartTwoStartUnitCandidate E).kin k z := by
  unfold KernelChart.kin
  apply chartTwoStartUnit_embed_eq_of_mass D E k
  · simp
  · rfl
  · rfl

/-- The positive-shell remainder has the same coefficients when the
auxiliary shell datum is changed. Both candidates use the same actual
subtraction and the same positive-shell sampling kernel. -/
theorem chartTwoStartUnit_rem_eq (D E : InfraredShellData) {k : ℕ} (hk : 1 ≤ k)
    (K : JetKernel chartCellFermi) :
    (chartTwoStartUnitCandidate D).rem k K = (chartTwoStartUnitCandidate E).rem k K := by
  let C := chartTwoStartUnitCandidate D
  let C' := chartTwoStartUnitCandidate E
  have hs (F : InfraredShellData) : infraredScale F k ≠ 0 :=
    (div_pos F.dStar.property (by positivity) : 0 < infraredScale F k).ne'
  have hD : (infraredScale D k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs D)
  have hE : (infraredScale E k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs E)
  have hEmbed := chartTwoStartUnit_embed_eq_of_mass D E k
    (K.localReadout (infraredScale D k)) (K.localReadout (infraredScale E k))
    (fun w => by simp only [JetKernel.localReadout]; field_simp) rfl rfl
  change @JetKernel.trim chartCellSampler _
      (K.add ((C.embed k (K.localReadout (infraredScale D k))).smul (-1))) D k =
    @JetKernel.trim chartCellSampler _
      (K.add ((C'.embed k (K.localReadout (infraredScale E k))).smul (-1))) E k
  rw [show C.embed k (K.localReadout (infraredScale D k)) =
    C'.embed k (K.localReadout (infraredScale E k)) from hEmbed, chartCellTrim_eq_of_positive D E hk]

/-- At every depth the native step is independent of the auxiliary
datum when the incoming kernel and prescribed history are held fixed. -/
theorem chartTwoStartUnit_step_eq (D E : InfraredShellData) {j : ℕ} (h : Hist j)
    (V : JetKernel chartCellFermi) :
    (chartTwoStartUnitCandidate D).step h V = (chartTwoStartUnitCandidate E).step h V := by
  let C := chartTwoStartUnitCandidate D
  let C' := chartTwoStartUnitCandidate E
  let z := KernelChart.z h
  let T : JetKernel chartCellFermi :=
    if j = 0 then JetKernel.zero chartCellFermi else jetLocalQuartic chartCellFermi (h (Fin.last j)).1.2.2
  have hp : C.pair h = C'.pair h := rfl
  have hi : C.input h V = C'.input h V :=
    congrArg (fun K : JetKernel chartCellFermi => ((V.add (K.smul (-1))).normalize (1 + z)).add T)
      (chartTwoStartUnit_kin_eq D E j z)
  apply JetKernel.ext_value
  calc
    _ = sourceRGRawGaussianStep (C.pair h) (C.input h V).value := C.step_value h V
    _ = sourceRGRawGaussianStep (C'.pair h) (C'.input h V).value := by rw [hp, hi]; rfl
    _ = _ := (C'.step_value h V).symm

private theorem chartTwoStartUnit_oldLocal_eq (D E : InfraredShellData) {j : ℕ} (h : Hist j)
    (hν : (h (Fin.last j)).1.1 = 0) :
    (chartTwoStartUnitCandidate D).oldLocal h = (chartTwoStartUnitCandidate E).oldLocal h := by
  let c := (h (Fin.last j)).1
  let v : JetLocalCoefficients := ⟨c.1, c.2.1, 0⟩
  have he := chartTwoStartUnit_embed_eq_of_mass D E j v v (by simp [v, c, hν]) rfl rfl
  exact congrArg₂ (fun K L : JetKernel chartCellFermi => K.add L) he
    (chartTwoStartUnit_kin_eq D E j (KernelChart.z h))

/-- A common zero-mass prescribed prefix gives the very same native
kernel at every depth. One fixed auxiliary datum therefore suffices
for the native scalar and raw quartic bounds used in the comparison. -/
theorem chartTwoStartUnit_prescribed_eq_of_zeroMass (D E : InfraredShellData)
    (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ)
    (hν : ∀ j, (h j).1.1 = 0) (j : ℕ) :
    (chartTwoStartUnitCandidate D).prescribed V h j = (chartTwoStartUnitCandidate E).prescribed V h j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let A := chartTwoStartUnitCandidate D
    let B := chartTwoStartUnitCandidate E
    let H : Hist j := fun i => h i.val
    let H' : Hist (j + 1) := fun i => h i.val
    let U := B.step H (B.prescribed V h j)
    have he : A.step H (A.prescribed V h j) = U :=
      (congrArg (fun K : JetKernel chartCellFermi => A.step H K) ih).trans
        (chartTwoStartUnit_step_eq D E H (B.prescribed V h j))
    have hr := (congrArg (fun K : JetKernel chartCellFermi => A.rem (j + 1) K) he).trans
      (chartTwoStartUnit_rem_eq D E (by omega : 1 ≤ j + 1) U)
    exact congrArg₂ (fun K L : JetKernel chartCellFermi => K.add L)
      (chartTwoStartUnit_oldLocal_eq D E H' (hν (j + 1))) hr

/-- At a common zero-mass prescribed prefix, the scalar, raw quartic
and outgoing-divisor increment agree across all auxiliary shell data. -/
theorem chartTwoStartUnit_prescribed_readouts_eq_of_zeroMass (D E : InfraredShellData)
    (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ)
    (hν : ∀ j, (h j).1.1 = 0) (j : ℕ) :
    let A := chartTwoStartUnitCandidate D
    let B := chartTwoStartUnitCandidate E
    let H : Hist j := fun i => h i.val
    let R := A.read H (A.step H (A.prescribed V h j))
    let S := B.read H (B.step H (B.prescribed V h j))
    R.1.quartic = S.1.quartic ∧ R.2 = S.2 := by
  intro A B H R S
  have he : A.step H (A.prescribed V h j) = B.step H (B.prescribed V h j) := by
    rw [show A.prescribed V h j = B.prescribed V h j from
      chartTwoStartUnit_prescribed_eq_of_zeroMass D E V h hν j]
    exact chartTwoStartUnit_step_eq D E H _
  dsimp only [R, S]
  rw [he]
  exact ⟨rfl, rfl⟩

end TiltedIsing.Impl.Reference.GMT17Native
