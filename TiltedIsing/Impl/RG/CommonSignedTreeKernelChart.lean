-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsVertex
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsRoot
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesUniformStatements
import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorAdaptedPropagation
import Mathlib.Tactic

/-! # Prepared inputs and the untruncated signed shell step

At shell `j`, `Hist j` contains the local mass, slope and
quartic vector and the incoming ratio increment at each index `0, …, j`.
The shell uses the last entry, with `ζ = 1 + zⱼ = Zⱼ / Zⱼ₋₁`. The initial
convention is `z₀ = 0` and `Z₋₁ = Z₀ = 1`. In the prescribed recursion
the caller fixes the whole prefix. The generated recursion uses the outgoing
slope for the next ratio and takes the next local vector from the caller.
The measured recursion obtains that vector from the same output as the ratio.

The incoming kernel is in old field units. At positive shells it contains the
previous fixed remainder, the prescribed mass and slope, and the kinetic
term `zⱼ * unitJet`. Preparation subtracts that kinetic term, multiplies each
even degree-`n` coefficient by `ζ^(-n/2)`, and inserts the prescribed quartic in
new units. Shell zero starts from the endpoint, with no separately inserted quartic.
The multiplier supplies the covariance in new units (`ζ` times the old-unit
covariance). The output is in these new units. At scale `j + 1` its fixed trim
forms the next remainder. Its local readout gives the outgoing slope ratio,
and the beta readout divides the quartic by `(1 + zⱼ₊₁)^2` before subtracting the
incoming quartic.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3
open Classical Lozenge Filter Topology
open scoped BigOperators ENNReal

noncomputable section

abbrev Hist := ConditionalRenormalizedTreesHistoryCoordinates
abbrev Pt := ℤ × ℤ
structure KernelChart where
  p : Fin 2 → ℝ × ℝ
  shell : InfraredShellData
  sampler : JetSamplingKernel
  loc : Loc
  mult : (j : ℕ) → Hist j → Fin 2 → ℝ × ℝ → ℂ
  unitJet : Fin 2 → Fin 2 → ℂ
  unit_ne : unitJet 0 0 ≠ 0
variable (D : KernelChart)
def KernelChart.pair {j : ℕ} (h : Hist j) :=
  jetKernelOneStepShellPairingData D.p
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (D.mult j h w)))
def sineSlope (p : Fin 2 → ℝ × ℝ) (w a : Fin 2) : JetKernel p :=
  JetKernel.ofRelative p fun
    | 1, l, x => if l = jetQuadraticWord w JetMultiIndex.zero then
        let v : Pt := if a = 0 then (1,0) else (0,1)
        if x.val 1 = v then Complex.I else if x.val 1 = -v then -Complex.I else 0
      else 0
    | _, _, _ => 0
def KernelChart.embed (j : ℕ) (c : JetLocalCoefficients) : JetKernel D.p :=
  let s := infraredScale D.shell j
  match D.loc with
  | .taylor => JetKernel.localize D.p s c
  | .sine => (JetKernel.localize D.p s ⟨c.nu, fun _ _ => 0, c.quartic⟩).add
      (JetKernel.finSum fun wa : Fin 2 × Fin 2 => (sineSlope D.p wa.1 wa.2).smul (c.slope wa.1 wa.2))
def KernelChart.rem (k : ℕ) (K : JetKernel D.p) :=
  let trim := fun V : JetKernel D.p => @JetKernel.trim D.sampler _ V D.shell k
  match D.loc with
  | .taylor => trim K
  | .sine => trim (K.add ((D.embed k (K.localReadout (infraredScale D.shell k))).smul (-1)))
def KernelChart.z {j : ℕ} (h : Hist j) := (h (Fin.last j)).2
def KernelChart.kin (j : ℕ) (z : ℂ) :=
  D.embed j ⟨fun _ => 0, fun w a => z * D.unitJet w a, 0⟩
def KernelChart.oldLocal {j : ℕ} (h : Hist j) :=
  let c := (h (Fin.last j)).1
  (D.embed j ⟨c.1,c.2.1,0⟩).add (D.kin j (KernelChart.z h))
def KernelChart.input {j : ℕ} (h : Hist j) (V : JetKernel D.p) :=
  let z := KernelChart.z h
  ((V.add ((D.kin j z).smul (-1))).normalize (1+z)).add
    (if j = 0 then JetKernel.zero D.p else jetLocalQuartic D.p (h (Fin.last j)).1.2.2)
def KernelChart.step {j : ℕ} (h : Hist j) (V : JetKernel D.p) : JetKernel D.p :=
  (jetKernelCanonicalIntegration (fun _ => D.pair h)).integration j (D.input h V)
theorem KernelChart.step_value {j : ℕ} (h : Hist j) (V : JetKernel D.p) :
    (D.step h V).value = sourceRGRawGaussianStep (D.pair h) (D.input h V).value := rfl
theorem KernelChart.preparedRootMajorant {j : ℕ} (h : Hist j) (V : JetKernel D.p)
    {κ b s c₁ cΓ x : ℝ} (P : JetKernelTreeShellControl (D.pair h) κ s c₁ cΓ)
    (hb : 0 < b) (reserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/b) ≤ 1)
    (hx : 0 ≤ x) (hin : (D.input h V).normAt κ b s ≤ ENNReal.ofReal x)
    (small : (c₁/cΓ)*x ≤ 1) :
    let F := fun _ : Unit => D.input h V
    let T := untrimmedRootTerms (jetKernelCanonicalIntegration (fun _ => D.pair h)) j F 1
    JetKernel.tsum T = D.step h V ∧
    (∑' i, (T i).normAt κ b (s/2)) ≤
      ENNReal.ofReal ((6+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/b)^2)*x) := by
  let F := fun _ : Unit => D.input h V
  have hF : JetKernel.tsum F = D.input h V := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.tsum,F]
  have hnorm (K : JetKernel D.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  have hmass : (∑' i, rootNorm (F i) κ b s) ≤ ENNReal.ofReal x := by
    simpa [F,rootNorm] using hin
  obtain ⟨M,E⟩ := untrimmedRootTerms_of_shellControl (fun _ => D.pair h) j P hb 1 (by norm_num)
    (by simpa using reserve) F x hx hmass small
  exact ⟨by simpa only [hF,hnorm,KernelChart.step] using E,M⟩
def KernelChart.read {j : ℕ} (h : Hist j) (B : JetKernel D.p) :=
  let c := B.localReadout (infraredScale D.shell (j+1))
  let z := c.slope 0 0 / D.unitJet 0 0
  (c,z,quarticIncrement c.quartic z (h (Fin.last j)).1.2.2)

end
end TiltedIsing.Impl.RG.Packet3
