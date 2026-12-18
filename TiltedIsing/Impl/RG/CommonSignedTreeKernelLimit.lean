-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
import Mathlib.Tactic

/-! # Normal convergence and first derivative exhaustion

The spatial recursion uses full kernels.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3
open Classical Lozenge Filter Topology
open scoped BigOperators ENNReal

noncomputable section

variable (D : KernelChart)

def NormallyRepresents {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (U : Set X) (f : I → X → Y) (K : X → Y) : Prop :=
  (∃ b : I → ℝ, Summable b ∧ ∀ i x, x ∈ U → ‖f i x‖ ≤ b i) ∧
  (∃ b : I → ℝ, Summable b ∧ ∀ i x, x ∈ U → ‖fderiv ℂ (f i) x‖ ≤ b i) ∧
  (∀ i, AnalyticOnNhd ℂ (f i) U) ∧ AnalyticOnNhd ℂ K U ∧
  TendstoUniformlyOn (fun (F : Finset I) x => ∑ i ∈ F, f i x) K atTop U ∧
  TendstoUniformlyOn (fun (F : Finset I) x => ∑ i ∈ F, fderiv ℂ (f i) x) (fderiv ℂ K) atTop U ∧
  ∀ x ∈ U, HasSum (fun i => f i x) (K x) ∧
    HasSum (fun i => fderiv ℂ (f i) x) (fderiv ℂ K x)

def UniformExhaustion {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (U : Set X) (f : ℕ → X → Y) (K : X → Y) :=
  TendstoUniformlyOn f K atTop U ∧ TendstoUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ K) atTop U
/-- Action exhaustion observed through `D.read`, the full-slope readout.
Physical consumers use `actionLimitAtReference`.
The normalizations differ when the physical jet has a residual component parallel to the
kinetic jet and agree at shell zero, where the incoming ratio is definitionally zero.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
def KernelChart.actionLimit (j : ℕ) (Qin Qout : JetKernelTreeNormParameters)
    (U : Set (Hist j × JetKernelFiniteInputSpace D.p Qin)) : Prop :=
  let X := Hist j × JetKernelFiniteInputSpace D.p Qin
  let Y := JetKernelFiniteInputSpace D.p Qout
  let hist := fun (x : X) (k : ℕ) => if hk : k < j+1 then x.1 ⟨k,hk⟩ else 0
  let out := fun (x : X) (V : JetKernel D.p) =>
    D.step x.1 (D.prescribed V (hist x) j)
  ∃ (K : X → Y) (Kcut : ℕ → X → Y),
    (∀ x ∈ U, (K x).val = out x x.2.val ∧ ∀ N, (Kcut N x).val = out x (x.2.val.truncate N)) ∧
    AnalyticOnNhd ℂ K U ∧ (∀ N, AnalyticOnNhd ℂ (Kcut N) U) ∧ UniformExhaustion U Kcut K ∧
    (let obs := fun (x : X) (W : Y) => let r := D.read x.1 W.val; (jetFlowLocalEncode r.1,r.2)
     AnalyticOnNhd ℂ (fun x => obs x (K x)) U ∧
       UniformExhaustion U (fun N x => obs x (Kcut N x)) (fun x => obs x (K x))) ∧
    ∃ f : ContractIx (ReadyIx j (FullIx j)) → X → Y, NormallyRepresents U f K ∧
      ∀ x ∈ U, ∀ i, (f i x).val = (D.rootOut x.2.val (hist x) j).term
        (cast (D.out_ix x.2.val (hist x) j).symm i)

end
end TiltedIsing.Impl.RG.Packet3
