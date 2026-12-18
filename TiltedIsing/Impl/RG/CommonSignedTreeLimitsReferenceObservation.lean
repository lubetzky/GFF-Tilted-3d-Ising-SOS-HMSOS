-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferencePrefix

/-! # Reference-normalized observation of the prescribed analytic limit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The prescribed action through shell `j` depends only on the history
entries through that shell. -/
theorem KernelChart.prescribed_congr_prefix (D : KernelChart) (V : JetKernel D.p)
    {h h' : ℕ → JetFlowLocalVector × ℂ} (j : ℕ)
    (he : ∀ k ≤ j, h k = h' k) :
    D.prescribed V h j = D.prescribed V h' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : (fun i : Fin (j + 1) => h i.val) = (fun i => h' i.val) :=
      funext (fun i => he i.val (Nat.le_succ_of_le (Nat.le_of_lt_succ i.isLt)))
    have hs : (fun i : Fin (j + 2) => h i.val) = (fun i => h' i.val) :=
      funext (fun i => he i.val (Nat.le_of_lt_succ i.isLt))
    simp only [KernelChart.prescribed, hp, hs, ih (fun k hk => he k (Nat.le_succ_of_le hk))]

/-- The reference-normalized analogue of the analytic limit statement.
The kernel, truncations and reference functional all use the same
prescribed prefix. The observation keeps the reference ratio and
the full physical residual slope as in §5.4.1 [`sec:infrared-scales`]. -/
def KernelChart.actionLimitAtReference (D : KernelChart) (referenceScalar : ReferenceScalar)
    (j : ℕ) (Qin Qout : JetKernelTreeNormParameters)
    (U : Set (Hist j × JetKernelFiniteInputSpace D.p Qin)) : Prop :=
  let X := Hist j × JetKernelFiniteInputSpace D.p Qin
  let Y := JetKernelFiniteInputSpace D.p Qout
  let hist := fun (x : X) (k : ℕ) => if hk : k < j + 1 then x.1 ⟨k, hk⟩ else 0
  let out := fun (x : X) (V : JetKernel D.p) => D.step x.1 (D.prescribed V (hist x) j)
  ∃ (K : X → Y) (Kcut : ℕ → X → Y),
    (∀ x ∈ U, (K x).val = out x x.2.val ∧ ∀ N, (Kcut N x).val = out x (x.2.val.truncate N)) ∧
    AnalyticOnNhd ℂ K U ∧ (∀ N, AnalyticOnNhd ℂ (Kcut N) U) ∧ UniformExhaustion U Kcut K ∧
    (let obs := fun (x : X) (W : Y) => D.referenceObservation referenceScalar x.1 W.val
     AnalyticOnNhd ℂ (fun x => obs x (K x)) U ∧
       UniformExhaustion U (fun N x => obs x (Kcut N x)) (fun x => obs x (K x))) ∧
    ∃ f : ContractIx (ReadyIx j (FullIx j)) → X → Y, NormallyRepresents U f K ∧
      ∀ x ∈ U, ∀ i, (f i x).val = (D.rootOut x.2.val (hist x) j).term
        (cast (D.out_ix x.2.val (hist x) j).symm i)

/-- Evaluating the prescribed action on the finite prefix of the common
reference-generated history gives the physical kernel for that same state.
This is the action identified in the analytic limit statement, and
`sourcePrefix` takes the same states as inputs. -/
theorem KernelChart.referenceGenerated_action_eq_prescribed (D : KernelChart)
    (referenceScalar : ReferenceScalar) (V : JetKernel D.p) (v₀ : JetFlowLocalVector)
    (j : ℕ) :
    let u := D.referenceGenerated referenceScalar V v₀ j
    let hist := fun k : ℕ => if hk : k < j + 1 then u.1 ⟨k, hk⟩ else 0
    D.step u.1 (D.prescribed V hist j) = D.step u.1 u.2 := by
  intro u hist
  rw [D.referenceGenerated_eq_prescribed referenceScalar V v₀ j]
  congr 1
  apply D.prescribed_congr_prefix
  intro k hk
  simp only [hist, dite_eq_left (Nat.lt_succ_of_le hk)]
  exact D.referenceGenerated_prefix_eq referenceScalar V v₀ j ⟨k, Nat.lt_succ_of_le hk⟩

end TiltedIsing.Impl.RG.Packet3
