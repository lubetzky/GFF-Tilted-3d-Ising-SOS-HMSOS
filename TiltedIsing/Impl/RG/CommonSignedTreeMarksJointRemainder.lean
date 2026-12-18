-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksEndpointSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineSuffix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorJoinedPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPropagation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSharedShell

import Mathlib.Tactic

/-! # Joint short memory of the actual fixed-remainder marks -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The index and the signed kernel at each marked address. -/
structure MarkedKernelFamily (p : Fin 2 → ℝ × ℝ) where
  Ix : Type
  term : Ix → JetKernel p

/-- Retain the distinction between two marked channels in the joint sum. -/
@[expose] def MarkedKernelFamily.sum {p} (U V : MarkedKernelFamily p) : MarkedKernelFamily p :=
  ⟨U.Ix ⊕ V.Ix, Sum.elim U.term V.term⟩

/-- The shell label is retained when different scales yield equal kernels. -/
@[expose] def MarkedKernelFamily.sigma {p} {I : Type} (U : I → MarkedKernelFamily p) :
    MarkedKernelFamily p :=
  ⟨Σ i, (U i).Ix, fun a => (U a.1).term a.2⟩

/-- Joined mass at the fixed outgoing scale. -/
@[expose] noncomputable def MarkedKernelFamily.joinedMass {p} (U : MarkedKernelFamily p)
    (κ b s : ℝ) : ENNReal :=
  ∑' i, wickJoinedNormAt (U.term i) κ b s

theorem MarkedKernelFamily.sum_joinedMass {p} (U V : MarkedKernelFamily p) (κ b s : ℝ) :
    (U.sum V).joinedMass κ b s = U.joinedMass κ b s + V.joinedMass κ b s := by
  unfold MarkedKernelFamily.joinedMass
  have he : (fun i => wickJoinedNormAt ((U.sum V).term i) κ b s) =
      Sum.elim (fun i => wickJoinedNormAt (U.term i) κ b s)
        (fun i => wickJoinedNormAt (V.term i) κ b s) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact ENNReal.summable.tsum_sum ENNReal.summable

theorem MarkedKernelFamily.sigma_joinedMass {p} {I : Type} (U : I → MarkedKernelFamily p)
    (κ b s : ℝ) :
    (MarkedKernelFamily.sigma U).joinedMass κ b s = ∑' i, (U i).joinedMass κ b s := by
  unfold MarkedKernelFamily.joinedMass MarkedKernelFamily.sigma
  rw [ENNReal.tsum_sigma']

/-- The actual mark on the first-shell endpoint, propagated through the
fixed remainders at every intervening depth. -/
@[expose] noncomputable def KernelChart.endpointMarkedRemainder
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ) :
    MarkedKernelFamily D.p :=
  let H : Hist 0 := fun i => h i.val
  let U := D.rootInput H (D.initialRoots V)
  let O := U.endpointMarkedContract (D.pair H) (D.initialRoots K).term
  let F := D.sineMarkedSuffix V h 0 (fun a => D.rem 1 (O a)) J
  ⟨F.1, F.2⟩

/-- The zero-shell unary and branching covariance marks. The two families
are preserved separately because they have different endpoint activities. -/
@[expose] noncomputable def KernelChart.firstCovarianceMarkedRemainder
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : JetKernelOneStepPairingData D.p) (J : ℕ) :
    MarkedKernelFamily D.p × MarkedKernelFamily D.p :=
  let H : Hist 0 := fun i => h i.val
  let s := infraredScale D.shell 0
  let U := D.rootInput H (D.initialRoots V)
  let self := wickFreshSelfRoot (D.pair H) dg s 1 U.term
  let branch (a : PlainBranchMarkIndex U.Ix) :=
    wickMarkedRoot (D.pair H) dg s 1 a.1.2.1.family a.1.2.1.mask (fun i => U.term (a.1.2.2 i)) a.2
  let F := D.sineMarkedSuffix V h 0 (fun a => D.rem 1 (self a)) J
  let G := D.sineMarkedSuffix V h 0 (fun a => D.rem 1 (branch a)) J
  (⟨F.1, F.2⟩, ⟨G.1, G.2⟩)

/-- The positive-shell Taylor covariance insertion on the actual
old-unit addresses, followed by the common marked suffix. -/
@[expose] noncomputable def KernelChart.taylorCovarianceMarkedRemainder
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j n : ℕ) (dg : JetKernelOneStepPairingData D.p) :
    MarkedKernelFamily D.p × MarkedKernelFamily D.p :=
  let k := j + 1
  let H : Hist (j + 1) := fun i => h i.val
  let s := infraredScale D.shell k
  let R := (D.rootOut V h j).map (D.rem (j + 1))
  let Q := D.taylorMarkInput H R
  let g := D.oldUnitPair H
  let ζ := 1 + KernelChart.z H
  let self := wickFreshSelfRoot g dg s ζ Q.term
  let branch (a : PlainBranchMarkIndex Q.Ix) :=
    wickMarkedRoot g dg s ζ a.1.2.1.family a.1.2.1.mask (fun i => Q.term (a.1.2.2 i)) a.2
  let F := D.sineMarkedSuffix V h k (fun a => D.rem (k + 1) (self a)) n
  let G := D.sineMarkedSuffix V h k (fun a => D.rem (k + 1) (branch a)) n
  (⟨F.1, F.2⟩, ⟨G.1, G.2⟩)

/-- The positive-shell sine covariance insertion retains the signed
displacement structure of the branching term. -/
@[expose] noncomputable def KernelChart.sineCovarianceMarkedRemainder
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j n : ℕ) (dg : JetKernelOneStepPairingData D.p) :
    MarkedKernelFamily D.p × MarkedKernelFamily D.p :=
  let k := j + 1
  let H : Hist (j + 1) := fun i => h i.val
  let s := infraredScale D.shell k
  let R := (D.rootOut V h j).map (D.rem (j + 1))
  let U := D.sineFreshSelfInput H R
  let self := wickFreshSelfRoot (D.oldUnitPair H) dg s (1 + KernelChart.z H) U.term
  let branch (a : FreshBranchMarkIndex R.Ix) :=
    D.sineFreshBranchRoot H R dg s a.1.2.1 a.1.2.2 a.2.1 a.2.2
  let F := D.sineMarkedSuffix V h k (fun a => D.rem (k + 1) (self a)) n
  let G := D.sineMarkedSuffix V h k (fun a => D.rem (k + 1) (branch a)) n
  (⟨F.1, F.2⟩, ⟨G.1, G.2⟩)

/-- The disjoint sum of all primitive insertions in the fixed remainder at
depth `J`. Each term retains both its birth shell and its recursive address. -/
@[expose] noncomputable def KernelChart.jointMarkedRemainder
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) : MarkedKernelFamily D.p :=
  let E := D.endpointMarkedRemainder V K h J
  let Z := D.firstCovarianceMarkedRemainder V h (dg 0) J
  let F (i : Fin J) :=
    match D.loc with
    | .sine => D.sineCovarianceMarkedRemainder V h i.val (J - (i.val + 1)) (dg (i.val + 1))
    | .taylor => D.taylorCovarianceMarkedRemainder V h i.val (J - (i.val + 1)) (dg (i.val + 1))
  E.sum ((Z.1.sum Z.2).sum (MarkedKernelFamily.sigma fun i => (F i).1.sum (F i).2))

/-- The contributions to the fixed-remainder mass keep the unary and
branching activities at shell zero and at positive shells. -/
@[expose] noncomputable def markedRemainderActivity (J : ℕ) (μ δ ε : ℝ) (η : ℕ → ℝ) : ℝ :=
  μ * memory (3 / 4) J 0 + (η 0 * δ * memory (3 / 4) J 0 +
    η 0 * δ ^ 2 * memory (3 / 4) J 0) +
    ∑ i : Fin J, (η (i.val + 1) * ε * memory (3 / 4) J (i.val + 1) +
      η (i.val + 1) * ε ^ 2 * memory (3 / 4) J (i.val + 1))

/-- Assemble the disjoint finite prefix of single marks with one
constant. This preserves the activity of each marked shell. -/
theorem MarkedKernelFamily.jointMass_le_of_singleMass {p} {J : ℕ}
    (E : MarkedKernelFamily p) (Z : MarkedKernelFamily p × MarkedKernelFamily p)
    (F : Fin J → MarkedKernelFamily p × MarkedKernelFamily p)
    (κ b s C : ℝ) (hC : 0 ≤ C)
    (μ δ ε : ℝ) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (η : ℕ → ℝ) (hη : ∀ k, 0 ≤ η k)
    (hE : E.joinedMass κ b s ≤ ENNReal.ofReal (C * μ * memory (3 / 4) J 0))
    (hZ₁ : Z.1.joinedMass κ b s ≤ ENNReal.ofReal (C * η 0 * δ * memory (3 / 4) J 0))
    (hZ₂ : Z.2.joinedMass κ b s ≤ ENNReal.ofReal (C * η 0 * δ ^ 2 * memory (3 / 4) J 0))
    (hF : ∀ i : Fin J,
      (F i).1.joinedMass κ b s ≤ ENNReal.ofReal (C * η (i.val + 1) * ε * memory (3 / 4) J (i.val + 1)) ∧
      (F i).2.joinedMass κ b s ≤ ENNReal.ofReal (C * η (i.val + 1) * ε ^ 2 * memory (3 / 4) J (i.val + 1))) :
    (E.sum ((Z.1.sum Z.2).sum (MarkedKernelFamily.sigma fun i => (F i).1.sum (F i).2))).joinedMass κ b s ≤
      ENNReal.ofReal (C * markedRemainderActivity J μ δ ε η) := by
  simp only [MarkedKernelFamily.sum_joinedMass, MarkedKernelFamily.sigma_joinedMass, tsum_fintype]
  have hm (k : ℕ) : 0 ≤ memory (3 / 4) J k := Real.rpow_nonneg (by norm_num) _
  refine (add_le_add hE (add_le_add (add_le_add hZ₁ hZ₂) (Finset.sum_le_sum
    (fun i _ => add_le_add (hF i).1 (hF i).2)))).trans_eq ?_
  have hF' (i : Fin J) :
      ENNReal.ofReal (C * η (i.val + 1) * ε * memory (3 / 4) J (i.val + 1)) +
        ENNReal.ofReal (C * η (i.val + 1) * ε ^ 2 * memory (3 / 4) J (i.val + 1)) =
      ENNReal.ofReal (C * (η (i.val + 1) * ε * memory (3 / 4) J (i.val + 1) +
        η (i.val + 1) * ε ^ 2 * memory (3 / 4) J (i.val + 1))) := by
    have hηi := hη (i.val + 1)
    have hmi := hm (i.val + 1)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let f (i : Fin J) := C * (η (i.val + 1) * ε * memory (3 / 4) J (i.val + 1) +
    η (i.val + 1) * ε ^ 2 * memory (3 / 4) J (i.val + 1))
  have hf (i : Fin J) : 0 ≤ f i := by
    have hηi := hη (i.val + 1)
    have hmi := hm (i.val + 1)
    dsimp only [f]
    positivity
  simp only [hF']
  change ENNReal.ofReal _ + (ENNReal.ofReal _ + ENNReal.ofReal _ + (∑ i, ENNReal.ofReal (f i))) = _
  have hη₀ := hη 0
  have hm₀ := hm 0
  have hZ₁' : 0 ≤ C * η 0 * δ * memory (3 / 4) J 0 := by positivity
  have hZ₂' : 0 ≤ C * η 0 * δ ^ 2 * memory (3 / 4) J 0 := by positivity
  have hsumPos : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => hf i
  have hE' : 0 ≤ C * μ * memory (3 / 4) J 0 := by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i), ← ENNReal.ofReal_add hZ₁' hZ₂',
    ← ENNReal.ofReal_add (add_nonneg hZ₁' hZ₂') hsumPos,
    ← ENNReal.ofReal_add hE' (add_nonneg (add_nonneg hZ₁' hZ₂') hsumPos)]
  congr 1
  unfold markedRemainderActivity f
  simp only [mul_add, Finset.mul_sum]
  ring

end TiltedIsing.Impl.RG.Packet3
