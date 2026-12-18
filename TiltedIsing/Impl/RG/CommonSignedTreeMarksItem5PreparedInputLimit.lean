-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit

/-! # Pointwise limits of the moving prepared inputs -/

public section

open Filter Topology

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The ordinary endpoint at shell zero and the production trim at positive shells,
before the prescribed local term is added. -/
@[expose] noncomputable def ordinaryRemainder (B : Item5PrimitivePrefix D) : ℕ → JetKernel D.p
  | 0 => B.ordinary
  | j + 1 => D.rem (j + 1)
      ((jetKernelCanonicalIntegration (fun _ => B.paired j)).integration j
        (D.input (j := j) (fun i => B.history i.val) (B.ordinaryPrefix j)))

private theorem ordinaryPrefix_eq_local_add_remainder (B : Item5PrimitivePrefix D) (j : ℕ) :
    B.ordinaryPrefix j =
      if j = 0 then B.ordinaryRemainder j
      else (D.oldLocal (fun i : Fin (j + 1) => B.history i.val)).add (B.ordinaryRemainder j) := by
  cases j with
  | zero => rw [ite_eq_left rfl]; rfl
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    rfl

/-- The production ordinary remainder that supplies the prepared-input
limit is the initial kernel at zero and the production trim thereafter. -/
theorem tendsto_preparedInput_of_remainderLimits (B : Item5PrimitivePrefix D) (j : ℕ)
    (hordinary : ∀ n l x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value n l x)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value n l x)))
    (hsource : ∀ e n l x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source e n l x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j e n l x))) :
    ∀ e n l x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).prepared
        (fun i : Fin (j + 1) => B.history i.val) (B.source j) e n l x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrepared j e n l x)) := by
  intro e n l x
  let H : Hist j := fun i => B.history i.val
  let V (F : Item5Cutoff) := B.centeredPrefix F.1 j
  cases e with
  | nil =>
    have hinput : Tendsto (fun F : Item5Cutoff => ((V F).ordinaryInput H).value n l x)
        Item5Cutoff.exhaustion (𝓝 ((B.ordinaryPrefix j).value n l x)) := by
      rw [B.ordinaryPrefix_eq_local_add_remainder j]
      simp only [Item5CenteredState.ordinaryInput]
      by_cases hj : j = 0
      · simpa only [ite_eq_left hj] using hordinary n l x
      · simp only [ite_eq_right hj, JetKernel.add]
        exact tendsto_const_nhds.add (hordinary n l x)
    let b := ((D.kin j (KernelChart.z H)).smul (-1)).value n l x
    let c := (if j = 0 then JetKernel.zero D.p
      else jetLocalQuartic D.p (H (Fin.last j)).1.2.2).value n l x
    let w := (1 + KernelChart.z H)⁻¹ ^ (n / 2)
    change Tendsto (fun F => w * (((V F).ordinaryInput H).value n l x + b) + c)
      Item5Cutoff.exhaustion (𝓝 (w * ((B.ordinaryPrefix j).value n l x + b) + c))
    exact (tendsto_const_nhds.mul (hinput.add tendsto_const_nhds)).add tendsto_const_nhds
  | cons e es =>
    let c := (if j ≠ 0 ∧ es = [] then sourceLocal e (B.source j e)
      else fun _ _ _ => 0) n l x
    let w := (1 + KernelChart.z H)⁻¹ ^ (n / 2)
    change Tendsto (fun F => w * (V F).source (e, es) n l x + c)
      Item5Cutoff.exhaustion (𝓝 (w * B.sourcePrefix j (e, es) n l x + c))
    exact (tendsto_const_nhds.mul (hsource (e, es) n l x)).add tendsto_const_nhds

/-- The moving prepared inputs already agree with production at shell
zero, where both prefixes read the same endpoints. -/
theorem tendsto_preparedInput_zero (B : Item5PrimitivePrefix D) :
    ∀ e n l x, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 0).prepared
        (fun i : Fin 1 => B.history i.val) (B.source 0) e n l x)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrepared 0 e n l x)) :=
  B.tendsto_preparedInput_of_remainderLimits 0
    (fun _ _ _ => tendsto_const_nhds) (fun _ _ _ _ => tendsto_const_nhds)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
