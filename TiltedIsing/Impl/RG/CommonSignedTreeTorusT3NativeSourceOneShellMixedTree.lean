-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedShift
import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier

/-! # Signed comparison on one mixed BBF history -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- On a single BBF history, reindex the torus input product using a pin
for each bulk child and absolute lifts for the sourced children. The plane
term uses the unrestricted lifted tree with its own residual determinant.
The resulting signed sum uses only the remaining sourced child shifts. -/
theorem sourcedMixedTree_sub_hasSum_of_input_of_tree
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (hroot : m root ≠ 0)
    (hbulk : ∀ i, m i = 0 → ∀ β (x : Fin (a.words i).length → ℤ × ℤ) t,
      K i β (fun j => x j + t) = K i β x)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (w : Fin N → L × Q[Γ]) (tree planeResidual : SourcedWordFiber Γ w → ℂ)
    (inputTorus treeTorus residualTorus : ℂ) (B : ℝ) :
    let X := SourcedWordFiber Γ w
    let H := {η : Fin (r + 1) → Γ // η root = 0}
    let shift (η : H) := sourcedFiberShift Γ a w η.val
    let base i := infraredTorusImageEquiv Γ ((w ((a.words i).get (pivot i))).2, 0)
    let K₀ i β x := if m i = 0 ∧ x (pivot i) ≠ base i then 0 else K i β x
    let F₀ (v : X) := jetKernelOneStepInputProduct a K₀ v.val
    let plane (v : X) := jetKernelOneStepInputProduct a K v.val * tree v * planeResidual v
    Summable (fun v => ‖F₀ v‖) → HasSum F₀ inputTorus →
    (∀ v, Summable (fun η : H => ‖tree (shift η v)‖) ∧
      HasSum (fun η : H => tree (shift η v)) treeTorus ∧
      (∑' η : H, ‖tree (shift η v)‖) ≤ B) →
    Summable (fun v => ‖plane v‖) →
    HasSum (fun v : X =>
      (∑' ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i,
        jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v.val)) *
          tree v * residualTorus - plane v)
      (inputTorus * treeTorus * residualTorus - ∑' v, plane v) := by
  intro X H shift base K₀ F₀ plane hF₀ hinput htree hplane
  have htorus := (sourced_treeShift_hasSum shift F₀ tree inputTorus treeTorus B
    hF₀ hinput htree).2
  refine ((htorus.mul_right residualTorus).sub hplane.of_norm.hasSum).congr_fun (fun v => ?_)
  let p (i : Fin (r + 1)) :=
    ((infraredTorusImageEquiv Γ).symm (v.val ((a.words i).get (pivot i))).2).2
  have hp (i : Fin (r + 1)) :
      (v.val ((a.words i).get (pivot i))).2 = base i + (p i).val := by
    let j := (a.words i).get (pivot i)
    let pair := (infraredTorusImageEquiv Γ).symm (v.val j).2
    have hlift : infraredTorusImageEquiv Γ pair = (v.val j).2 :=
      (infraredTorusImageEquiv Γ).apply_symm_apply _
    have hclass : pair.1 = (w j).2 := by
      rw [← infraredTorusImageEquiv_quotient Γ pair.1 pair.2, hlift]
      exact congrArg Prod.snd (congrFun v.property j)
    change _ = infraredTorusImageEquiv Γ ((w j).2, 0) + pair.2.val
    rw [← hclass, ← infraredTorusImageEquiv_add]
    exact hlift.symm
  have hsum := sourcedMixedShift_anchoredInput_tsum Γ a K root m hroot hbulk pivot base p
    v.val (fun i _ => hp i)
  have hbefore : (∑' η : H, F₀ ((shift η).symm v)) =
      ∑' ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i,
        jetKernelOneStepInputProduct a K
          (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v.val) := hsum
  rw [hbefore]

end TiltedIsing.Impl.RG
