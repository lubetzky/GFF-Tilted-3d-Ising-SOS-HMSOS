-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJointAction

import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedChartSum
import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Tactic

/-! # Transport of a directional amplitude through the marked suffix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem embed_smul (D : KernelChart) (j : ℕ) (K : JetLocalCoefficients) (c : ℂ) :
    D.embed j (jetFlowLocalDecode (c • jetFlowLocalEncode K)) = (D.embed j K).smul c := by
  apply JetKernel.ext_value
  funext n a x
  cases ht : D.loc <;>
    simp only [KernelChart.embed, ht, jetFlowLocalDecode, jetFlowLocalEncode, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, JetKernel.localize, JetKernel.add, JetKernel.finSum,
      JetKernel.smul, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, mul_zero, zero_mul,
      mul_add, Finset.mul_sum]
  all_goals
    split_ifs <;> (try omega) <;> ring_nf <;>
      simp only [Finset.sum_const_zero, zero_add, add_zero]

/-- The fixed spatial trim is homogeneous on the full kernel carrier. -/
theorem KernelChart.rem_smul (D : KernelChart) (j : ℕ) (K : JetKernel D.p) (c : ℂ) :
    D.rem j (K.smul c) = (D.rem j K).smul c := by
  letI sampler : JetSamplingKernel := D.sampler
  cases hD : D.loc
  · simpa only [KernelChart.rem, hD] using K.trim_smul c D.shell j
  · let s := infraredScale D.shell j
    have hloc : D.embed j ((K.smul c).localReadout s) = (D.embed j (K.localReadout s)).smul c :=
      (congrArg (D.embed j ∘ jetFlowLocalDecode) (K.localReadout_smul c s)).trans
        (embed_smul D j _ c)
    unfold KernelChart.rem
    simp only [hD]
    rw [show infraredScale D.shell j = s from rfl, hloc]
    have h : (K.smul c).add (((D.embed j (K.localReadout s)).smul c).smul (-1)) =
        (K.add ((D.embed j (K.localReadout s)).smul (-1))).smul c := by
      apply JetKernel.ext_value
      funext n a x
      simp only [JetKernel.add, JetKernel.smul]
      ring
    rw [h, JetKernel.trim_smul]

private theorem normalize_smul {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (ζ c : ℂ) :
    (K.smul c).normalize ζ = (K.normalize ζ).smul c := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.smul, JetKernel.normalize]
  ring

private theorem oneStepColor_insertNth_smul {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (g : JetKernelOneStepPairingData p) (a : JetKernelOneStepColorDatum (r + 1))
    (slot : Fin (r + 1)) (X : JetKernel p) (K : Fin r → JetKernel p) (c : ℂ) :
    JetKernel.oneStepColorContraction g (r + 1) a (Fin.insertNth slot (X.smul c) K) =
      (JetKernel.oneStepColorContraction g (r + 1) a (Fin.insertNth slot X K)).smul c := by
  let W := Fin.insertNth (α := fun _ => JetKernel p) slot X K
  have h (Y : JetKernel p) : Fin.insertNth slot Y K = Function.update W slot Y := by
    symm
    apply Fin.eq_insertNth_iff.mpr
    constructor
    · simp
    · funext i
      simp [W]
  rw [h, h, JetKernel.oneStepColorContraction_update_smul]

/-- Scaling the distinguished child scales each actual marked output by
the same scalar. All ordered sibling kernels are held fixed. -/
theorem KernelChart.markedStep_smul
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {I : Type} (K : I → JetKernel D.p) (c : ℂ) (a : SingleMarkStepIx R.Ix I) :
    D.sineMarkedStep H R (fun i => (K i).smul c) a = (D.sineMarkedStep H R K a).smul c := by
  rw [D.sineMarkedStep_eq_preparedMarkedContract, D.sineMarkedStep_eq_preparedMarkedContract]
  let ζ := 1 + KernelChart.z H
  let U := D.rootInput H (R.insert (D.oldLocal H))
  let e := D.inheritedMarkedStepEquiv H R I
  let L (i : I) := (K i).normalize ζ
  change U.endpointMarkedContract (D.pair H) (fun i => ((K i).smul c).normalize ζ) (e a) =
    (U.endpointMarkedContract (D.pair H) L (e a)).smul c
  simp only [normalize_smul]
  rcases e a with i | (⟨d, i⟩ | ⟨r, d, slot, i, siblings⟩)
  · rfl
  · have h (X : JetKernel D.p) :
        (fun _ : Fin 1 => X) = Function.update (fun _ => L i) 0 X := by
      funext k
      rw [Subsingleton.elim k 0, Function.update_self]
    change JetKernel.oneStepColorContraction (D.pair H) 1 d.datum (fun _ => (L i).smul c) =
      (JetKernel.oneStepColorContraction (D.pair H) 1 d.datum (fun _ => L i)).smul c
    let g := D.pair H
    calc
      _ = JetKernel.oneStepColorContraction g 1 d.datum
          (Function.update (fun _ => L i) 0 ((L i).smul c)) :=
        congrArg (JetKernel.oneStepColorContraction g 1 d.datum) (h _)
      _ = (JetKernel.oneStepColorContraction g 1 d.datum
          (Function.update (fun _ => L i) 0 (L i))).smul c :=
        JetKernel.oneStepColorContraction_update_smul g d.datum _ 0 c (L i)
      _ = _ := congrArg (fun u => (JetKernel.oneStepColorContraction g 1 d.datum u).smul c) (h _).symm
  · let g := D.pair H
    let q := ((r + 2).factorial : ℂ)⁻¹
    change (JetKernel.oneStepColorContraction g (r + 2) d
      (Fin.insertNth slot ((L i).smul c) (U.term ∘ siblings))).smul q =
      ((JetKernel.oneStepColorContraction g (r + 2) d
        (Fin.insertNth slot (L i) (U.term ∘ siblings))).smul q).smul c
    rw [oneStepColor_insertNth_smul]
    apply JetKernel.ext_value
    funext n α x
    simp only [JetKernel.smul]
    ring

/-- A scalar placed at the marked seed factors out of each subsequent
actual occurrence, through all intermediate fixed trims. -/
theorem KernelChart.markedTrimmedSuffix_smul
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) (c : ℂ) (n : ℕ) :
    D.sineMarkedSuffix V h k (fun i => (K i).smul c) n =
      let B := D.sineMarkedSuffix V h k K n
      ⟨B.1, fun a => (B.2 a).smul c⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let R := (D.rootOut V h (k + n)).map (D.rem (k + n + 1))
    let H : Hist (k + n + 1) := fun i => h i.val
    let step (B : (J : Type) × (J → JetKernel D.p)) : (J : Type) × (J → JetKernel D.p) :=
      ⟨SingleMarkStepIx R.Ix B.1, fun a => D.rem (k + n + 2) (D.sineMarkedStep H R B.2 a)⟩
    let B := D.sineMarkedSuffix V h k K n
    change step (D.sineMarkedSuffix V h k (fun i => (K i).smul c) n) =
      ⟨(step B).1, fun a => ((step B).2 a).smul c⟩
    rw [ih]
    apply congrArg (Sigma.mk (SingleMarkStepIx R.Ix B.1))
    funext i
    exact (congrArg (D.rem (k + n + 2)) (D.markedStep_smul H R B.2 c i)).trans
      (D.rem_smul _ _ _)

/-- At any later observation depth the same amplitude factors out of the
untrimmed signed rows. This permits marking first and choosing a direction
in the primitive pencil afterwards. -/
theorem KernelChart.markedActionSuffix_smul
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) (c : ℂ) (n : ℕ) :
    D.markedActionSuffix V h k (fun i => (K i).smul c) n =
      (D.markedActionSuffix V h k K n).map (JetKernel.smul c) := by
  cases n with
  | zero => rfl
  | succ n =>
    let R := (D.rootOut V h (k + n)).map (D.rem (k + n + 1))
    let H : Hist (k + n + 1) := fun i => h i.val
    let step (B : (J : Type) × (J → JetKernel D.p)) : MarkedKernelFamily D.p :=
      ⟨SingleMarkStepIx R.Ix B.1, D.sineMarkedStep H R B.2⟩
    let L (i : I) := D.rem (k + 1) (K i)
    let B := D.sineMarkedSuffix V h k L n
    have hseed : (fun i => D.rem (k + 1) ((K i).smul c)) = (fun i => (L i).smul c) :=
      funext fun i => D.rem_smul _ _ _
    change step (D.sineMarkedSuffix V h k (fun i => D.rem (k + 1) ((K i).smul c)) n) =
      (step B).map (JetKernel.smul c)
    rw [hseed, D.markedTrimmedSuffix_smul]
    apply congrArg (MarkedKernelFamily.mk (SingleMarkStepIx R.Ix B.1))
    funext i
    exact D.markedStep_smul _ _ _ _ i

end TiltedIsing.Impl.RG.Packet3
