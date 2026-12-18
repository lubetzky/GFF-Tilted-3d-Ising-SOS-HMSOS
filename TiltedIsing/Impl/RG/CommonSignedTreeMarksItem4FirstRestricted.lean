-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainRestrictedBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksEndpointSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ScaledReserve
import Mathlib.Tactic

/-! # Shell-zero restricted masses for the moving full endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Shell-zero births satisfy the separate endpoint, unary and branch
activity bounds at the moving base point. The constants precede the
endpoint, direction and covariance activities. The initial tag
restricts a sum of nonnegative masses at this shell.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_firstBirthActivity_of_endpointBudget (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ →
      1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
        ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
          0 ≤ δ → δ ≤ P.activity → P.activity ≤ ε₀ →
          κ.val ≤ Q.κ → b ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
          wickJoinedNormAt P.V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          (P.history 0).2 = 0 → 0 < P.relativeActivity 0 →
          @JetSamplingKernel.Valid D.sampler D.shell 1 →
          JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2))
            (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
          ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) 1,
            let a := x.pencil P.activity P.relativeActivity P.ratio
            let u := P.history + a.history
            let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
            JetKernelTreeShellControl (g 0) (κ.val * Real.sqrt (Real.sqrt 2))
              (infraredScale D.shell 0) c₁ cΓ →
            ∀ v : Item4EndpointCoordinates D.p Q J,
              let μ := P.activity * v.endpointNorm
              let δx := δ + P.activity * x.endpointNorm
              let d := ‖(v.pencil P.activity P.relativeActivity P.ratio).1.covariance 0‖ * P.relativeActivity 0
              (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 .endpoint).term i)) ≤ ENNReal.ofReal (C * μ) ∧
              (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 .unary).term i)) ≤ ENNReal.ofReal (C * d * δx) ∧
              (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 .branch).term i)) ≤ ENNReal.ofReal (C * d * δx ^ 2) := by
  obtain ⟨cap, hcap, hOut⟩ := D.item4_outputActivity_sum_le_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ b c₁ cΓ hb hc₁ hcΓ hGram => ?_⟩
  obtain ⟨Cout, hCout, hOut⟩ := hOut κ.val κ.property hκ
  obtain ⟨Cend, hCend, hEnd⟩ := D.firstPencilInput_joinedMass_of_joined κ b hb
  obtain ⟨Cin, hCin, hIn⟩ := Item4Pencil.firstInputMass_of_endpointBudget (D := D) κ b hb
  let lam := 2 * (c₁ / cΓ)
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  let ce := (4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * Cend
  let cs := 1000 * jetKernelOneStepSelfConstant * τ ^ 2 * Cin
  let cb := 500 * lam * Cin ^ 2
  let C := Cout * (1 + ce + cs + cb)
  have hlam : 0 < lam := mul_pos (by norm_num) (div_pos hc₁ hcΓ)
  have hε : 0 < (2 * lam * Cin)⁻¹ := inv_pos.mpr (by positivity)
  have hJ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hce : 0 ≤ ce := by dsimp only [ce]; positivity
  have hcs : 0 ≤ cs := by dsimp only [cs]; positivity
  have hcb : 0 ≤ cb := by dsimp only [cb]; positivity
  have hC : 0 < C := mul_pos hCout (by linarith only [hce, hcs, hcb])
  refine ⟨C, (2 * lam * Cin)⁻¹, hC, hε, ?_⟩
  intro J Q P δ hδ hδε hε₀ hκQ hbQ hs hV hz hη hv T x hx a u g S v
  let s := infraredScale D.shell 0
  let β := (v.pencil P.activity P.relativeActivity P.ratio).1.covariance 0
  let dV := v.endpoint.smul (P.activity : ℂ)
  let d := ‖β‖ * P.relativeActivity 0
  let μ := P.activity * v.endpointNorm
  let δx := δ + P.activity * x.endpointNorm
  let H : Hist 0 := fun i => u i.val
  let U := D.rootInput H (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
  have hP := hδ.trans hδε
  have hd : 0 ≤ d := mul_nonneg (norm_nonneg _) hη.le
  have hμ : 0 ≤ μ := mul_nonneg hP (norm_nonneg _)
  have hδx : 0 ≤ δx := add_nonneg hδ (mul_nonneg hP (norm_nonneg _))
  have hx' : x.endpointNorm ≤ 1 := (norm_fst_le x).trans (mem_ball_zero_iff.mp hx).le
  have hδx' : δx ≤ 2 * P.activity := by
    have h := mul_le_mul_of_nonneg_left hx' hP
    dsimp only [δx]
    linarith only [hδε, h]
  have hSmall : lam * (Cin * δx) ≤ 1 := by
    calc
      _ ≤ (2 * lam * Cin) * P.activity := by
        rw [show (2 * lam * Cin) * P.activity = lam * (Cin * (2 * P.activity)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδx' hCin.le) hlam.le
      _ ≤ 1 := (mul_le_mul_of_nonneg_left hε₀ (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity : 0 < 2 * lam * Cin).ne')
  have hU : (∑' i, wickJoinedNormAt (U.term i) κ.val b s) ≤ ENNReal.ofReal (Cin * δx) :=
    hIn P δ hδ hP hκQ hbQ hs hV hz x
  have hzH : KernelChart.z H = 0 := by
    change (P.history 0).2 + ((x.pencil P.activity P.relativeActivity P.ratio).history 0).2 = 0
    rw [hz, Item4Coordinates.history]
    exact zero_add _
  have hdV : wickJoinedNormAt dV κ.val b s ≤ ENNReal.ofReal μ := by
    have hD : wickJoinedNormAt v.endpoint κ.val b s ≤ ENNReal.ofReal v.endpointNorm := by
      change wickJoinedNormAt v.endpoint κ.val b (infraredScale D.shell 0) ≤ _
      rw [← hs]
      exact (item4_joined_mono_reserve _ hκQ (zero_le_one.trans hb) hbQ Q.scale_pos.le).trans_eq
        v.endpoint_joinedNorm
    change wickJoinedNormAt (v.endpoint.smul _) κ.val b s ≤ ENNReal.ofReal (P.activity * _)
    rw [wickJoinedNormAt_smul, Complex.norm_real, Real.norm_of_nonneg hP, ENNReal.ofReal_mul hP]
    exact mul_le_mul_right hD _
  have hD : (∑' i, wickJoinedNormAt ((D.initialRoots dV).term i) κ.val b s) ≤
      ENNReal.ofReal (Cend * μ) := by
    have h := hEnd dV μ hμ hdV H hzH
    have hr (i : Bool) : (D.rootInput H (D.initialRoots dV)).term (.inr i) =
        (D.initialRoots dV).term i := by
      change ((D.initialRoots dV).term i).normalize (1 + KernelChart.z H) = _
      rw [hzH, add_zero]
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.normalize]
    have hj := (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i : Bool => Sum.inr (α := Unit) i)
      Sum.inr_injective (fun i : Unit ⊕ Bool =>
        wickJoinedNormAt ((D.rootInput H (D.initialRoots dV)).term i) κ.val b s)).trans h
    change (∑' i : Bool, wickJoinedNormAt ((D.initialRoots dV).term i) κ.val b s) ≤ _
    refine (tsum_congr (g := fun i : Bool =>
      wickJoinedNormAt ((D.rootInput H (D.initialRoots dV)).term (.inr i)) κ.val b s) ?_).le.trans hj
    intro i
    exact congrArg (fun K => wickJoinedNormAt K κ.val b s) (hr i).symm
  have hGram' : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 :=
    hGram.trans' (by gcongr; linarith)
  have hSmall' : (c₁ / cΓ) * (Cin * δx) ≤ 1 := by
    dsimp only [lam] at hSmall
    nlinarith only [hSmall, mul_nonneg (div_nonneg hc₁.le hcΓ.le) (mul_nonneg hCin.le hδx)]
  have hPre (c : Item4BirthChannel) (q : ℝ) (hq : 0 ≤ q)
      (h : (∑' i, (wickJoinedReweight ((P.seed x v 0 c).term i) κ.val s).pretrimNorm κ.val b s) ≤
        ENNReal.ofReal q) :
      (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 c).term i)) ≤ ENNReal.ofReal (Cout * q) :=
    hOut b hb 0 hv _ q hq h
  have hE : (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 .endpoint).term i)) ≤
      ENNReal.ofReal (C * μ) := by
    have h := U.endpointMarkedContract_joinedPretrim_of_joined (g 0) (D.initialRoots dV).term
      S κ.property.le (zero_lt_one.trans_le hb) hGram' (mul_nonneg hCin.le hδx)
      (mul_nonneg hCend.le hμ) hSmall' hU hD
    have he : (4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * (Cend * μ) = ce * μ := by
      dsimp only [ce]
      ring
    rw [he] at h
    exact (hPre .endpoint (ce * μ) (mul_nonneg hce hμ) h).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hcs, hcb]) hCout.le) hμ))
  let sampler : JetSamplingKernel := D.sampler
  have hGram'' : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * τ ≤ 1 := by
    simpa only [norm_one, mul_one, τ] using hGram
  have hUn := (U.item4_unaryCovariance_pretrimMass_of_joined D.shell 0 κ.property.le (zero_lt_one.trans_le hb)
    S T hη 1 β (by norm_num) hGram'' (Cin * δx) (Cin * δx) hU
    ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hU)).1
  have hBr := (U.item4_plainBranchCovariance_pretrimMass_of_joined D.shell 0 κ.property.le (zero_lt_one.trans_le hb)
    S T hη 1 β one_ne_zero hGram'' (Cin * δx) (Cin * δx) (mul_nonneg hCin.le hδx) (mul_nonneg hCin.le hδx)
    hSmall hU ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hU)).1
  have hUout : (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 .unary).term i)) ≤
      ENNReal.ofReal (C * d * δx) := by
    have h := hPre .unary (cs * d * δx) (by positivity) (hUn.trans_eq (congrArg ENNReal.ofReal (by
      dsimp only [cs, d, τ]; ring)))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    dsimp only [C]
    gcongr
    linarith only [hce, hcb]
  have hBout : (∑' i, D.item4OutputActivity 0 κ.val b ((P.seed x v 0 .branch).term i)) ≤
      ENNReal.ofReal (C * d * δx ^ 2) := by
    have h := hPre .branch (cb * d * δx ^ 2) (by positivity) (hBr.trans_eq (congrArg ENNReal.ofReal (by
      dsimp only [cb, d, lam]; ring)))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    dsimp only [C]
    gcongr
    linarith only [hce, hcs]
  exact ⟨hE, hUout, hBout⟩

/-- In observation shell zero, all restricted masses follow from the
three separate birth activities and restriction of a nonnegative sum. -/
theorem KernelChart.item4_firstRestrictedMass_of_endpointBudget (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ →
      1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
        ∀ {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
          0 ≤ δ → δ ≤ P.activity → P.activity ≤ ε₀ →
          κ.val ≤ Q.κ → b ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
          wickJoinedNormAt P.V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          (P.history 0).2 = 0 → 0 < P.relativeActivity 0 →
          @JetSamplingKernel.Valid D.sampler D.shell 1 →
          JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2))
            (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
          ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q 0) 1,
            let a := x.pencil P.activity P.relativeActivity P.ratio
            let u := P.history + a.history
            let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
            JetKernelTreeShellControl (g 0) (κ.val * Real.sqrt (Real.sqrt 2))
              (infraredScale D.shell 0) c₁ cΓ →
            ∀ v : Item4EndpointCoordinates D.p Q 0, ∀ k : Fin 1, P.RestrictedMass x v δ κ.val b C k := by
  obtain ⟨cap, hcap, hFirst⟩ := D.item4_firstBirthActivity_of_endpointBudget
  refine ⟨cap, hcap, fun κ hκ b c₁ cΓ hb hc₁ hcΓ hGram => ?_⟩
  obtain ⟨C, ε₀, hC, hε₀, hFirst⟩ := hFirst κ hκ b c₁ cΓ hb hc₁ hcΓ hGram
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro Q P δ hδ hδε hε hκQ hbQ hs hV hz hη hv T x hx a u g S v k
  obtain ⟨hE, hUout, hBout⟩ := hFirst P δ hδ hδε hε hκQ hbQ hs hV hz hη hv T x hx S v
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  have hone : memory (3 / 4) 0 0 = 1 := by norm_num [memory]
  simp only [Item4Pencil.RestrictedMass, Fin.val_zero, Nat.sub_zero, ite_true, hone, mul_one,
    Item4Pencil.mark, KernelChart.item4Propagate, item4BirthOccurrence]
  refine ⟨hE, ?_, hUout, hBout, fun tree => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hE
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hUout
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hBout
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hUout
  · exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (hBout.trans_eq (congrArg ENNReal.ofReal (by ring)))

end TiltedIsing.Impl.RG.Packet3
