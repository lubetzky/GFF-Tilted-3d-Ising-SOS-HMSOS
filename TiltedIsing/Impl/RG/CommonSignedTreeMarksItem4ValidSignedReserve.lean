-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SignedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidRestrictedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidFirstReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidSignedInduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootPrimitiveEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Signed birth reassembly on the common item 4 reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The signed action and fixed-trim birth sums on the same canonical
lift and weights as the normal-reserve theorem. All primitive controls
are those of the prescribed chart. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_signedBirthSums_at_constants_of_valid (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1))
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    let R := D.item4ReserveConstantsOfValid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * R.κWide, mul_pos (Real.sqrt_pos.2 (by norm_num))
      (mul_pos (by norm_num) R.κ_pos)⟩
    ∀ (ε : ConditionalRGDegreeParameter) (W : RenormalizedQuasiparticleInteraction)
      (hp : W.fermiPoint = D.p) (δ : ℝ) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ R.ε₀ → 0 ≤ δ → δ ≤ ε.val → (h 0).2 = 0 → 1 + zRef ≠ 0 →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
      (∀ k ≤ J, 0 < η k) →
      Nonempty (JetKernelTreeShellControl (D.pair (j := 0) (fun i => h i.val))
        θ.val (infraredScale D.shell 0) c₁ cΓ) →
      Nonempty (JetKernelTreeShellControl (dg 0)
        θ.val (infraredScale D.shell 0) (η 0 * c₁) (η 0 * cΓ)) →
      (∀ k < J,
        let H : Hist (k + 1) := fun i => h i.val
        let s := infraredScale D.shell (k + 1)
        ‖(h (k + 1)).1‖ ≤ ε.val ∧ ‖(h (k + 1)).2‖ ≤ ε.val ∧
        match D.loc with
        | .taylor =>
          Nonempty (JetKernelTreeShellControl (D.oldUnitPair H) θ.val s c₁ cΓ) ∧
          Nonempty (JetKernelTreeShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ))
        | .sine =>
          Nonempty (SineBranchShellControl (D.oldUnitPair H) θ.val s c₁ cΓ M) ∧
          Nonempty (SineBranchShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ) M)) →
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * R.bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans_le R.b_ge_one)),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨R.κ, R.b, infraredScale D.shell (J + 1),
        zero_lt_one.trans_le R.b_ge_one, div_pos D.shell.dStar.property (by positivity)⟩
      let P : Item4Pencil D := ⟨hp ▸ W.toJetKernel, h, dg, η, ε.val, zRef⟩
      letI _normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
      let L := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)
      ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4InnerRadius, ∀ v,
        HasSum (fun i => L.marked i x v) (fderiv ℂ L.action x v) ∧
        HasSum (fun i => L.trimMarked i x v) (fderiv ℂ L.remainder x v) := by
  intro R θ ε W hp δ h J dg η zRef hε hδ hδε hzero hRef hW hη h₀ t₀ hShell Qin Qout P L
  letI nInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
  letI cInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
  obtain ⟨_, _, _, hrr, hr₁, hCap, hNormal⟩ :=
    D.item4_normalReserve_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  have hNorm j (hj : j ≤ J) :=
    hNormal ε W hp δ h j dg η zRef hε hδ hδε hzero hRef hW
      (fun k hk => hη k (hk.trans hj)) h₀ t₀ (fun k hk => hShell k (hk.trans_le hj))
  have hZero :=
    (D.item4_firstBirthHasSum_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
      ε W hp δ h dg η zRef hε hδ hδε hzero hRef hW (hη 0 (Nat.zero_le J)) h₀ t₀).2
  have hG : 0 ≤ R.κ * Real.sqrt (Real.sqrt 2) :=
    mul_nonneg R.κ_pos.le (Real.sqrt_nonneg _)
  have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num))
  have hkG : R.κ ≤ R.κ * Real.sqrt (Real.sqrt 2) := le_mul_of_one_le_right R.κ_pos.le hroot
  have hkθ : R.κ * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
    have hle := Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)))
    change R.κ * Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 * (2 * R.κ)
    calc
      _ ≤ R.κ * Real.sqrt 2 := mul_le_mul_of_nonneg_left hle R.κ_pos.le
      _ ≤ _ := by rw [mul_comm R.κ]; gcongr; linarith [R.κ_pos]
  obtain ⟨S₀⟩ := h₀
  obtain ⟨T₀⟩ := t₀
  have hShell' (j : ℕ) (hj : j < J) :
      let s := infraredScale D.shell (j + 1)
      let e := P.relativeActivity (j + 1)
      let G := P.basePair (j + 1)
      let dG := P.covarianceDirection (j + 1)
      match D.loc with
      | .taylor =>
        Nonempty (JetKernelTreeShellControl G (R.κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl dG (R.κ * Real.sqrt (Real.sqrt 2)) s (e * c₁) (e * cΓ))
      | .sine =>
        Nonempty (SineBranchShellControl G R.κ s c₁ cΓ M) ∧
        Nonempty (SineBranchShellControl dG R.κ s (e * c₁) (e * cΓ) M) := by
    have hj' := (hShell j hj).2.2
    cases hD : D.loc
    · rw [hD] at hj'
      obtain ⟨⟨S⟩, ⟨T⟩⟩ := hj'
      exact ⟨⟨S.lowerRate hG hkθ⟩, ⟨T.lowerRate hG hkθ⟩⟩
    · rw [hD] at hj'
      obtain ⟨⟨S⟩, ⟨T⟩⟩ := hj'
      exact ⟨⟨S.lowerRate R.κ_pos.le (hkG.trans hkθ)⟩, ⟨T.lowerRate R.κ_pos.le (hkG.trans hkθ)⟩⟩
  apply P.item4_signedBirthSums_of_normalReserves_of_valid (Qin := Qin) (J := J) hValid R.κ_pos R.b_ge_one hrr.le
    hNorm (fun x hx v => (hZero x hx v).1) _ J le_rfl
  intro j hj x hx v a av u ζ G dG
  have hε' : (1 + item4OuterRadius) * P.activity ≤ (1 / 96 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hε (by norm_num [item4OuterRadius] : 0 ≤ 1 + item4OuterRadius)
    exact (h.trans hCap).trans (min_le_left _ _)
  -- Use the same perturbation estimate on the shorter history through this successor.
  have hCtr' := P.rootControls_of_scaledBall (Q := Qin) (J := j + 1)
    R.κ c₁ cΓ M item4OuterRadius hM hr₁.le ε.property.1.le hε'
    (fun k hk => hη k (hk.trans (Nat.succ_le_of_lt hj))) hzero hRef
    (fun k hk => ⟨(hShell k (hk.trans_le (Nat.succ_le_of_lt hj))).1,
      (hShell k (hk.trans_le (Nat.succ_le_of_lt hj))).2.1⟩)
    (S₀.lowerRate hG hkθ) (T₀.lowerRate hG hkθ)
    (fun k hk => hShell' k (hk.trans_le (Nat.succ_le_of_lt hj)))
  have hx' := ball_subset_ball hrr.le hx
  have hz := (hCtr'.2.1 j (Nat.lt_succ_self j) x hx').2.2
  have hζ : ζ ≠ 0 := by
    intro hh
    have hneg : (u (j + 1)).2 = -1 := by
      change (1 : ℂ) + (u (j + 1)).2 = 0 at hh
      linear_combination hh
    change ‖(u (j + 1)).2‖ ≤ (1 / 96 : ℝ) at hz
    rw [hneg, norm_neg, norm_one] at hz
    norm_num at hz
  obtain ⟨_, _, hMoving, _⟩ := hCtr'.2.2 j (Nat.lt_succ_self j)
  obtain ⟨S, _⟩ := hMoving x hx'
  have hDir : Nonempty (JetKernelTreeShellControl (dg (j + 1)) R.κ
      (infraredScale D.shell (j + 1)) (η (j + 1) * c₁) (η (j + 1) * cΓ)) := by
    have hh := hShell' j hj
    cases hD : D.loc
    · rw [hD] at hh
      obtain ⟨T⟩ := hh.2
      exact ⟨T.lowerRate R.κ_pos.le hkG⟩
    · rw [hD] at hh
      obtain ⟨T⟩ := hh.2
      exact ⟨T.shell.lowerRate R.κ_pos.le hkG⟩
  obtain ⟨T⟩ := hDir
  let q := ‖av.1.covariance (j + 1)‖ + 1
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq' : ‖av.1.covariance (j + 1)‖ ≤ q := le_add_of_nonneg_right zero_le_one
  let d := q * η (j + 1) / 2
  have hd : 0 < d := div_pos (mul_pos hq (hη _ (Nat.succ_le_of_lt hj))) (by norm_num)
  have hT := rescalePairing_shellControl T (av.1.covariance (j + 1)) q hq hq'
  have hCoeff (c : ℝ) : q * (η (j + 1) * c) = d * (2 * c) := by dsimp only [d]; ring
  rw [hCoeff, hCoeff] at hT
  exact ⟨hζ, 2 * c₁, 2 * cΓ, d, hd, ⟨S.lowerRate R.κ_pos.le hkG⟩, ⟨hT⟩⟩

end TiltedIsing.Impl.RG.Packet3
