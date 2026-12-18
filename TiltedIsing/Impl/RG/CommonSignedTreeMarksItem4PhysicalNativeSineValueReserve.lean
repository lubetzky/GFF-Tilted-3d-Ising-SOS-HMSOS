-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidCommonReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalLiftNorm
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalWideRaw
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootPrimitiveEnvelope
import Mathlib.Tactic

/-! # Uniform raw and trimmed value lifts for the supported native sampler -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Quantitative bounds for the reverse correction pencils on the chart's
outgoing-valid sampler. The previous wide trim bounds the positive-shell
raw contraction in the same outgoing norm. The bounds are uniform over all
pencil centres and directions with the selected primitive budgets. -/
theorem KernelChart.item4Physical_valueReserve_of_valid (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1))
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    ∃ (R : Item4ReserveConstants) (T : ℝ) (B : ℕ → ℝ),
      0 ≤ T ∧ (∀ J, 0 ≤ B J) ∧ R.κWide ≤ κ₀ ∧ 0 < R.ε₀ ∧
      D.Item4ReserveAt c₁ cΓ M κ₀ ℓ R (fun {J Qin Qout} P _ =>
        let L := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)
        P.NormalReserve L item4OuterRadius item4InnerRadius ∧
        ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4InnerRadius,
          (0 < J → ‖L.action x‖ ≤ B J) ∧ ‖L.remainder x‖ ≤ T)
    := by
  classical
  obtain ⟨cap, hcap, hRaw⟩ := D.item4Physical_positiveRawMass_of_previousTrim
  let cap' := min κ₀ cap
  obtain ⟨R, A₀, hA₀, hGram, _, _, _, _, _, hκcap, hε, hr, hrr, hr₁, hCap, hReserve⟩ :=
    D.item4_commonReserve_of_degreeCosts_of_valid hValid c₁ cΓ M cap' ℓ hc₁ hcΓ hM
      (lt_min hκ₀ hcap) hℓ hℓ₁ (fun _ => (0, 0)) (fun _ => ⟨le_rfl, le_rfl⟩)
  have hκWide : R.κ ≤ R.κWide := by
    dsimp only [Item4ReserveConstants.κWide]
    linarith [R.κ_pos]
  have hbWide : 1 ≤ R.bWide := by
    dsimp only [Item4ReserveConstants.bWide]
    linarith [R.b_ge_one]
  have hbB : R.b ≤ R.bWide := by
    dsimp only [Item4ReserveConstants.bWide]
    linarith [R.b_ge_one]
  obtain ⟨e, he, hBounds⟩ := hRaw R.κ R.κ_pos (hκWide.trans (hκcap.trans (min_le_right _ _)))
    R.bWide M (2 * c₁) (2 * cΓ) A₀ hbWide hM (by positivity) (by positivity) hA₀.le hGram
  let ε₀ := min R.ε₀ (e / (1 + item4OuterRadius))
  have hden : 0 < 1 + item4OuterRadius := by norm_num [item4OuterRadius]
  have hε₀ : 0 < ε₀ := lt_min hε (div_pos he hden)
  have hSmall : (1 + item4OuterRadius) * ε₀ ≤ e := by
    rw [mul_comm]
    exact (le_div_iff₀ hden).mp (min_le_right _ _)
  let R' : Item4ReserveConstants := { R with
    ε₀ := ε₀
    ε₀_le_inputDegree_inv := (min_le_left _ _).trans R.ε₀_le_inputDegree_inv }
  let T := A₀ * ((1 + item4OuterRadius) * ε₀)
  have hT : 0 ≤ T := mul_nonneg hA₀.le (mul_nonneg hden.le hε₀.le)
  let B : ℕ → ℝ
    | 0 => 0
    | j + 1 => (hBounds j).choose
  have hB (j : ℕ) : 0 ≤ B j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact (hBounds j).choose_spec.1
  refine ⟨R', T, B, hT, hB, hκcap.trans (min_le_left _ _), hε₀,
    hκcap.trans (min_le_left _ _), hε₀, hr, hrr, hr₁,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hden.le).trans hCap, ?_⟩
  intro θ ε W hp δ h J dg η zRef hε' hδ hδε hz hRef hW hη h₀ t₀ hShell V Qin Qout P L
  letI normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
  letI complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
  have hεR : ε.val ≤ R.ε₀ := hε'.trans (min_le_left _ _)
  obtain ⟨hN, hWide⟩ := hReserve ε W hp δ h J dg η zRef hεR hδ hδε hz hRef hW hη h₀ t₀ hShell
  let r := item4OuterRadius
  let e' := (1 + r) * P.activity
  have he' : 0 ≤ e' := mul_nonneg hden.le ε.property.1.le
  have he'e : e' ≤ e := (mul_le_mul_of_nonneg_left hε' hden.le).trans hSmall
  have hPcap : e' ≤ 1 / 96 :=
    ((mul_le_mul_of_nonneg_left hεR hden.le).trans hCap).trans (min_le_left _ _)
  have hθ : R.κ * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
    have hh : Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 :=
      Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr (by norm_num)))
    have hh' := mul_le_mul_of_nonneg_left hh R.κ_pos.le
    calc
      _ ≤ R.κ * Real.sqrt 2 := hh'
      _ ≤ θ.val := by
        change _ ≤ Real.sqrt 2 * R.κWide
        rw [mul_comm R.κ]
        exact mul_le_mul_of_nonneg_left hκWide (Real.sqrt_nonneg _)
  have hκθ : R.κ ≤ θ.val := by
    have hh : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num))
    exact (le_mul_of_one_le_right R.κ_pos.le hh).trans hθ
  have hkrt : 0 ≤ R.κ * Real.sqrt (Real.sqrt 2) :=
    mul_nonneg R.κ_pos.le (Real.sqrt_nonneg _)
  obtain ⟨S₀⟩ := h₀
  obtain ⟨T₀⟩ := t₀
  have hHist (k : ℕ) (hk : k < J) :
      ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity :=
    ⟨(hShell k hk).1, (hShell k hk).2.1⟩
  have hShell' (k : ℕ) (hk : k < J) :
      let s := infraredScale D.shell (k + 1)
      let d := P.relativeActivity (k + 1)
      let G := P.basePair (k + 1)
      let dG := P.covarianceDirection (k + 1)
      match D.loc with
      | .taylor =>
        Nonempty (JetKernelTreeShellControl G (R.κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl dG (R.κ * Real.sqrt (Real.sqrt 2)) s (d * c₁) (d * cΓ))
      | .sine =>
        Nonempty (SineBranchShellControl G R.κ s c₁ cΓ M) ∧
        Nonempty (SineBranchShellControl dG R.κ s (d * c₁) (d * cΓ) M) := by
    have hh := (hShell k hk).2.2
    cases hl : D.loc
    · rw [hl] at hh
      obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
      exact ⟨⟨S.lowerRate hkrt hθ⟩, ⟨T.lowerRate hkrt hθ⟩⟩
    · rw [hl] at hh
      obtain ⟨⟨S⟩, ⟨T⟩⟩ := hh
      exact ⟨⟨S.lowerRate R.κ_pos.le hκθ⟩, ⟨T.lowerRate R.κ_pos.le hκθ⟩⟩
  obtain ⟨_, hMoveHist, hMoveShell⟩ := P.rootControls_of_scaledBall (Q := Qin) R.κ c₁ cΓ M r hM hr₁.le
    ε.property.1.le hPcap hη hz hRef hHist (S₀.lowerRate hkrt hθ) (T₀.lowerRate hkrt hθ) hShell'
  refine ⟨hN, ?_⟩
  intro x hx
  have hx' := ball_subset_ball hrr.le hx
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + a.history
  let V' := P.V.add (x.endpoint.smul (P.activity : ℂ))
  let g' := D.item4Pair P.history u P.covarianceDirection a.1.covariance
  have hWide' := hWide x hx'
  have hTrim : (∑' i : Item4RootIx J, (D.rem (J + 1) ((P.roots x).term i)).normAt Qout.κ Qout.ρ Qout.s) ≤
      ENNReal.ofReal T := by
    have hScale : 0 ≤ Qout.s := Qout.scale_pos.le
    have hMono (i : Item4RootIx J) :
        (D.rem (J + 1) ((P.roots x).term i)).normAt Qout.κ Qout.ρ Qout.s ≤
        wickJoinedNormAt (D.rem (J + 1) ((P.roots x).term i)) R.κ R.bWide Qout.s :=
      (wickNormAt_le_joinedNormAt _ _ _ _ R.κ_pos.le hScale).trans
        (item4_joined_mono_reserve _ le_rfl (zero_lt_one.trans_le R.b_ge_one).le hbB hScale)
    refine (ENNReal.tsum_le_tsum hMono).trans ((hWide' J le_rfl).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hε' hden.le) hA₀.le)
  have hTrimNorm : ‖L.remainder x‖ ≤ T := by
    obtain ⟨_, hVal, _⟩ := hN
    refine item4Physical_norm_tsum_of_kernelMass (fun i => L.trim i x) hT ?_
    have hV (i : Item4RootIx J) : (L.trim i x).val = D.rem (J + 1) ((P.roots x).term i) :=
      (hVal x hx' i).2
    simpa only [hV] using hTrim
  refine ⟨?_, hTrimNorm⟩
  intro hj
  cases J with
  | zero => omega
  | succ j =>
    have hj' := Nat.lt_succ_self j
    obtain ⟨hL, hZ, hZ₉₆⟩ := hMoveHist j hj' x hx'
    obtain ⟨radius, hRadius, hG, hLines⟩ := hMoveShell j hj'
    let old := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1)) (a.1.covariance (j + 1))
    have hg : g' (j + 1) = rescalePairing old (1 + (u (j + 1)).2) := rfl
    have hRaw := (hBounds j).choose_spec.2 V' u g' old radius e' (hValid (j + 1)) he' he'e
      hRadius hL hZ hZ₉₆ hg (hG x hx')
      (fun hS => ⟨(hLines hS).1, (hLines hS).2 x hx'⟩) (hWide' j (Nat.le_succ j))
    have hRaw' : (∑' i : Item4RootIx (j + 1), ((P.roots x).term i).normAt Qout.κ Qout.ρ Qout.s) ≤ ENNReal.ofReal (B (j + 1)) :=
      (ENNReal.tsum_le_tsum (fun i => item4_normAt_le_of_weights ((P.roots x).term i)
        le_rfl (zero_lt_one.trans_le R.b_ge_one).le hbB Qout.scale_pos)).trans hRaw
    exact (P.action_remainder_norm_le_of_rootMass L hN hrr.le hx (hBounds j).choose_spec.1 hT
      hRaw' hTrim).1

end TiltedIsing.Impl.RG.Packet3
