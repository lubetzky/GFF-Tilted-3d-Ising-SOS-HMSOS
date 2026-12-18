-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidRestrictedReserve

/-! # The all-depth restricted masses on the named item 4 reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- All selected birth families obey the prescribed restricted mass
on the common reserve and inner ball. The single coefficient is fixed
before the endpoint, observation depth and primitive activities.
See Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_restrictedMass_at_constants_of_valid (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1))
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    let R := D.item4ReserveConstantsOfValid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * R.κWide, mul_pos (Real.sqrt_pos.2 (by norm_num))
      (mul_pos (by norm_num) R.κ_pos)⟩
    ∃ C : ℝ, 0 < C ∧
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
      let P : Item4Pencil D := ⟨hp ▸ W.toJetKernel, h, dg, η, ε.val, zRef⟩
      letI _normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
      ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Qin J) item4InnerRadius, ∀ v,
        ∀ k : Fin (J + 1), P.RestrictedMass x v δ R.κ R.b C k := by
  intro R θ
  obtain ⟨L, C₀, Ctag, Ccov, Cend, _, hC₀, _, hCcov, hCend, _, _, _, _, _, _, hData⟩ :=
    D.item4_taggedPrefix_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  let C := max C₀ (max Cend Ccov)
  refine ⟨C, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell Qin P x hx v k
  obtain ⟨_, _, _, hInitial, hPositive⟩ :=
    hData ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell
  by_cases hk : k.val = 0
  · have he : k = 0 := Fin.ext hk
    rw [he]
    exact P.restrictedMass_mono_coefficient x v δ R.κ R.b C₀ C 0 hδ ε.property.1.le
      (hη 0 (Nat.zero_le J)).le (le_max_left _ _) (hInitial x hx v)
  · obtain ⟨hCov, hEnd⟩ := hPositive x hx v k hk
    have hηk := (hη k.val (Nat.le_of_lt_succ k.isLt)).le
    have hMass := P.restrictedMass_of_positiveRestrictions_max x v δ R.κ R.b Cend Ccov k hk
      hδ ε.property.1.le hηk hEnd hCov
    exact P.restrictedMass_mono_coefficient x v δ R.κ R.b (max Cend Ccov) C k hδ ε.property.1.le
      hηk (le_max_right _ _) hMass

end TiltedIsing.Impl.RG.Packet3
