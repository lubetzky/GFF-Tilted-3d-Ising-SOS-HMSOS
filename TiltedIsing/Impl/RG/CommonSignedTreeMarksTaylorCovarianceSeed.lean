-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorFirst

import Mathlib.Tactic

/-! # Covariance marks at positive Taylor shells -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- The actual plain incoming addresses of a positive Taylor shell,
in the previous field units. -/
@[expose] noncomputable def KernelChart.taylorMarkInput
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) : KernelRoots D.p :=
  ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize (1 + KernelChart.z H)⁻¹)

theorem KernelChart.taylorMarkInput_eq
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) :
    D.taylorMarkInput H R = D.oldUnitRootInput H (R.insert (D.oldLocal H)) := by
  unfold KernelChart.taylorMarkInput KernelChart.oldUnitRootInput
  rw [ite_eq_right (Nat.succ_ne_zero j)]

/-- The positive-shell Taylor branching mark retains two ordinary
child activities. Its initial-tagged restriction keeps the tagged
activity in one child, and both bounds use the fixed Taylor trim. -/
theorem KernelChart.taylorBranchMarkSeed_of_joined
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {dg : JetKernelOneStepPairingData D.p} {c₁ cΓ b η : ℝ}, 1 ≤ b → 0 < η →
          let G := D.oldUnitPair H
          let s := infraredScale D.shell (j + 1)
          let t := infraredScale D.shell (j + 2)
          JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ) →
          let ζ := 1 + KernelChart.z H
          ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
          let lam := 2 * (c₁ / cΓ)
          let U := D.taylorMarkInput H R
          ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → lam * x ≤ 1 →
            (∑' a, wickJoinedNormAt (U.term a) κ b s) ≤ ENNReal.ofReal x →
            (∑' a : {a : U.Ix // U.initialR a = true}, wickJoinedNormAt (U.term a.val) κ b s) ≤
              ENNReal.ofReal y →
            let K (a : PlainBranchMarkIndex U.Ix) :=
              wickMarkedRoot G dg s ζ a.1.2.1.family a.1.2.1.mask (fun i => U.term (a.1.2.2 i)) a.2
            let tag (a : PlainBranchMarkIndex U.Ix) :=
              (U.contract G).initialR (.inr (.inr a.1)) = true
            (∑' a, (K a).normAt κ b t) ≤ ENNReal.ofReal (500 * η * lam * x ^ 2) ∧
            (∑' a, ENNReal.ofReal ‖jetFlowLocalEncode ((K a).localReadout t)‖) ≤
              ENNReal.ofReal (C * η * lam * x ^ 2) ∧
            (∑' a, wickJoinedNormAt (D.rem (j + 2) (K a)) κ b t) ≤
              ENNReal.ofReal (C * η * lam * x ^ 2) ∧
            (∑' a : {a // tag a}, wickJoinedNormAt (D.rem (j + 2) (K a.val)) κ b t) ≤
              ENNReal.ofReal (C * η * lam * x * y) := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hκcap
  refine ⟨C * 500, by positivity, ?_⟩
  intro j H R hvalid dg c₁ cΓ b η hb hη G s t S T ζ hζ hreserve lam U x y hx hy hsmall hU hyU K tag
  obtain ⟨hfull, htag⟩ := wickMarkedPlain_branchPretrim_sum_of_shell D.shell (j + 1)
    hκ.le (zero_lt_one.trans_le hb) S T hη U ζ hζ hreserve x y hx hy hsmall hU hyU
  let P (a : PlainBranchMarkIndex U.Ix) := (wickJoinedReweight (K a) κ s).pretrimNorm κ b s
  have hF : (∑' a, P a) ≤ ENNReal.ofReal (500 * η * lam * x ^ 2) := by
    unfold PlainBranchMarkIndex
    rw [ENNReal.tsum_sigma']
    simp_rw [tsum_fintype (f := fun _ : WickMarkedRootIndex _ => _)]
    exact hfull
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
  let e : ((a : {a : B // (U.contract G).initialR (.inr (.inr a)) = true}) ×
     WickMarkedRootIndex a.val.2.1.family) ≃ {a // tag a} :=
    ⟨fun a => ⟨⟨a.1.val, a.2⟩, a.1.property⟩,
      fun a => ⟨⟨a.val.1, a.property⟩, a.val.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hT : (∑' a : {a // tag a}, P a.val) ≤ ENNReal.ofReal (500 * η * lam * x * y) := by
    rw [← e.tsum_eq (fun a => P a.val), ENNReal.tsum_sigma']
    simp_rw [tsum_fintype (f := fun _ : WickMarkedRootIndex _ => _)]
    exact htag
  obtain ⟨hRaw, hRead, hRem⟩ := htrim b hb (j + 1) hvalid K _ hF
  have hTagged := (htrim b hb (j + 1) hvalid (fun a : {a // tag a} => K a.val) _ hT).2.2
  exact ⟨hRaw, hRead.trans_eq (congrArg ENNReal.ofReal (by ring)),
    hRem.trans_eq (congrArg ENNReal.ofReal (by ring)),
    hTagged.trans_eq (congrArg ENNReal.ofReal (by ring))⟩

/-- The unary Taylor covariance mark has its residual-entry sum on the
actual prepared inputs. The outgoing fixed remainder retains their
ordinary activity. -/
theorem KernelChart.taylorSelfMarkSeed_of_joined
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {dg : JetKernelOneStepPairingData D.p} {c₁ cΓ b η : ℝ}, 1 ≤ b → 0 < η →
          let G := D.oldUnitPair H
          let s := infraredScale D.shell (j + 1)
          let t := infraredScale D.shell (j + 2)
          JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ) →
          let ζ := 1 + KernelChart.z H
          let τ := Real.sqrt ((5 / 4) * cΓ) / b
          ‖ζ - 1‖ ≤ 1 / 96 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * τ ≤ 1 →
          let U := D.taylorMarkInput H R
          ∀ x : ℝ, 0 ≤ x →
            (∑' a, wickJoinedNormAt (U.term a) κ b s) ≤ ENNReal.ofReal x →
            let K := wickFreshSelfRoot G dg s ζ U.term
            (∑' a, (K a).normAt κ b t) ≤ ENNReal.ofReal (C * η * x) ∧
            (∑' a, ENNReal.ofReal ‖jetFlowLocalEncode ((K a).localReadout t)‖) ≤
              ENNReal.ofReal (C * η * x) ∧
            (∑' a, wickJoinedNormAt (D.rem (j + 2) (K a)) κ b t) ≤
              ENNReal.ofReal (C * η * x) := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, htrim⟩ := D.markedFamilies_readout_and_taylorRem_of_pretrim hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hκcap
  have hCs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let L := 250 * (4 * jetKernelOneStepSelfConstant)
  have hL : 0 < L := by positivity
  refine ⟨max 1 C * L, by positivity, ?_⟩
  intro j H R hvalid dg c₁ cΓ b η hb hη G s t S T ζ τ hζ hreserve U x hx hU K
  obtain ⟨S', hS'⟩ := plainGram_exists_with_displacement S
  obtain ⟨T', hT'⟩ := plainGram_exists_with_displacement T
  have hfin i : wickJoinedNormAt (U.term i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  have hpre := wickFreshSelf_pretrim_sum_of_shell D.shell (j + 1) hκ.le (zero_lt_one.trans_le hb)
    S' T' hS' hT' (by norm_num) hη U.term ζ hζ hreserve hfin
  have hτ : τ ≤ 1 := by
    linarith [show 0 ≤ 1 / Real.sqrt (2 * ‖ζ‖) by positivity]
  have hmass : (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal (L * η * x) := by
    refine hpre.trans ((mul_le_mul_right hU _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hE : 250 * η * (4 * jetKernelOneStepSelfConstant * τ ^ 2) * x = (L * η * x) * τ ^ 2 := by
      unfold L
      ring
    change 250 * η * (4 * jetKernelOneStepSelfConstant * τ ^ 2) * x ≤ L * η * x
    rw [hE]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by dsimp only [τ]; positivity) hτ)
  obtain ⟨hRaw, hRead, hRem⟩ := htrim b hb (j + 1) hvalid K _ hmass
  have ha : L * η * x ≤ max 1 C * L * η * x := by
    rw [mul_assoc (max 1 C) L, mul_assoc (max 1 C)]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hB : C * (L * η * x) ≤ max 1 C * L * η * x := by
    rw [mul_assoc (max 1 C) L, mul_assoc (max 1 C)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ⟨hRaw.trans (ENNReal.ofReal_le_ofReal ha), hRead.trans (ENNReal.ofReal_le_ofReal hB),
    hRem.trans (ENNReal.ofReal_le_ofReal hB)⟩

end TiltedIsing.Impl.RG.Packet3
