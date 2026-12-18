-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthLinear
import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainBranchSum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelfSeed
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import Mathlib.Tactic

/-! # Restricted covariance births at arbitrary plain primitive pairings -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

theorem item4_joinedPretrim_smul {p} (K : JetKernel p) (z : ℂ) (κ b s : ℝ) :
    (wickJoinedReweight (K.smul z) κ s).pretrimNorm κ b s =
      ENNReal.ofReal ‖z‖ * (wickJoinedReweight K κ s).pretrimNorm κ b s := by
  have he : wickJoinedReweight (K.smul z) κ s = (wickJoinedReweight K κ s).smul z := by
    apply JetKernel.ext_value
    funext n a x
    simp only [wickJoinedReweight, JetKernel.smul]
    ring
  rw [he, JetKernel.pretrimNorm_eq_normAt_sqrt_two, JetKernel.smul_normAt,
    ← JetKernel.pretrimNorm_eq_normAt_sqrt_two]

/-- The actual unary marks retain one ordinary child, including on the
restriction where that child carries the ordinary initial tag. The
direction amplitude multiplies each occurrence exactly once. -/
theorem KernelRoots.item4_unaryCovariance_pretrimMass_of_joined [JetSamplingKernel]
    {p} (D : InfraredShellData) (j : ℕ) (R : KernelRoots p)
    {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D j) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D j) (η * c₁) (η * cΓ))
    (hη : 0 < η) (ζ z : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (hGram : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1)
    (x m : ℝ) :
    let s := infraredScale D j
    let F (i : R.Ix) := wickJoinedNormAt (R.term i) κ b s
    (∑' i, F i) ≤ ENNReal.ofReal x →
    (∑' i : {i : R.Ix // R.initialR i = true}, F i.val) ≤ ENNReal.ofReal m →
    let K := wickFreshSelfRoot g (rescalePairing dg z) s ζ R.term
    let W (i : FreshSelfMarkIndex R.Ix) := (wickJoinedReweight (K i) κ s).pretrimNorm κ b s
    let C := 1000 * jetKernelOneStepSelfConstant * (Real.sqrt ((5 / 4) * cΓ) / b) ^ 2
    (∑' i, W i) ≤ ENNReal.ofReal (C * (‖z‖ * η) * x) ∧
      (∑' i : {i : FreshSelfMarkIndex R.Ix // R.initialR i.2.1 = true}, W i.val) ≤
        ENNReal.ofReal (C * (‖z‖ * η) * m) := by
  intro s F hX hM K W C
  obtain ⟨S', hS⟩ := plainGram_exists_with_displacement S
  obtain ⟨T', hT⟩ := plainGram_exists_with_displacement T
  have hfin (i : R.Ix) : F i < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hX.trans_lt ENNReal.ofReal_lt_top)
  have hJ : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  let c := 250 * η * (4 * jetKernelOneStepSelfConstant * (Real.sqrt ((5 / 4) * cΓ) / b) ^ 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hscalar (a : ℝ) :
      ENNReal.ofReal ‖z‖ * (ENNReal.ofReal c * ENNReal.ofReal a) =
        ENNReal.ofReal (C * (‖z‖ * η) * a) := by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    dsimp only [c, C]
    ring
  have hSum {I : Type} (L : I → JetKernel p) (hL : ∀ i, wickJoinedNormAt (L i) κ b s < ⊤)
      (a : ℝ) (ha : (∑' i, wickJoinedNormAt (L i) κ b s) ≤ ENNReal.ofReal a) :
      (∑' i, (wickJoinedReweight (wickFreshSelfRoot g (rescalePairing dg z) s ζ L i) κ s).pretrimNorm κ b s)
        ≤ ENNReal.ofReal (C * (‖z‖ * η) * a) := by
    simp_rw [wickFreshSelfRoot_smul_direction, item4_joinedPretrim_smul]
    rw [ENNReal.tsum_mul_left]
    have h := wickFreshSelf_pretrim_sum_of_shell D j hκ hb S' T' hS hT (by norm_num) hη L ζ hz hGram hL
    exact (mul_le_mul_right ((h.trans (mul_le_mul_right ha _))) _).trans_eq (hscalar a)
  refine ⟨hSum R.term hfin x hX, ?_⟩
  let I := {i : R.Ix // R.initialR i = true}
  let e : FreshSelfMarkIndex I ≃ {i : FreshSelfMarkIndex R.Ix // R.initialR i.2.1 = true} :=
    ⟨fun i => ⟨⟨i.1, i.2.1.val, i.2.2⟩, i.2.1.property⟩,
      fun i => ⟨i.val.1, ⟨i.val.2.1, i.property⟩, i.val.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← e.tsum_eq (fun i : {i : FreshSelfMarkIndex R.Ix // R.initialR i.2.1 = true} => W i.val)]
  exact hSum (fun i : I => R.term i.val) (fun i => hfin i.val) m hM

/-- The plain branching marks retain two ordinary activities. With
the initial tag imposed, one of those activities is the tagged one.
Each ordered line and cofactor occurrence keeps its own address. -/
theorem KernelRoots.item4_plainBranchCovariance_pretrimMass_of_joined [JetSamplingKernel]
    {p} (D : InfraredShellData) (j : ℕ) (R : KernelRoots p)
    {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D j) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D j) (η * c₁) (η * cΓ))
    (hη : 0 < η) (ζ z : ℂ) (hζ : ζ ≠ 0)
    (hGram : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1)
    (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    let s := infraredScale D j
    let lam := 2 * (c₁ / cΓ)
    let F (i : R.Ix) := wickJoinedNormAt (R.term i) κ b s
    lam * x ≤ 1 → (∑' i, F i) ≤ ENNReal.ofReal x →
    (∑' i : {i : R.Ix // R.initialR i = true}, F i.val) ≤ ENNReal.ofReal m →
    let K (a : PlainBranchMarkIndex R.Ix) := wickMarkedRoot g (rescalePairing dg z) s ζ
      a.1.2.1.family a.1.2.1.mask (fun i => R.term (a.1.2.2 i)) a.2
    let W (i : PlainBranchMarkIndex R.Ix) := (wickJoinedReweight (K i) κ s).pretrimNorm κ b s
    let C := 500 * lam
    (∑' i, W i) ≤ ENNReal.ofReal (C * (‖z‖ * η) * x ^ 2) ∧
      (∑' i : {i : PlainBranchMarkIndex R.Ix // (R.contract g).initialR (.inr (.inr i.1)) = true},
        W i.val) ≤ ENNReal.ofReal (C * (‖z‖ * η) * x * m) := by
  intro s lam F hSmall hX hM K W C
  obtain ⟨hFull, hTag⟩ :=
    wickMarkedPlain_branchPretrim_sum_of_shell D j hκ hb S T hη R ζ hζ hGram x m hx hm hSmall hX hM
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → R.Ix)
  let K₀ (i : PlainBranchMarkIndex R.Ix) := wickMarkedRoot g dg s ζ
    i.1.2.1.family i.1.2.1.mask (fun l => R.term (i.1.2.2 l)) i.2
  let P (i : PlainBranchMarkIndex R.Ix) := (wickJoinedReweight (K₀ i) κ s).pretrimNorm κ b s
  have hW (i : PlainBranchMarkIndex R.Ix) : W i = ENNReal.ofReal ‖z‖ * P i := by
    dsimp only [W, P, K, K₀]
    rw [wickMarkedRoot_smul_direction, item4_joinedPretrim_smul]
  let E := {a : B // (R.contract g).initialR (.inr (.inr a)) = true}
  let e : ((a : E) × WickMarkedRootIndex a.val.2.1.family) ≃
      {i : PlainBranchMarkIndex R.Ix // (R.contract g).initialR (.inr (.inr i.1)) = true} :=
    ⟨fun a => ⟨⟨a.1.val, a.2⟩, a.1.property⟩, fun a => ⟨⟨a.val.1, a.property⟩, a.val.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  constructor
  · simp_rw [hW]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (c := ENNReal.ofReal (500 * η * lam * x ^ 2)) ?_ (ENNReal.ofReal ‖z‖)).trans_eq ?_
    · unfold PlainBranchMarkIndex
      rw [ENNReal.tsum_sigma']
      simp_rw [tsum_fintype (f := fun _ : WickMarkedRootIndex _ => _)]
      exact hFull
    · rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      dsimp only [C]
      ring
  · simp_rw [hW]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (c := ENNReal.ofReal (500 * η * lam * x * m)) ?_ (ENNReal.ofReal ‖z‖)).trans_eq ?_
    · rw [← e.tsum_eq (fun i => P i.val), ENNReal.tsum_sigma']
      simp_rw [tsum_fintype (f := fun _ : WickMarkedRootIndex _ => _)]
      exact hTag
    · rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      dsimp only [C]
      ring

end TiltedIsing.Impl.RG.Packet3
