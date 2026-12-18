-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionCut
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionCut
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryBirthFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryBirthFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Signed and normed projection births on the mixed trees -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The marks of the changed projection are indexed by the actual fast
addresses of the common raw contraction and outgoing normalization. -/
@[expose] noncomputable def printedFixedRatioFoldedProjectionCut_seed
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line j : ℕ) :
    Σ I : Type, I → JetKernel chartCellFermi :=
  let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let U := S.input ζ j
  let O := U.contract (S.pair (j + 1))
  ⟨PrintedFastIx U.Ix, fun i =>
    -foldedReceivingMark D carry (j + 2) ((O.term (.inr i)).normalize (ζ (j + 2)))⟩

/-- At first reception the signed projection mark is the change of the
two actual inherited families. The unchanged all-slow occurrences
have empty fibres. -/
theorem printedFixedRatioFoldedProjectionCut_seedFibre (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line j : ℕ) :
    let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
    let T := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 3)
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let M := printedFixedRatioFoldedProjectionCut_seed D a w z carry fresh line j
    Nonempty (PrintedFixedRatioSignedFibre (S.inherit ζ (j + 1)).term
      ((T.inherit ζ (j + 1)).term ∘ Equiv.cast (S.inherit_index_eq T rfl ζ (j + 1))) M.2) := by
  intro S T ζ M
  let R := S.inherit ζ j
  let U := S.input ζ j
  let B := S.fresh (j + 1)
  let g := S.pair (j + 1)
  let O := U.contract g
  let raw (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize (ζ (j + 2))
  let K : R.Ix ⊕ PrintedFastIx U.Ix → JetKernel chartCellFermi :=
    Sum.elim (fun i => (R.term i).normalize (ζ (j + 2))) (fun i => S.prepare (j + 2) (raw i))
  let I : R.Ix ⊕ PrintedFastIx U.Ix → Bool :=
    Sum.elim R.initialR (fun i => O.initialR (.inr i))
  let N (i : PrintedFastIx U.Ix) := -foldedReceivingMark D carry (j + 2) (raw i)
  let F (i : R.Ix ⊕ PrintedFastIx U.Ix) :=
    K i + Sum.elim (fun _ => (0 : JetKernel chartCellFermi)) N i
  obtain ⟨hR, _, hPrep⟩ := printedFixedRatioFoldedProjectionCut_birth D a w z carry fresh line j
  have hS : S.inherit ζ (j + 1) = ⟨_, K, I⟩ := rfl
  let next (R : KernelRoots chartCellFermi)
      (prep : JetKernel chartCellFermi → JetKernel chartCellFermi) : KernelRoots chartCellFermi :=
    let X := (R.insert B).contract g
    ⟨R.Ix ⊕ PrintedFastIx (Unit ⊕ R.Ix),
      Sum.elim (fun i => (R.term i).normalize (ζ (j + 2)))
        (fun i => prep ((X.term (.inr i)).normalize (ζ (j + 2)))),
      Sum.elim R.initialR (fun i => X.initialR (.inr i))⟩
  have hT : T.inherit ζ (j + 1) = ⟨_, F, I⟩ := by
    change next (T.inherit ζ j) (T.prepare (j + 2)) = _
    rw [← hR]
    refine congrArg (fun f => (⟨R.Ix ⊕ PrintedFastIx U.Ix, f, I⟩ : KernelRoots chartCellFermi)) ?_
    funext i
    rcases i with i | i
    · change (R.term i).normalize (ζ (j + 2)) = (R.term i).normalize (ζ (j + 2)) + 0
      rw [add_zero]
    · exact hPrep (raw i)
  exact carry_signed_birth_transport K F N I (S.inherit ζ (j + 1)) (T.inherit ζ (j + 1))
    hS hT (S.inherit_index_eq T rfl ζ (j + 1)) rfl

/-- The receiving mark is irrelevant and has at most four legs. Its
joined mass keeps the squared radius of the projection and the single
radius of the inherited carry. -/
theorem printedFixedRatioFoldedProjectionCut_birthMass (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (carry : Bool) (fresh line j : ℕ),
          let M := printedFixedRatioFoldedProjectionCut_seed D a w z carry fresh line j
          let l := j + 2
          (∀ i, (M.2 i).IsIrrelevant) ∧
          (∀ i n, 4 < n → ∀ a x, (M.2 i).value n a x = 0) ∧
          (∑' i, wickJoinedNormAt (M.2 i) κ b (infraredScale D l)) ≤
            ENNReal.ofReal (A * η * foldedReceivingRadius carry l) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioFoldedProjectionCut_joinedMass D
  obtain ⟨q, hq, HQ⟩ := foldedReceivingMark_joinedNormAt_le D
  refine ⟨min p q, lt_min hp hq, ?_⟩
  intro κ hκ hk
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ (hk.trans (min_le_left _ _))
  obtain ⟨bG, hbG, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  obtain ⟨B, hB, HQ⟩ := HQ κ hκ (hk.trans (min_le_right _ _))
  refine ⟨max bP bG, hbP.trans (le_max_left _ _), ?_⟩
  intro b hb
  have hb' := hbP.trans ((le_max_left bP bG).trans hb)
  have hbPos : 0 < b := zero_lt_one.trans_le hb'
  obtain ⟨A, r, hA, hr, HP⟩ := HP b ((le_max_left _ _).trans hb)
  let lam := c₁ / cΓ
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hlam : 0 < lam := div_pos h₁ hΓ
  let C := 1 + lam * A
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨B * (L + 2) * A, min r C⁻¹, by positivity, lt_min hr (inv_pos.mpr hC), ?_⟩
  intro η hη hε a w z ha hw hz carry fresh line j M l
  let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line (j + 2)
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let U := S.input ζ j
  let g := S.pair (j + 1)
  let ν := ζ (j + 2)
  let K (i : PrintedFastIx U.Ix) := ((U.contract g).term (.inr i)).normalize ν
  let s := infraredScale D (j + 1)
  let t := infraredScale D l
  let r := foldedReceivingRadius carry l
  have hr := foldedReceivingRadius_nonneg carry l
  have hν : ‖ν - 1‖ ≤ 1 / 96 := by
    simpa only [ν, ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz (j + 2)
  have hν0 : ν ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hν
    norm_num at hν
  have hRes : 1 / Real.sqrt (2 * ‖ν‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have H := jetSharp_normalization_reserve ν hν
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at H
    have h := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      ((le_max_right bP bG).trans hb)
    linarith only [H, (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  have hSmall : lam * (A * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hC.le
    rw [mul_inv_cancel₀ hC.ne'] at h
    dsimp only [C] at h
    nlinarith only [h, hη]
  obtain ⟨_, hMass, ⟨G⟩⟩ := HP η hη (hε.trans (min_le_left _ _)) a w z ha hw hz carry fresh line (j + 2) j
  have hFast := joinedContract_pretrimMass U g G hκ.le hbPos ν hν0 hν hRes
    (mul_nonneg hA.le hη) hMass hSmall
  let f (i : PrintedFastIx U.Ix) := (wickJoinedReweight (K i) κ s).pretrimNorm κ b s
  have hF : (∑' i, f i) ≤ ENNReal.ofReal ((L + 2) * (A * η)) := by
    refine hFast.trans (ENNReal.ofReal_le_ofReal ?_)
    change L * (A * η) + 2 * lam * (A * η) ^ 2 ≤ (L + 2) * (A * η)
    nlinarith only [mul_le_mul_of_nonneg_right hSmall (show 0 ≤ 2 * (A * η) by positivity)]
  have hFinite (i : PrintedFastIx U.Ix) : f i < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hF.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨fun i => negativeFoldedReceivingMark_irrelevant D carry l (K i), ?_, ?_⟩
  · intro i n hn a x
    change (-1 : ℂ) * (foldedReceivingMark D carry l (K i)).value n a x = _
    rw [(HQ b hb' (j + 1) (by omega) carry (K i) (hFinite i)).1 n hn a x, mul_zero]
  · refine (ENNReal.tsum_le_tsum (g := fun i => ENNReal.ofReal (B * r) * f i) (fun i => ?_)).trans ?_
    · change wickJoinedNormAt ((foldedReceivingMark D carry l (K i)).smul (-1)) κ b t ≤ _
      rw [wickJoinedNormAt_neg]
      exact (HQ b hb' (j + 1) (by omega) carry (K i) (hFinite i)).2
    · rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right hF _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B * r)]
      congr 1
      ring

end TiltedIsing.Impl.Reference.GMT17Printed
