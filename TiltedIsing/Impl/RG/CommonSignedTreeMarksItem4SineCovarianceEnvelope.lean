-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBirthReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BranchBirthAddress
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart

/-! # The positive sine branching envelope on the canonical pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The stronger degree weight and one shared displacement radius give
an envelope on the actual sine branching addresses. The covariance
amplitude multiplies the complete signed row. -/
theorem Item4Pencil.item4_positiveSineBirth_pretrimEnvelope_of_ordinaryReserve
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (hD : D.loc = .sine) (k : ℕ) (hk : k < J) (κ b B M r : ℝ)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hbB : b < B) (hM : 1 ≤ M)
    {c₁ cΓ radius ε η : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hr : 0 < radius)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hηP : 0 < P.relativeActivity (k + 1))
    (hBranch : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1) :
    let E := Item4EndpointCoordinates D.p Q J
    let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
    let u (y : E) := P.history + (a y).history
    let s := infraredScale D.shell (k + 1)
    let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
    let gOld (y : E) := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) ((a y).1.covariance (k + 1))
    let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
    let O (y : E) := D.item4AddressedOut (V y) (u y) (g y) k
    let L := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) * ε
    let C := (16 * 6 * Fintype.card JetLeg ^ 4 * 25 : ℝ) * L
    let G := ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * (b / B) ^ (n + 2)
    (∀ y ∈ ball (0 : E) r, ‖(u y (k + 1)).1‖ ≤ ε ∧ ‖(u y (k + 1)).2‖ ≤ ε ∧
      ‖(u y (k + 1)).2‖ ≤ 1 / 96) →
    (∀ y ∈ ball (0 : E) r, ∃ S : SineBranchShellControl (gOld y) κ s c₁ cΓ M, S.radius = radius) →
    ∀ T : SineBranchShellControl (P.covarianceDirection (k + 1)) κ s (η * c₁) (η * cΓ) M,
      T.radius = radius →
    ∀ w : Item4RootIx k → ℝ, Summable w → (∀ i, 0 ≤ w i) →
      (2 * (c₁ / cΓ)) * (3 * C + G * ∑' i, w i) ≤ 1 →
    (∀ y ∈ ball (0 : E) r, ∀ i, wickJoinedNormAt (D.rem (k + 1) ((O y).term i)) κ B s ≤ ENNReal.ofReal (w i)) →
    ∃ w : Item4SeedIx D.loc (k + 1) .branch → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
      ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
        (wickJoinedReweight ((P.seed x v (k + 1) .branch).term i) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i) := by
  intro E a u s V gOld g O L C G hH hG T hT w hw hw₀ hSmall hW
  have hb₀ := zero_lt_one.trans_le hb
  have hs := T.shell.scale_pos
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let H (y : E) : Hist (k + 1) := fun l => u y l.val
  let K (i : Item4RootIx k) (y : E) := D.rem (k + 1) ((O y).term i)
  let ζ (y : E) := 1 + KernelChart.z (H y)
  let ζmin : ℂ := (95 / 96 : ℝ)
  have hmin : ‖ζmin‖ = (95 / 96 : ℝ) := by rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hmin₀ : ζmin ≠ 0 := by apply norm_ne_zero_iff.mp; rw [hmin]; norm_num
  have hζ (y : E) (hy : y ∈ ball (0 : E) r) : ‖ζmin‖ ≤ ‖ζ y‖ := by
    rw [hmin]
    have he := norm_sub_norm_le (1 : ℂ) (ζ y)
    rw [norm_one, norm_sub_rev, show ζ y - 1 = (u y (k + 1)).2 by simp only [ζ, H, KernelChart.z, Fin.val_last, add_sub_cancel_left]] at he
    linarith only [he, (hH y hy).2.2]
  let e (i : Item4RootIx k) (n : ℕ) := (b / B) ^ (n + 2) * w i
  let m := 3 * C + G * ∑' i, w i
  have hm : 0 ≤ m := by
    have hq₀ : 0 ≤ b / B := div_nonneg hb₀.le (hb₀.trans hbB).le
    have hG₀ : 0 ≤ G := tsum_nonneg (fun n => by positivity)
    have hwSum : 0 ≤ ∑' i, w i := tsum_nonneg hw₀
    dsimp only [m, C]
    positivity
  obtain ⟨he, heS, hMass⟩ := item4_sineBirthDegreeProfile_sum_of_wide b B L hb₀ hbB hL w hw hw₀
  have hcst (y : E) (hy : y ∈ ball (0 : E) r) : M * D.oldUnitWeightedLocalCost b (u y (k + 1)).1 (u y (k + 1)).2 ≤ L := by
    let l := (u y (k + 1)).1
    have hl : ‖l‖ ≤ ε := (hH y hy).1
    have h := sineLocalCost_le D b hb l (u y (k + 1)).2 ε hε₁
      (fun w => (norm_le_pi_norm _ w).trans ((norm_fst_le l).trans hl))
      (fun w a => (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le l.2).trans ((norm_snd_le l).trans hl))))
      ((norm_snd_le l.2).trans ((norm_snd_le l).trans hl)) (hH y hy).2.1
    exact (mul_le_mul_of_nonneg_left h (zero_le_one.trans hM)).trans_eq (by dsimp only [L]; ring)
  letI sampling : JetSamplingKernel := D.sampler
  obtain ⟨w', hw'₀, hw', hW'⟩ := D.item4_positiveSineBirth_pretrimEnvelope_of_degreeEnvelope
    (ball (0 : E) r) H K (fun y => (O y).initialR) gOld (fun _ => P.covarianceDirection (k + 1))
    κ b c₁ cΓ radius M L η hκ hb₀ hc₁ hcΓ hr hM hL hη ζmin hmin₀
    (by rw [hmin]; exact hBranch) (hT ▸ T.radius_le) hcst hζ
    (fun y hy => by obtain ⟨S, hS⟩ := hG y hy; exact ⟨S.shell, hS ▸ S.displacement⟩)
    (fun _ _ => ⟨T.shell, hT ▸ T.displacement⟩)
    (fun y hy l n a b => by obtain ⟨S, hS⟩ := hG y hy; exact hS ▸ S.lines l n a b)
    (fun _ _ l n a b => hT ▸ T.lines l n a b) e he heS m hm hSmall hMass.le
    (fun y hy i n => item4_joinedDegreeMass_le_geometric_of_wide (K i y) κ b B s (w i) hb₀.le (hb₀.trans hbB)
      hs.le (hW y hy i) n)
  let f := item4SineBranchBirthEquiv D k hD
  let d := (P.relativeActivity (k + 1))⁻¹
  have hd : 0 < d := inv_pos.mpr hηP
  refine ⟨fun i => d * w' (f i), (f.summable_iff.mpr hw').mul_left d,
    fun i => mul_nonneg hd.le (hw'₀ (f i)), ?_⟩
  intro x hx v hv i
  have hxζ : ζ x ≠ 0 := norm_ne_zero_iff.mp ((norm_pos_iff.mpr hmin₀).trans_le (hζ x hx)).ne'
  have hi := P.item4_sineBranchBirth_eq_smul_of_oldUnits hD x v k (f i) hxζ
  change (P.seed x v (k + 1) .branch).term (f.symm (f i)) = _ at hi
  rw [f.symm_apply_apply i] at hi
  have hdir : ‖(a v).1.covariance (k + 1)‖ ≤ d := by
    rw [PrimitivePencilCoordinates.covariance, dif_pos (show k + 1 < J + 1 by omega)]
    change ‖v.2.1 ⟨k + 1, by omega⟩ / (P.relativeActivity (k + 1) : ℂ)‖ ≤ d
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hηP.le]
    exact (div_le_div_of_nonneg_right ((norm_le_pi_norm _ _).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv))) hηP.le).trans_eq (one_div _)
  rw [hi]
  let j := f i
  let Z := wickMarkedRoot (gOld x) (P.covarianceDirection (k + 1)) s (ζ x)
    j.1.2.1.family j.1.2.1.mask
    (fun l => D.sineInputComponent (H x) ⟨Item4RootIx k, fun i => K i x, (O x).initialR⟩
      (j.1.2.2 l) (j.2.1 l)) j.2.2
  let γ := (a v).1.covariance (k + 1)
  change (wickJoinedReweight (Z.smul γ) κ s).pretrimNorm κ b s ≤ _
  have hew : wickJoinedReweight (Z.smul γ) κ s = (wickJoinedReweight Z κ s).smul γ := by
    apply JetKernel.ext_value
    funext n l z
    simp only [wickJoinedReweight, JetKernel.smul]
    ring
  rw [hew, JetKernel.pretrimNorm_eq_normAt_sqrt_two, JetKernel.smul_normAt,
    ← JetKernel.pretrimNorm_eq_normAt_sqrt_two, ENNReal.ofReal_mul hd.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdir) (hW' x hx j)

end TiltedIsing.Impl.RG.Packet3
