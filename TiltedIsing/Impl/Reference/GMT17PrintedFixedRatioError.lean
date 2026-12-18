-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedComparisonRevised
public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGateRevised
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedPhasedComparison
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReadoutsTransport
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorRestartJets
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorDirac
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioNative
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import all TiltedIsing.Impl.RG.CoefficientRgSampledMatchedScalarContinuity
import Mathlib.Tactic

/-! # Positive-shell fixed-ratio errors in units -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

private theorem fixedRatioV2_prefixScalar_eq_readout (D : AdaptedInfraredCutoffData)
    (t z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    criticalComplexPrefixScalar D j (fun k => (t k.val : ℂ), fun k => (z k.val : ℂ)) =
      ((criticalCanonicalReferenceUnrescaled D t z j).localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0) := by
  rw [← prescribedScalar_eq_prefix D (fun k => (t k : ℂ)) (fun k => (z k : ℂ)) j,
    criticalCanonicalReferenceUnrescaled_eq_complex D t z hz j]
  rfl

private theorem fixedRatioV2_plaquette_bound (a u : ℝ) (hu : |u| ≤ 4)
    (h : bareCoordinate a = 4 * u) : |a| ≤ |u| / 4 := by
  have hv : 4 * u < 32 := by linarith [le_abs_self u]
  have hp := bareCoordinate_plaquetteParameter hv
  have he : a = plaquetteParameter (4 * u) := by
    apply Real.exp_injective
    unfold bareCoordinate at h hp
    linarith only [h, hp]
  rw [he]
  exact abs_plaquetteParameter_four_mul_le hu

/-- On every eligible resize, the actual printed jets and the canonical
Taylor jets at the same guarded incoming ratios differ by the scalar
and raw quartic bounds of Lemma 5.23 [`lem:reference-localization-comparison`]. The comparison uses `w = 4u`
and uses the physical `Δ * u` endpoints. This is the positive-shell
fixed-ratio input of `printedCausalPhysicalComparisonV2_of_fixedRatioError`. -/
theorem printedFixedRatioErrorV2_of_step_on_resizes
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) :
    ∃ S r g A Q : ℝ, 0 < S ∧ 0 < r ∧ 0 < g ∧ 0 < A ∧ 0 < Q ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let B := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ B.shell.dStar.val) (e : ℝ),
            0 < e → e ≤ r → ∀ (j : ℕ), 1 ≤ j → ∀ (u z : ℕ → ℝ) (a : ℝ),
              bareCoordinate a = 4 * u 0 → (∀ k ≤ j, |u k| ≤ e) → z 0 = 0 → (∀ k ≤ j, |z k| < g) →
              ∀ (V : Action (j + 1)) (ell out : ℝ),
                Functional.Step a j (fun k => (4 * u k.val, z k.val)) V → Jets (j + 1) V ell out →
                let D := criticalResizeCutoff B cut hcut
                let Δ := |D.A.toLinearEquiv.toLinearMap.det|
                let t : ℕ → ℝ := fun k => Δ * u k
                let q (k : Fin (j + 1)) := (t k.val : ℂ)
                let zN (k : Fin (j + 1)) := (z k.val : ℂ)
                ‖criticalComplexPrefixScalar D j (q, zN) - (out : ℂ)‖ ≤ A * e * memory (1 / 2) j 0 ∧
                ‖canonicalReferenceRawQuartic D t z j / (Δ : ℂ) - (ell : ℂ) / 4‖ ≤ Q * e^2 * memory (1 / 2) j 0 := by
  obtain ⟨S₁, r₁, hS₁, hr₁, H₁⟩ := printedFixedRatioFoldedZeroSeed_childTransportV2_on_resizes E support hsupport
  obtain ⟨S₂, r₂, hS₂, hr₂, H₂⟩ := printedFixedRatioTaylorZeroSeed_diracV2_on_resizes support hsupport
  obtain ⟨S₃, r₃, g₃, A₃, Q₃, hS₃, hr₃, hg₃, hA₃, hQ₃, H₃⟩ :=
    printedFixedRatioTaylorRestartJetsV2_on_resizes support hsupport
  obtain ⟨r₄, A₄, Q₄, hr₄, hA₄, hQ₄, H₄⟩ := printedFixedRatioFoldedPhased_jets_of_step_uniform E
  let r := min 1 (min r₁ (min r₂ (min r₃ (r₄ / 4))))
  let g := min g₃ (1 / 96)
  refine ⟨min S₁ (min S₂ S₃), r, g, A₃ + 4 * A₄, Q₃ + 16 * Q₄,
    lt_min hS₁ (lt_min hS₂ hS₃), lt_min zero_lt_one (lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (by positivity)))),
    lt_min hg₃ (by norm_num), by positivity, by positivity, ?_⟩
  intro W s b P hs i y B cut hcut e he her j hj u z a ha hu hz hguard V ell out hStep hJets D Δ t q zN
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  let m := memory (1 / 2) (d + 1) 0
  have hm : 0 ≤ m := by unfold m memory; positivity
  let u₀ := criticalExtendPrefix (fun k : Fin (d + 1 + 1) => u k.val)
  let z₀ := criticalExtendPrefix (fun k : Fin (d + 1 + 1) => z k.val)
  let t₀ (k : ℕ) := Δ * u₀ k
  have hpeq (k : ℕ) (hk : k ≤ d + 1) : u₀ k = u k ∧ z₀ k = z k := by
    simp only [u₀, z₀, criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk), and_self]
  have hU (k : ℕ) : |u₀ k| ≤ e := by
    by_cases hk : k ≤ d + 1
    · rw [(hpeq k hk).1]; exact hu k hk
    · simpa only [u₀, criticalExtendPrefix, dite_eq_right (show ¬ k < d + 1 + 1 by omega), abs_zero] using he.le
  have hZ (k : ℕ) : |z₀ k| ≤ g := by
    by_cases hk : k ≤ d + 1
    · rw [(hpeq k hk).2]; exact (hguard k hk).le
    · simp only [z₀, criticalExtendPrefix, dite_eq_right (show ¬ k < d + 1 + 1 by omega), abs_zero]
      dsimp only [g]
      exact le_min hg₃.le (by norm_num)
  have hZ96 (k : ℕ) : |z₀ k| ≤ 1 / 96 := (hZ k).trans (min_le_right _ _)
  have hZ0 : z₀ 0 = 0 := ((hpeq 0 (by omega)).2).trans hz
  have hsa : |a| ≤ 4 * e := by
    have h1 := her.trans (min_le_left (1 : ℝ) _)
    have hb0 := hu 0 (by omega)
    have h := fixedRatioV2_plaquette_bound a (u 0) (hb0.trans (h1.trans (by norm_num))) ha
    linarith only [h, hb0, he]
  have hw (k : ℕ) : |4 * u₀ k| ≤ 4 * e := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (hU k) (by norm_num)
  have her' := her.trans (min_le_right (1 : ℝ) _)
  have her₂ := her'.trans (min_le_right r₁ _)
  have her₃ := her₂.trans (min_le_right r₂ _)
  have h4 : 4 * e ≤ r₄ := by linarith only [her₃.trans (min_le_right r₃ _)]
  have hStep0 : Functional.Step a (d + 1) (fun k => (4 * u₀ k.val, z₀ k.val)) V := by
    convert hStep using 1
    funext k
    rw [(hpeq k.val (by have := k.isLt; omega)).1, (hpeq k.val (by have := k.isLt; omega)).2]
  have C₁ := H₁ W s b P (hs.trans (min_le_left _ _)) i y cut hcut u₀ z₀ e he.le
    (her'.trans (min_le_left _ _)) hZ0 hU hZ96 d
  obtain ⟨hZero, c, hDirac⟩ := H₂ W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) i y cut hcut
    u₀ z₀ hZ0 (fun k => (hU k).trans (her₂.trans (min_le_left _ _))) hZ96 d
  have C₃ := H₃ W s b P (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) i y cut hcut u₀ z₀ e d
    he.le (her₃.trans (min_le_left _ _)) hZ0 (fun k _ => hU k) (fun k _ => (hZ k).trans (min_le_left _ _))
  have C₄ := H₄ E a (fun k => 4 * u₀ k) z₀ (4 * e) d (by positivity) h4 hsa
    (by rw [(hpeq 0 (by omega)).1]; exact ha.symm) hZ0 hw hZ96 V ell out hStep0 hJets
  let T := printedFixedRatioFoldedProjectionCut E 0 (fun k => 4 * u₀ k) z₀ false 1 (d + 2) (d + 2)
  let ζ (k : ℕ) : ℂ := 1 + (z₀ k : ℂ)
  let σ := infraredScale D.shell (d + 2)
  let R := (printedFixedRatioTaylorZeroSeedV2 D u₀ z₀ d).localReadout σ
  let F := T.rawReadout E ζ d
  let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
  let U := (criticalCanonicalReferenceUnrescaled D t₀ z₀ (d + 1)).localReadout σ
  have hSame : (F.slope 0 0 + F.slope 0 1) / (2 * Complex.I) = R.slope 0 0 / L ∧
      F.quartic / 2 = R.quartic / (Δ : ℂ) :=
    C₁.rawReadouts_of_diracGerm (infraredScale E (d + 2)) σ c hZero hDirac
  change ‖(F.slope 0 0 + F.slope 0 1) / (2 * Complex.I) - (out : ℂ)‖ ≤ A₄ * (4 * e) * m ∧
    ‖F.quartic / 2 - (ell : ℂ) / 4‖ ≤ Q₄ * (4 * e)^2 * m at C₄
  rw [hSame.1, hSame.2] at C₄
  have hC₃ : ‖U.slope 0 0 / L - R.slope 0 0 / L‖ ≤ A₃ * e ^ 2 * m ∧
      ‖U.quartic / (Δ : ℂ) - R.quartic / (Δ : ℂ)‖ ≤ Q₃ * e ^ 2 * m := by
    simpa only [U, R, L, m, σ, t₀, Nat.add_assoc, Nat.add_comm 1 d] using C₃
  have hq : (q, zN) = (fun k : Fin (d + 1 + 1) => (t₀ k.val : ℂ), fun k => (z₀ k.val : ℂ)) := by
    apply Prod.ext
    · funext k; exact congrArg (fun x : ℝ => ((Δ * x : ℝ) : ℂ)) (hpeq k.val (by have := k.isLt; omega)).1.symm
    · funext k; exact congrArg Complex.ofReal (hpeq k.val (by have := k.isLt; omega)).2.symm
  refine ⟨?_, ?_⟩
  · rw [hq, fixedRatioV2_prefixScalar_eq_readout D t₀ z₀ hZ0]
    change ‖U.slope 0 0 / L - (out : ℂ)‖ ≤ _
    have h1 : e ≤ 1 := her.trans (min_le_left _ _)
    have he₂ : e ^ 2 ≤ e := by nlinarith only [mul_le_mul_of_nonneg_left h1 he.le]
    have hScale : A₃ * e ^ 2 * m ≤ A₃ * e * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₂ hA₃.le) hm
    have hsum : A₃ * e ^ 2 * m + A₄ * (4 * e) * m ≤ (A₃ + 4 * A₄) * e * m := by
      calc
        _ ≤ A₃ * e * m + A₄ * (4 * e) * m := add_le_add hScale le_rfl
        _ = _ := by ring
    exact (norm_sub_le_norm_sub_add_norm_sub _ (R.slope 0 0 / L) _).trans
      ((add_le_add hC₃.1 C₄.1).trans hsum)
  · have hRaw : canonicalReferenceRawQuartic D t z (d + 1) = U.quartic := by
      unfold canonicalReferenceRawQuartic U
      rw [criticalCanonicalReferenceUnrescaled_congr_prefix D (d + 1) (l' := t₀) (z' := z₀)
        (fun k hk => congrArg (Δ * ·) (hpeq k hk).1.symm) (fun k hk => (hpeq k hk).2.symm)]
    rw [hRaw]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (R.quartic / (Δ : ℂ)) _).trans
      ((add_le_add hC₃.2 C₄.2).trans_eq (by ring))

end TiltedIsing.Impl.Reference.GMT17Printed
