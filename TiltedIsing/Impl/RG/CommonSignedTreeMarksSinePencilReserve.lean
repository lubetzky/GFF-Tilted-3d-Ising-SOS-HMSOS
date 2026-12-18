-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSharedShell
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl

import Mathlib.Tactic

/-! # The complex sine pencil on one displacement reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped InnerProductSpace BigOperators

private theorem norm_scaledPair_sub_le
    {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (a a' : A) (b b' : B) (c : ℂ) (w : ℝ) (hw : 0 ≤ w)
    (ha : ‖a - a'‖ ≤ w * ‖a'‖) (hb : ‖b - b'‖ ≤ w * ‖b'‖) :
    ‖WithLp.toLp 2 (a, c • b) - WithLp.toLp 2 (a', c • b')‖ ≤
      w * ‖WithLp.toLp 2 (a', c • b')‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hw (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.sub_fst, WithLp.sub_snd]
  change ‖a - a'‖ ^ 2 + ‖c • b - c • b'‖ ^ 2 ≤ w ^ 2 * (‖a'‖ ^ 2 + ‖c • b'‖ ^ 2)
  rw [← smul_sub, norm_smul, norm_smul, mul_add, ← mul_pow, ← mul_pow]
  have h := mul_le_mul_of_nonneg_left hb (norm_nonneg c)
  rw [mul_left_comm] at h
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2)

private theorem sineWickCovariance_perturb
    {p : Fin 2 → ℝ × ℝ} (g dg : JetKernelOneStepPairingData p) (θ : ℂ)
    (a b : Option (Fin 2)) (l m : JetLeg × Pt) :
    sineWickCovariance (g.perturb dg θ).value a b l m =
      sineWickCovariance g.value a b l m + θ * sineWickCovariance dg.value a b l m := by
  unfold sineWickCovariance
  simp only [JetKernelOneStepPairingData.perturb, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- On the affine covariance disc, the same direct-sum Gram realization
controls both displaced vectors. Their radius stays fixed and the three
shifted line bounds have the same factor two as the ordinary shell bounds. -/
noncomputable def SineBranchShellControl.perturbWithSharedRadius
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p}
    {κ s c₁ cΓ M d : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ M)
    (T : SineBranchShellControl dg κ s (d * c₁) (d * cΓ) M)
    (hR : S.radius = T.radius) (hd : 0 < d) (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
    {P : SineBranchShellControl (g.perturb dg θ) κ s (2 * c₁) (2 * cΓ) M //
      P.radius = S.radius} := by
  let P := S.shell.perturb T.shell hd θ hθ
  refine ⟨⟨P, S.radius, S.radius_nonneg, S.radius_le, ?_, ?_⟩, rfl⟩
  · letI normS := S.shell.normedGroup
    letI innerS := S.shell.innerSpace
    letI normT := T.shell.normedGroup
    letI innerT := T.shell.innerSpace
    have hT := T.displacement
    rw [← hR] at hT
    refine ⟨?_, ?_⟩
    · intro l x y
      exact norm_scaledPair_sub_le (S.shell.left (l, x)) (S.shell.left (l, y))
        (T.shell.left (l, x)) (T.shell.left (l, y)) ((Real.sqrt d : ℂ)⁻¹)
        (S.radius * ‖jetShellSite x - jetShellSite y‖)
        (mul_nonneg S.radius_nonneg (norm_nonneg _)) (S.displacement.1 l x y) (hT.1 l x y)
    · intro l x y
      exact norm_scaledPair_sub_le (S.shell.right (l, x)) (S.shell.right (l, y))
        (T.shell.right (l, x)) (T.shell.right (l, y)) (θ * (Real.sqrt d : ℂ))
        (S.radius * ‖jetShellSite x - jetShellSite y‖)
        (mul_nonneg S.radius_nonneg (norm_nonneg _)) (S.displacement.2 l x y) (hT.2 l x y)
  · intro l m a b
    let w := jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s
    let f (x : Pt) := sineWickCovariance g.value a b (l, x) (m, 0)
    let df (x : Pt) := sineWickCovariance dg.value a b (l, x) (m, 0)
    let B := (c₁ / s) * (a.elim 1 (fun _ => S.radius) * s ^ l.2.order) *
      (b.elim 1 (fun _ => S.radius) * s ^ m.2.order)
    have hB : 0 ≤ B := by
      dsimp only [B]
      have hR' := S.radius_nonneg
      cases a <;> cases b <;> simp only [Option.elim_none, Option.elim_some] <;>
        positivity [S.shell.line_pos, S.shell.scale_pos]
    obtain ⟨hs, hS⟩ := S.lines l m a b
    obtain ⟨ht, hT⟩ := T.lines l m a b
    have hT' : (∑' x, ‖df x‖ * w x) ≤ d * B := by
      rw [← hR] at hT
      simpa only [B, mul_div_assoc, mul_assoc] using hT
    have h := jetPropagatorMark_weighted_sum_le_two f df w
      (fun x => by dsimp only [w, jetKernelOneStepLineWeight]; positivity)
      hs ht d B hd hB hS hT' θ hθ
    simp only [sineWickCovariance_perturb]
    simpa only [f, df, w, B, mul_div_assoc, mul_assoc] using h

end TiltedIsing.Impl.RG.Packet3
