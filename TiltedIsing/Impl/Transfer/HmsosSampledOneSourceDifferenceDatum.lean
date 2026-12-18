-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceRows
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Differentiating a signed Wick datum with one anchored increment -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical InnerProductSpace

/-- The tree majorant for the jet-rescaled covariance uses the same
Gram radius as the anchored spatial sum (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledPairing_cumulant_le_WickMajorant
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (ha : ∀ i, Even (a.words i).length)
    (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
    let C := jetKernelOneStepCovariance (sourceRGRescaledPairing g s).value z
    ‖renormalizedVertexCumulant a C‖ ≤ jetKernelOneStepWickMajorant a C
      (Real.sqrt (cΓ * s)) := by
  let := G.normedGroup
  let := G.innerSpace
  let g' := sourceRGRescaledPairing g s
  let A := jetKernelOneStepRescaledVector s (fun l : JetLeg × (ℤ × ℤ) => l.1.2.order) G.left
  let B := jetKernelOneStepRescaledVector s (fun l : JetLeg × (ℤ × ℤ) => l.1.2.order) G.right
  let R := Real.sqrt (cΓ * s)
  have hGr := jetKernelOneStep_concrete_gram s cΓ G.scale_pos g.value G.left G.right
    G.gram G.left_bound G.right_bound
  exact jetKernelOneStep_cumulant_le_majorant a ha _
    (fun i => A (z (Fin.castAdd q i))) (fun i => B (z (Fin.natAdd q i)))
    R (Real.sqrt_nonneg _) (fun _ _ => hGr.1 _ _) (fun _ => hGr.2.1 _) (fun _ => hGr.2.2 _)

set_option backward.isDefEq.respectTransparency false in
/-- A finite Wick product differentiated at zero retains exactly one
marked derivative. The absolute difference and every derivative term
are dominated by the same positive internal rows, using the common disc
envelope on the other slots (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
noncomputable def sourceRGWickInternalDifferenceMass_of_endpointBounds
    {L X : Type*} {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ) (Γ : ℝ)
    (V : ℂ → (i : Fin r) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (U A B : (i : Fin r) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    {R : ℝ} (hR : 0 < R)
    (hV : ∀ i α x t, t ∈ Metric.ball (0 : ℂ) R → ‖V t i α x‖ ≤ ‖B i α x‖)
    (hΔ : ∀ i α x t, t ∈ Metric.ball (0 : ℂ) R →
      ‖V t i α x - V 0 i α x‖ ≤ ‖A i α x‖ * ‖t‖)
    (hU : ∀ i α x, ‖U i α x‖ ≤ ‖A i α x‖)
    (hderiv : ∀ i α x, HasDerivAt (fun t => V t i α x) (U i α x) 0)
    (hwick : ∀ z : Fin (q + q) → L × X,
      ‖renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)‖ ≤
        jetKernelOneStepWickMajorant a (jetKernelOneStepCovariance g z) Γ)
    (α : Fin n → L) (x : Fin n → X) :
    let Z := Fin (q + q) → L × X
    let P (K : (i : Fin r) → (Fin (a.words i).length → L) →
        (Fin (a.words i).length → X) → ℂ) (z : Z) :=
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
    let M (i : Fin r) :=
      jetKernelOneStepKernelMajorant a g (Function.update B i (A i)) Γ α x
    (∀ i, Summable (M i)) →
    Summable (fun z => ‖P (V 0) z‖) →
    {E : HmsosSampledSourceDifferenceMass R (fun z t => P (V t) z)
      (fun z => ∑ i, P (Function.update (V 0) i (U i)) z) //
      (∀ z, E.mass z = ∑ i, M i z) ∧
      ∀ i, Summable (fun z => P (Function.update (V 0) i (U i)) z)} := by
  intro Z P M hM hbase
  let W (z : Z) := jetKernelOneStepWickMajorant a (jetKernelOneStepCovariance g z) Γ
  let y (z : Z) := jetKernelOneStepOccurrences z α x
  let l (z : Z) (i : Fin r) := fun j : Fin (a.words i).length => (y z ((a.words i).get j)).1
  let v (z : Z) (i : Fin r) := fun j : Fin (a.words i).length => (y z ((a.words i).get j)).2
  have h₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR
  have hprod (z : Z) (i : Fin r)
      (K : (j : Fin r) → (Fin (a.words j).length → L) →
        (Fin (a.words j).length → X) → ℂ)
      (D : (j : Fin r) → (Fin (a.words j).length → L) →
        (Fin (a.words j).length → X) → ℂ) :
      jetKernelOneStepInputProduct a (Function.update K i (D i)) (y z) =
        D i (l z i) (v z i) * ∏ j ∈ Finset.univ.erase i, K j (l z j) (v z j) := by
    rw [jetKernelOneStepInputProduct, ← Finset.mul_prod_erase Finset.univ
      (fun j => Function.update K i (D i) j (l z j) (v z j)) (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hM' (z : Z) (i : Fin r) :
      M i z = (‖A i (l z i) (v z i)‖ *
        ∏ j ∈ Finset.univ.erase i, ‖B j (l z j) (v z j)‖) * W z := by
    change ‖jetKernelOneStepInputProduct a (Function.update B i (A i)) (y z)‖ * W z = _
    rw [hprod, norm_mul, norm_prod]
  have hW (z : Z) : 0 ≤ W z := (norm_nonneg _).trans (hwick z)
  have hM₀ (z : Z) (i : Fin r) : 0 ≤ M i z := by
    rw [hM']
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (hW z)
  have hMark (i : Fin r) : Summable (fun z => P (Function.update (V 0) i (U i)) z) := by
    apply Summable.of_norm
    refine (hM i).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    dsimp only [P]
    rw [norm_mul, hprod, norm_mul, norm_prod, hM']
    refine mul_le_mul ?_ (hwick z) (norm_nonneg _) (by positivity)
    apply mul_le_mul (hU _ _ _) _ (by positivity) (norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hV j _ _ 0 h₀)
  refine ⟨⟨fun z => ∑ i, M i z, fun z => Finset.sum_nonneg (fun i _ => hM₀ z i),
    summable_sum (fun i _ => hM i), hbase, ?_, ?_⟩, fun _ => rfl, hMark⟩
  · intro z t ht
    let c := renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
    let S : Finset (Fin r) := Finset.univ
    let m i := ‖A i (l z i) (v z i)‖ *
      ∏ j ∈ S.erase i, ‖B j (l z j) (v z j)‖
    change ‖(∏ i ∈ S, V t i (l z i) (v z i)) * c -
      (∏ i ∈ S, V 0 i (l z i) (v z i)) * c‖ ≤ _
    rw [← sub_mul, norm_mul]
    have hb := sourceRGRawWickProduct_difference_norm_le S
      (fun i => V t i (l z i) (v z i)) (fun i => V 0 i (l z i) (v z i))
      (fun i => ‖A i (l z i) (v z i)‖) (fun i => ‖B i (l z i) (v z i)‖)
      (norm_nonneg t) (fun i => hV i _ _ t ht) (fun i => hV i _ _ 0 h₀)
      (fun _ => norm_nonneg _) (fun i => hΔ i _ _ t ht)
    have hsum : (∑ i, M i z) = (∑ i ∈ S, m i) * W z := by
      simp only [Finset.sum_mul, hM', m, S]
    rw [hsum]
    have hm : 0 ≤ ∑ i ∈ S, m i := Finset.sum_nonneg fun i _ => by
      dsimp only [m]
      positivity
    exact (mul_le_mul hb (hwick z) (norm_nonneg _)
      (mul_nonneg hm (norm_nonneg _))).trans_eq (by ring)
  · intro z
    let c := renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
    have hd := (HasDerivAt.fun_finsetProd
      (u := Finset.univ) (fun i _ => hderiv i (l z i) (v z i))).mul_const c
    have he : (∑ i, (∏ j ∈ Finset.univ.erase i, V 0 j (l z j) (v z j)) • U i (l z i) (v z i)) * c =
        ∑ i, P (Function.update (V 0) i (U i)) z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [P]
      rw [hprod, smul_eq_mul, mul_comm (U i (l z i) (v z i))]
    rw [he] at hd
    exact hd

end TiltedIsing.Impl.RG
