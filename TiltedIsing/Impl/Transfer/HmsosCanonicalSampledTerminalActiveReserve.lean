-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalMarkedReadout
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import all TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import all TiltedIsing.Impl.RG.TorusFirstStepBerezinFubini
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import Mathlib.Tactic

/-! # Transport of the incoming marked bound to the actual terminal moment -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped FirstSourceGaussianBanach

/-- An ordered active-field representation of a positive-source increment.
The word lengths run over the nonzero even degrees of the active algebra.
Each kernel mass sums every fermion position at fixed source amplitude
and includes the scaled derivative fields (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def HmsosSampledTerminalFixedSourceRows
    (T : RGTorusShape) (s C L : ℝ) {d : ℕ} (U : Algebra d) : Prop :=
  ∃ (I : Fin d → Type) (_ : ∀ k, Fintype (I k))
    (K : ∀ k, I k → ℂ) (v : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace d),
    (∀ k i j, (∑ a, ‖v k i j a‖) ≤ L *
      Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)) ∧
    (∀ k, (∑ i, ‖K k i‖) ≤ C * s ^ (1 / 2 - (k.val + 1 : ℝ))) ∧
    U = ∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (v k i)

/-- Undo the fixed-source engineering weights in the stopped mixed
mass. A half-power bound on the full dimensionless mass yields
`s^(1/2-f/2)` at each retained degree `f`, with the finite degree cost
bounded by the active-mode cap rather than the torus size
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledTerminal_degreeMass_of_engineeringSum
    (b : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d : ℕ}, d ≤ b → ∀ {s C : ℝ}, 0 < s → 0 ≤ C →
      ∀ (L : Fin d → ℝ), (∀ k, 0 ≤ L k) →
        (∑ k, (ρ ^ (2 * (k.val + 1)) * (Real.sqrt s) ^ (2 * (k.val + 1)) /
          ((2 * (k.val + 1)).factorial : ℝ)) * L k) ≤ C * Real.sqrt s →
        ∀ k, L k ≤ B * C * s ^ (1 / 2 - (k.val + 1 : ℝ)) := by
  let q (k : ℕ) := ((2 * (k + 1)).factorial : ℝ) / ρ ^ (2 * (k + 1))
  let B := ∑ k ∈ Finset.range b, q k
  have hq (k : ℕ) : 0 ≤ q k := by dsimp only [q]; positivity
  refine ⟨B, Finset.sum_nonneg (fun k _ => hq k), ?_⟩
  intro d hd s C hs hC L hL hsum k
  let m := k.val + 1
  have hk : (ρ ^ (2 * m) * (Real.sqrt s) ^ (2 * m) / ((2 * m).factorial : ℝ)) * L k ≤
      C * Real.sqrt s := (Finset.single_le_sum
        (f := fun i : Fin d => (ρ ^ (2 * (i.val + 1)) * (Real.sqrt s) ^ (2 * (i.val + 1)) /
          ((2 * (i.val + 1)).factorial : ℝ)) * L i)
        (fun i _ => mul_nonneg (by positivity) (hL i)) (Finset.mem_univ k)).trans hsum
  rw [pow_mul (Real.sqrt s) 2 m, Real.sq_sqrt hs.le] at hk
  have hcoef : 0 < ρ ^ (2 * m) * s ^ m / ((2 * m).factorial : ℝ) := by positivity
  calc
    L k ≤ (C * Real.sqrt s) / (ρ ^ (2 * m) * s ^ m / ((2 * m).factorial : ℝ)) := by
      exact (le_div_iff₀ hcoef).mpr (by simpa only [mul_comm (L k)] using hk)
    _ = q k.val * C * s ^ (1 / 2 - (k.val + 1 : ℝ)) := by
      have hm : (k.val + 1 : ℝ) = (m : ℝ) := by simp [m]
      rw [Real.sqrt_eq_rpow, hm, Real.rpow_sub hs, Real.rpow_natCast]
      dsimp only [q, m]
      field_simp [hρ.ne', hs.ne']
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC) (by positivity)
      exact Finset.single_le_sum (fun i _ => hq i) (Finset.mem_range.mpr (k.isLt.trans_le hd))

set_option backward.isDefEq.respectTransparency false in
/-- Compress one signed incoming representation into both ordered
terminal charts. The coefficients and their fixed-source mass are the
same in both charts. The bound for the retained generators accounts for
the selected-field substitution by using `max 1 ‖t‖`, while the discarded
generators are only compressed (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledTerminal_fixedSourceRows_of_incomingWords
    {T : RGTorusShape} {d m n : ℕ} (M : HmsosCanonicalSampledTerminalMoments T d m)
    (e : Fin n ↪ Fin m) (A : RGTorusEdgeOrbit T → ℂ) (t : ℂ)
    (s C L₁ L₂ : ℝ) (I : Fin (n + 2) → Type) [∀ k, Fintype (I k)]
    (K : ∀ k, I k → ℂ) (v : ∀ k, I k → Fin (2 * (k.val + 1)) → GeneratorSpace d)
    (hK : ∀ k, (∑ i, ‖K k i‖) ≤ C * s ^ (1 / 2 - (k.val + 1 : ℝ)))
    (hwords : M.incoming A - M.incoming 0 =
      ∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (v k i)) :
    let r (i : Fin m) (a : Fin n) := if e a = i then (1 : ℂ) else 0
    let fast := (firstStepGaussianLinearGeneratorMap r r).comp M.integrated
    let Q := Real.sqrt ((T.scale : ℝ) / rgTorusVolume T)
    (∀ k i j, (∑ a, ‖fast (v k i j) a‖) ≤ L₁ * Q) →
    (∀ k i j, max 1 ‖t‖ * (∑ a, ‖M.retained (v k i j) a‖) ≤ L₂ * Q) →
    let split := ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
    ∃ X Xₜ : Algebra (n + 2),
      M.activeInteraction e A - M.activeInteraction e 0 = split X ∧
      (M.selectedUnits t).activeInteraction e A - (M.selectedUnits t).activeInteraction e 0 = split Xₜ ∧
      HmsosSampledTerminalFixedSourceRows T s C (L₁ + L₂) X ∧
      HmsosSampledTerminalFixedSourceRows T s C (L₁ + L₂) Xₜ := by
  intro r fast Q hfast hslow split
  let pack (u : ℂ) (z : GeneratorSpace d) : GeneratorSpace (n + 2) := fun a =>
    Sum.elim (fast z) (fun b => u * M.retained z b) (firstStepSplitGeneratorIndex n 2 a)
  let row (u : ℂ) := fun k i j => pack u (v k i j)
  let X (u : ℂ) : Algebra (n + 2) :=
    ∑ k, ∑ i, K k i • ExteriorAlgebra.ιMulti ℂ (2 * (k.val + 1)) (row u k i)
  have hsplit (u : ℂ) (z : GeneratorSpace d) :
      firstStepJointGeneratorSplit n 2 (pack u z) = (fast z, fun b => u * M.retained z b) := by
    apply Prod.ext <;> funext a <;>
      simp [firstStepJointGeneratorSplit, pack, firstStepFastGeneratorEmbedding,
        firstStepSlowGeneratorEmbedding]
  have hX (u : ℂ) (hu : ‖u‖ ≤ max 1 ‖t‖) :
      HmsosSampledTerminalFixedSourceRows T s C (L₁ + L₂) (X u) := by
    refine ⟨I, inferInstance, K, row u, ?_, hK, rfl⟩
    intro k i j
    let z := v k i j
    let N (b : Fin (2 * n) ⊕ Fin (2 * 2)) := ‖Sum.elim (fast z) (fun a => u * M.retained z a) b‖
    calc
      _ = ∑ b, N b := Equiv.sum_comp (firstStepSplitGeneratorIndex n 2) N
      _ = (∑ a, ‖fast z a‖) + ‖u‖ * ∑ a, ‖M.retained z a‖ := by
        rw [Fintype.sum_sum_type]
        simp only [N, Sum.elim_inl, Sum.elim_inr, norm_mul, Finset.mul_sum]
      _ ≤ L₁ * Q + L₂ * Q := add_le_add (hfast k i j)
        ((mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
          (hslow k i j))
      _ = _ := (add_mul _ _ _).symm
  have hmap (u : ℂ) :
      ExteriorAlgebra.map (fast.prod (u • M.retained)) (M.incoming A - M.incoming 0) = split (X u) := by
    rw [hwords]
    simp only [split, X, map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have he : (fast.prod (u • M.retained)) ∘ v k i = firstStepJointGeneratorSplit n 2 ∘ row u k i :=
      funext fun j => (hsplit u (v k i j)).symm
    rw [he]
  refine ⟨X 1, X t, ?_, ?_, hX 1 (by simp), hX t (le_max_right _ _)⟩
  · rw [← hmap, one_smul, map_sub]
    rfl
  · rw [← hmap, map_sub]
    rfl

/-- With the physical change of units `t² = N / Z`, a bound in the
incoming `sqrt(|Z|/volume)` field units gives the required bound in
both ordered charts. Here `Z` is the nonzero field normalization of
the sampled flow (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledTerminal_retainedGenerator_bound_of_fieldScale
    {N V L : ℝ} (hN : 0 ≤ N) (hV : 0 < V) (hL : 0 ≤ L)
    {Z t : ℂ} (hZ : Z ≠ 0) (hZN : ‖Z‖ ≤ N) (ht : t ^ 2 = (N : ℂ) / Z)
    (v : GeneratorSpace 2) (hv : (∑ a, ‖v a‖) ≤ L * Real.sqrt (‖Z‖ / V)) :
    max 1 ‖t‖ * (∑ a, ‖v a‖) ≤ L * Real.sqrt (N / V) := by
  have hnorm : ‖t‖ ^ 2 = N / ‖Z‖ := by
    simpa only [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hN] using congrArg norm ht
  have hscale : ‖t‖ * Real.sqrt (‖Z‖ / V) = Real.sqrt (N / V) := by
    calc
      _ = Real.sqrt (‖t‖ ^ 2 * (‖Z‖ / V)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ = _ := by
        rw [hnorm]
        congr 1
        field_simp [norm_ne_zero_iff.mpr hZ]
  rw [max_mul_of_nonneg _ _ (Finset.sum_nonneg fun a _ => norm_nonneg (v a)), one_mul]
  refine max_le (hv.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hZN hV.le)) hL)) ?_
  calc
    _ ≤ ‖t‖ * (L * Real.sqrt (‖Z‖ / V)) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = _ := by rw [mul_left_comm, hscale]

/-- The shared stop can ensure that the original field normalization
is at most the torus scale. The causal ratio cap gives `Z j ≤ 2^j`.
The lower stop floor then controls every earlier field normalization,
including the one used in the two terminal charts (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledTerminal_causalField_le_size_of_stop
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (N : ℝ) (hN : 0 ≤ N) (J : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ j, |R.z (j + 1)| ≤ 1 / 4) →
    D.shell.dStar.val ≤ N * infraredScale D.shell (J + 1) →
    ∀ j ≤ J + 1, 0 < R.Z j ∧ ‖(R.Z j : ℂ)‖ ≤ N := by
  intro R hratio hstop j hj
  have hZ (k : ℕ) : 0 < R.Z k ∧ R.Z k ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => rw [R.Z_zero, pow_zero]; norm_num
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hratio k)
      have hpos : 0 < 1 + R.z (k + 1) := by linarith only [hlo]
      rw [(R.step k).2, pow_succ]
      exact ⟨mul_pos ih.1 hpos,
        mul_le_mul ih.2 (by linarith only [hhi]) hpos.le (by positivity)⟩
  have hfloor := hstop.trans (mul_le_mul_of_nonneg_left (jetKernelOneStep_scale_antitone D.shell hj) hN)
  change D.shell.dStar.val ≤ N * (D.shell.dStar.val / (2 : ℝ) ^ j) at hfloor
  rw [← mul_div_assoc] at hfloor
  have hsize : (2 : ℝ) ^ j ≤ N := (mul_le_mul_iff_right₀ D.shell.dStar.property).mp (by
    simpa only [mul_comm D.shell.dStar.val] using (le_div_iff₀ (by positivity)).mp hfloor)
  refine ⟨(hZ j).1, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (hZ j).1.le]
  exact (hZ j).2.trans hsize

set_option backward.isDefEq.respectTransparency false in
/-- On the actual terminal moment, the finite set of active modes allows
one uniform operator bound for splitting the discarded and selected
generators. The incoming fixed-source mass in the two ordered charts
therefore bounds the actual compressed incoming increment by (B C sqrt{s}).
The vacuum bounds and one size inequality then preserve both small
analytic balls required by the terminal Taylor consumer. The constant
precedes the torus, twist and support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledTerminal_activeReservesAndIncrements_of_fixedSourceRows
    (b : ℕ) (H lo L : ℝ) (hlo : 0 < lo) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {T : RGTorusShape} {d m n : ℕ}
        (M : HmsosCanonicalSampledTerminalMoments T d m) (e : Fin n ↪ Fin m)
        (t : ℂ) (D : InfraredShellData) (C hi η₀ η : ℝ),
        n ≤ b → rgTorusShapeNorm T ≤ H → 0 ≤ C → 0 < η₀ → 0 < η →
        let s := infraredScale D (M.J + 1)
        let Mₜ := M.selectedUnits t
        let split := ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
        4 * (B * C) ^ 2 * hi ≤ (T.scale : ℝ) * (min η₀ η) ^ 2 →
        ‖M.activeInteraction e 0‖ ≤ η₀ / 2 → ‖Mₜ.activeInteraction e 0‖ ≤ η / 2 →
        ∀ A : RGTorusEdgeOrbit T → ℂ, ∀ X Xₜ : Algebra (n + 2),
          M.activeInteraction e A - M.activeInteraction e 0 = split X →
          Mₜ.activeInteraction e A - Mₜ.activeInteraction e 0 = split Xₜ →
          HmsosSampledTerminalFixedSourceRows T s C L X →
          HmsosSampledTerminalFixedSourceRows T s C L Xₜ →
          ‖M.activeInteraction e A‖ ≤ η₀ ∧ ‖Mₜ.activeInteraction e A‖ ≤ η ∧
          ‖Mₜ.activeInteraction e A - Mₜ.activeInteraction e 0‖ ≤ B * C * s ^ (1 / 2 : ℝ) ∧
          ‖M.activeInteraction e A - M.activeInteraction e 0‖ ≤ B * C * s ^ (1 / 2 : ℝ) := by
  obtain ⟨B₁, hB₁, hrows⟩ :=
    hmsosSampledTerminal_readout_le_of_fixedSourceRows (b + 2) H lo L hlo hL
  let F (n : ℕ) : Algebra (n + 2) →L[ℂ] GaussianExternalAlgebra n 2 :=
    (ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)).toLinearMap.toContinuousLinearMap
  let B₂ := ∑ n ∈ Finset.range (b + 1), ‖F n‖
  let B := B₂ * B₁
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg hB₂ hB₁
  refine ⟨B, hB, ?_⟩
  intro T d m n M e t D C hi η₀ η hn hshape hC hη₀ hη s Mₜ split hstop htop hsize
    hVac hVacₜ A X Xₜ hX hXₜ hrowsX hrowsXₜ
  have hF : ‖F n‖ ≤ B₂ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hrow (U : Algebra (n + 2)) (hU : HmsosSampledTerminalFixedSourceRows T s C L U) :
      ‖split U‖ ≤ B * C * s ^ (1 / 2 : ℝ) := by
    obtain ⟨I, FI, K, v, hv, hK, hsum⟩ := hU
    letI : ∀ k, Fintype (I k) := FI
    have hb : ‖U‖ ≤ B₁ * C * s ^ (1 / 2 : ℝ) := by
      rw [hsum]
      exact hrows T s C hshape hstop hC (n + 2) (Nat.add_le_add_right hn 2) I K v hv hK
    change ‖F n U‖ ≤ _
    exact ((F n).le_opNorm U).trans ((mul_le_mul hF hb (norm_nonneg _) hB₂).trans_eq (by
      dsimp only [B]
      ring))
  have hmark := hrow X hrowsX
  have hmarkₜ := hrow Xₜ hrowsXₜ
  rw [← hX] at hmark
  rw [← hXₜ] at hmarkₜ
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hs : 0 < s := pos_of_mul_pos_right (hlo.trans_le hstop) hN.le
  let u := B * C * s ^ (1 / 2 : ℝ)
  let a := min η₀ η
  have ha : 0 < a := lt_min hη₀ hη
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hSquare : (2 * u) ^ 2 ≤ a ^ 2 := by
    apply (mul_le_mul_iff_right₀ hN).mp
    calc
      (T.scale : ℝ) * (2 * u) ^ 2 = 4 * (B * C) ^ 2 * ((T.scale : ℝ) * s) := by
        dsimp only [u]
        rw [mul_pow, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs.le]
        ring
      _ ≤ 4 * (B * C) ^ 2 * hi := mul_le_mul_of_nonneg_left htop (by positivity)
      _ ≤ (T.scale : ℝ) * a ^ 2 := hsize
  have h2u : 2 * u ≤ a := by
    by_contra! hlt
    exact (not_lt_of_ge hSquare) (pow_lt_pow_left₀ hlt ha.le (by norm_num : (2 : ℕ) ≠ 0))
  have hu₀ : u ≤ η₀ / 2 := by linarith only [h2u, show a ≤ η₀ from min_le_left _ _]
  have huₜ : u ≤ η / 2 := by linarith only [h2u, show a ≤ η from min_le_right _ _]
  have hval {W V : GaussianExternalAlgebra n 2} {ε : ℝ}
      (hW : ‖W - V‖ ≤ u) (hV : ‖V‖ ≤ ε / 2) (huε : u ≤ ε / 2) : ‖W‖ ≤ ε := by
    calc
      ‖W‖ = ‖(W - V) + V‖ := by rw [sub_add_cancel]
      _ ≤ ‖W - V‖ + ‖V‖ := norm_add_le _ _
      _ ≤ ε := by linarith only [hW, hV, huε]
  exact ⟨hval hmark hVac hu₀, hval hmarkₜ hVacₜ huₜ, hmarkₜ, hmark⟩

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the common terminal reserve to the two analytic balls and
the rescaled increment used by the mixed estimate. -/
theorem hmsosSampledTerminal_activeReserves_of_fixedSourceRows
    (b : ℕ) (H lo L : ℝ) (hlo : 0 < lo) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {T : RGTorusShape} {d m n : ℕ}
        (M : HmsosCanonicalSampledTerminalMoments T d m) (e : Fin n ↪ Fin m)
        (t : ℂ) (D : InfraredShellData) (C hi η₀ η : ℝ),
        n ≤ b → rgTorusShapeNorm T ≤ H → 0 ≤ C → 0 < η₀ → 0 < η →
        let s := infraredScale D (M.J + 1)
        let Mₜ := M.selectedUnits t
        let split := ExteriorAlgebra.map (firstStepJointGeneratorSplit n 2)
        lo ≤ (T.scale : ℝ) * s → (T.scale : ℝ) * s ≤ hi →
        4 * (B * C) ^ 2 * hi ≤ (T.scale : ℝ) * (min η₀ η) ^ 2 →
        ‖M.activeInteraction e 0‖ ≤ η₀ / 2 → ‖Mₜ.activeInteraction e 0‖ ≤ η / 2 →
        ∀ A : RGTorusEdgeOrbit T → ℂ, ∀ X Xₜ : Algebra (n + 2),
          M.activeInteraction e A - M.activeInteraction e 0 = split X →
          Mₜ.activeInteraction e A - Mₜ.activeInteraction e 0 = split Xₜ →
          HmsosSampledTerminalFixedSourceRows T s C L X →
          HmsosSampledTerminalFixedSourceRows T s C L Xₜ →
          ‖M.activeInteraction e A‖ ≤ η₀ ∧ ‖Mₜ.activeInteraction e A‖ ≤ η ∧
          ‖Mₜ.activeInteraction e A - Mₜ.activeInteraction e 0‖ ≤ B * C * s ^ (1 / 2 : ℝ) := by
  obtain ⟨B, hB, h⟩ := hmsosSampledTerminal_activeReservesAndIncrements_of_fixedSourceRows b H lo L hlo hL
  refine ⟨B, hB, ?_⟩
  intro T d m n M e t D U hi η₀ η hn hshape hU hη₀ hη s Mₜ split hlo' hhi hsize hzero hzeroₜ
    A X Xₜ hX hXₜ hrows hrowsₜ
  obtain ⟨hRaw, hRescaled, hIncrement, _⟩ :=
    h M e t D U hi η₀ η hn hshape hU hη₀ hη hlo' hhi hsize hzero hzeroₜ A X Xₜ hX hXₜ hrows hrowsₜ
  exact ⟨hRaw, hRescaled, hIncrement⟩

end TiltedIsing.Impl.Transfer

end
