-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBandWinding
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellResidualGram
import TiltedIsing.Impl.RG.ReferencePlanarGramNormalize
import TiltedIsing.Impl.RG.ReferencePlanarResidualUnitComparison
import TiltedIsing.Impl.RG.ReferencePlanarResidualScale
import all TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickIntegratedHistory
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
import Mathlib.Tactic

public section

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem nativeTopBand_eq_shellSum (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation)
    (h M : ℕ) (hh : h ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBand L hL t h M ω x =
      (∑ j : Fin (M-h), nativeUVC3FiniteShellKernel L hL M ((M-j.val : ℕ) : ℤ) ω x) +
      nativeUVC3TopShellKernel L hL t M ω x := by
  have hBand (n : ℕ) (hn : n ≤ M) :
      nativeUVC3SpatialBand L hL ((M-n : ℕ) : ℤ) M ω x =
        ∑ j ∈ Finset.range n, nativeUVC3FiniteShellKernel L hL M ((M-j : ℕ) : ℤ) ω x := by
    induction n with
    | zero => simp [nativeUVC3SpatialBand, nativeUVC3BandMultiplier]
    | succ n ih =>
        have he : ((M-(n+1) : ℕ) : ℤ) = ((M-n : ℕ) : ℤ)-1 := by omega
        rw [he, nativeUVC3SpatialBand_step, ih (by omega), Finset.sum_range_succ]
  rw [nativeUVC3TopSpatialBand_eq_add _ _ t h M (by exact_mod_cast hh),
    Fin.sum_univ_eq_sum_range (fun j : ℕ => nativeUVC3FiniteShellKernel L hL M
      ((M-j : ℕ) : ℤ) ω x)]
  simpa only [Nat.sub_sub_self hh] using congrArg
    (· + nativeUVC3TopShellKernel L hL t M ω x) (hBand (M-h) (Nat.sub_le _ _))

private noncomputable def bandGramMass (h M : ℕ) : ℝ :=
  (∑ j : Fin (M-h), 1000 * (2 : ℝ)^(M-j.val)) + 1700 * (2 : ℝ)^M

private theorem bandGramMass_pos (h M : ℕ) : 0 < bandGramMass h M := by
  unfold bandGramMass
  positivity

private noncomputable def bandShellMeasure (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h M : ℕ) : Fin (M-h) ⊕ Unit → Measure (ℝ × ℝ) :=
  Sum.elim
    (fun j => infraredDiscreteMomentumMeasure (nativeUVC3ShellActive L hL M ((M-j.val : ℕ) : ℤ))
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹)
    (fun _ => infraredDiscreteMomentumMeasure (nativeUVC3TopShellActive L hL t M)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹)

private theorem nativeTopBand_unitGram (L : ℝ) (hL : 0 < L) (hs : 1 ≤ L)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    {q : ℕ} (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    let E := PiLp 2 (fun j : Fin (M-h) ⊕ Unit =>
      PiLp 2 (fun _ : Bool => Lp ℂ 2 (bandShellMeasure L hL t h M j)))
    ∃ U V : Fin q → E, (∀ i, ‖U i‖ ≤ 1) ∧ (∀ i, ‖V i‖ ≤ 1) ∧
      ∀ i k, referenceUV_bandOccurrenceCovariance (nativeUVC3TopSpatialBand L hL t h M)
        χ ψ x y i k = (bandGramMass h M : ℂ) * ⟪U i, V k⟫_ℂ := by
  classical
  let I := Fin (M-h) ⊕ Unit
  let μ := bandShellMeasure L hL t h M
  let F (j : I) := Lp ℂ 2 (μ j)
  let E := PiLp 2 (fun j : I => PiLp 2 (fun _ : Bool => F j))
  let K : I → Bool → (ℝ × ℝ) → ℂ := Sum.elim
    (fun j => nativeUVC3FiniteShellKernel L hL M ((M-j.val : ℕ) : ℤ))
    (fun _ => nativeUVC3TopShellKernel L hL t M)
  let c : I → ℝ := Sum.elim (fun j => 1000 * (2 : ℝ)^(M-j.val)) (fun _ => 1700 * (2 : ℝ)^M)
  have hK (j : I) (ω : Bool) :
      ∃ A B : (ℝ × ℝ) → F j, (∀ x y, K j ω (x-y) = ⟪A x, B y⟫_ℂ) ∧
        (∀ x, ‖A x‖^2 ≤ c j) ∧ (∀ y, ‖B y‖^2 ≤ c j) := by
    cases j with
    | inl j =>
      obtain ⟨A, B, hAB, hA, hB⟩ :=
        nativeUVC3FiniteShell_gram L hL hs M ((M-j.val : ℕ) : ℤ) (by positivity) ω
      simp only [zpow_natCast] at hA hB
      exact ⟨A, B, hAB, hA, hB⟩
    | inr j => exact nativeUVC3TopShell_gram L hL hs t M ω
  choose A B hAB hA hB using hK
  let X (i : Fin q) : E := WithLp.toLp 2 fun j =>
    PiLp.single 2 (χ i) (A j (χ i) (x i))
  let Y (i : Fin q) : E := WithLp.toLp 2 fun j =>
    PiLp.single 2 (ψ i) (-B j (ψ i) (y i))
  have hc : (∑ j : I, c j) = bandGramMass h M := by
    rw [Fintype.sum_sum_type]
    simp [c, bandGramMass]
  have hX (i) : ‖X i‖ ≤ Real.sqrt (bandGramMass h M) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (bandGramMass_pos h M).le, ← hc]
    exact Finset.sum_le_sum fun j _ => by
      simpa only [X, PiLp.toLp_apply, PiLp.norm_single] using hA j (χ i) (x i)
  have hY (i) : ‖Y i‖ ≤ Real.sqrt (bandGramMass h M) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (bandGramMass_pos h M).le, ← hc]
    exact Finset.sum_le_sum fun j _ => by
      simpa only [Y, PiLp.toLp_apply, PiLp.norm_single, norm_neg] using hB j (ψ i) (y i)
  obtain ⟨U, V, hU, hV, hUV⟩ :=
    referencePlanar_gram_normalize X Y _ (Real.sqrt_pos.mpr (bandGramMass_pos h M)) hX hY
  refine ⟨U, V, hU, hV, fun i k => ?_⟩
  have hinner : ⟪X i, Y k⟫_ℂ =
      ∑ j : I, if χ i = ψ k then -K j (χ i) (x i-y k) else 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [X, Y]
    rw [PiLp.inner_apply]
    cases hi : χ i <;> cases hk : ψ k <;>
      simp [PiLp.single_apply, hAB]
  calc
    _ = ⟪X i, Y k⟫_ℂ := by
      rw [hinner]
      simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      by_cases hχ : χ i = ψ k
      · simp only [hχ, ite_true]
        rw [Finset.sum_neg_distrib, nativeTopBand_eq_shellSum _ _ _ _ _ hh,
          Fintype.sum_sum_type]
        simp [K]
      · simp [hχ]
    _ = _ := by
      simpa only [← Complex.ofReal_pow, Real.sq_sqrt (bandGramMass_pos h M).le] using hUV i k

/-- The signed residual comparison on the common pinned carrier keeps the
exact power of the native Gram scale and one nonzero-image gain. -/
theorem nativeUVC3TopResidualIntegral_sub_plane_le :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (t : NativeUVC3TopDilation) (h M : ℕ), h ≤ M →
      ∀ {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
        (S : Finset (ForestPair V)) (b w : Fin q → V)
        (_hS : S ∈ wickSpanningTrees (V := V))
        (H : ContractionHistory q S.toList.length)
        (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ),
      let T := referenceUV_bandOccurrenceCovariance (nativeUVC3TopSpatialBand L hL t h M) χ ψ x y
      let P := referenceUV_bandOccurrenceCovariance (nativeUVC3TopPlaneBand t h M) χ ψ x y
      let J (D : Matrix (Fin q) (Fin q) ℂ) :=
        ∫ a in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S b w D a H).det
      let β := (∑ j : Fin (M-h), 1000 * (2 : ℝ)^(M-j.val)) + 1700 * (2 : ℝ)^M
      let m := q - S.toList.length
      ‖J T‖ ≤ β^m ∧ ‖J P‖ ≤ β^m ∧
        ((∀ i k, ‖x (contractionResidualBlack H i) -
            y (contractionResidualWhite H k)‖ ≤ L/4) →
          ‖J P - J T‖ ≤ β^m * ((m : ℝ)^2 * (B * Real.exp (-d * √L) / β))) := by
  obtain ⟨B, d, hB, hd, hWind⟩ := nativeUVC3TopSpatialBand_sub_plane_le
  refine ⟨B, d, hB, hd, ?_⟩
  intro L hL hside t h M hh V _ _ q S b w hS H χ ψ x y T P J β m
  let Side := {s : ℝ // 1 ≤ s}
  let C (s : Side) := referenceUV_bandOccurrenceCovariance
    (nativeUVC3TopSpatialBand s (zero_lt_one.trans_le s.property) t h M) χ ψ x y
  let s₀ : Side := ⟨L, hside⟩
  have hT : C s₀ = T := rfl
  have hβ : 0 < β := bandGramMass_pos h M
  have hJ : Continuous J := by
    change Continuous (fun D : Fin q → Fin q → ℂ =>
      ∫ a in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w (Matrix.of D) a H).det)
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply (wickResidual_continuous hS b w H _ _ ?_ continuous_snd).matrix_det
    exact continuous_matrix (fun i k =>
      (continuous_apply k).comp ((continuous_apply i).comp continuous_fst))
  have hC : Tendsto C atTop (𝓝 P) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    simp only [C, P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · exact (nativeUVC3TopSpatialBand_realPeriod_tendsto t M h hh (χ i) (x i-y k)).neg
    · exact tendsto_const_nhds
  have hCJ := (hJ.tendsto P).comp hC
  have hMass (s : Side) : ‖J (C s)‖ ≤ β^m := by
    obtain ⟨U, W, hU, hW, hUW⟩ := nativeTopBand_unitGram s (zero_lt_one.trans_le s.property)
      s.property t h M hh χ ψ x y
    let D : Matrix (Fin q) (Fin q) ℂ := fun i k => ⟪U i, W k⟫_ℂ
    have hD : (β : ℂ) • D = C s := by
      ext i k
      exact (hUW i k).symm
    have hnorm : ‖J D‖ ≤ 1 := by
      refine (firstTreeResidualIntegral_le S b w U W H).trans ?_
      unfold firstTreeResidualGramWeight
      refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hW _))).trans ?_
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hU _)
    rw [← hD]
    dsimp only [J]
    rw [referencePlanar_residualIntegral_smul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hβ.le]
    exact mul_le_of_le_one_right (by positivity) hnorm
  have hSides : Tendsto (fun s : Side => (s : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (⟨max 1 a, le_max_left _ _⟩ : Side)] with s hs
    exact (le_max_right _ _).trans hs
  refine ⟨hT ▸ hMass s₀, le_of_tendsto hCJ.norm (Eventually.of_forall hMass), ?_⟩
  intro hNear
  let E (s : ℝ) := B * Real.exp (-d * √s)
  have hE : Tendsto (fun s : Side => E s) atTop (𝓝 0) := by
    have H := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp hSides).const_mul_atTop hd)).const_mul B
    simpa only [E, Function.comp_apply, neg_mul, mul_zero] using H
  have hEntry (s : Side) (i k : Fin m)
      (hs : ‖x (contractionResidualBlack H i) - y (contractionResidualWhite H k)‖ ≤ (s : ℝ)/4) :
      ‖C s (contractionResidualBlack H i) (contractionResidualWhite H k) -
        P (contractionResidualBlack H i) (contractionResidualWhite H k)‖ ≤ E s := by
    simp only [C, P, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · rw [neg_sub_neg, norm_sub_rev]
      refine (hWind s (zero_lt_one.trans_le s.property) t h M _ _ s.property hh hs).trans ?_
      exact mul_le_of_le_one_right (mul_nonneg hB.le (Real.exp_nonneg _))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hd.le) (Real.sqrt_nonneg _)))
    · simp only [sub_self, norm_zero]
      dsimp [E]
      positivity
  have hPair (s : Side)
      (hs : ∀ i k : Fin m, ‖x (contractionResidualBlack H i) -
        y (contractionResidualWhite H k)‖ ≤ (s : ℝ)/4) :
      ‖J (C s) - J T‖ ≤ β^m * ((m : ℝ)^2 * ((E s + E L) / β)) := by
    obtain ⟨U, W, hU, hW, hUW⟩ := nativeTopBand_unitGram L hL hside t h M hh χ ψ x y
    obtain ⟨U', W', hU', hW', hUW'⟩ := nativeTopBand_unitGram s (zero_lt_one.trans_le s.property)
      s.property t h M hh χ ψ x y
    let D : Matrix (Fin q) (Fin q) ℂ := fun i k => ⟪U i, W k⟫_ℂ
    let D' : Matrix (Fin q) (Fin q) ℂ := fun i k => ⟪U' i, W' k⟫_ℂ
    have hD : (β : ℂ) • D = T := by ext i k; exact (hUW i k).symm
    have hD' : (β : ℂ) • D' = C s := by ext i k; exact (hUW' i k).symm
    have hRel : ‖J D' - J D‖ ≤ (m : ℝ)^2 * ((E s + E L)/β) := by
      apply referencePlanar_residual_unit_sub_le_of_relative S b w hS H U W U' W'
        hU hW hU' hW' β _ hβ
      intro i k
      have ht := hUW (contractionResidualBlack H i) (contractionResidualWhite H k)
      have hp := hUW' (contractionResidualBlack H i) (contractionResidualWhite H k)
      change _ = (β : ℂ) * _ at ht hp
      rw [← ht, ← hp, mul_div_cancel₀ _ hβ.ne']
      rw [show C s (contractionResidualBlack H i) (contractionResidualWhite H k) -
          T (contractionResidualBlack H i) (contractionResidualWhite H k) =
        (C s (contractionResidualBlack H i) (contractionResidualWhite H k) -
          P (contractionResidualBlack H i) (contractionResidualWhite H k)) +
        (P (contractionResidualBlack H i) (contractionResidualWhite H k) -
          T (contractionResidualBlack H i) (contractionResidualWhite H k)) by ring]
      have hLocal := hEntry s₀ i k (hNear i k)
      rw [hT, norm_sub_rev] at hLocal
      exact (norm_add_le _ _).trans (add_le_add (hEntry s i k (hs i k)) hLocal)
    have hScaled := referencePlanar_residualIntegral_smul_sub_le S b w H β _ hβ.le D D' hRel
    rw [hD, hD'] at hScaled
    exact hScaled
  have hRhs : Tendsto (fun s : Side => β^m * ((m : ℝ)^2 * ((E s + E L)/β)))
      atTop (𝓝 (β^m * ((m : ℝ)^2 * (E L/β)))) := by
    simpa only [zero_add] using
      (((hE.add_const (E L)).div_const β).const_mul ((m : ℝ)^2)).const_mul (β^m)
  refine le_of_tendsto_of_tendsto (hCJ.sub_const (J T)).norm hRhs ?_
  filter_upwards [eventually_ge_atTop s₀] with s hs
  exact hPair s (fun i k => (hNear i k).trans (div_le_div_of_nonneg_right hs (by norm_num)))

end TiltedIsing.Impl.Reference
