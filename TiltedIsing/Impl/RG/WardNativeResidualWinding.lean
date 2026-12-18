-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardNativeJetGram
public import TiltedIsing.Impl.RG.WardPlacementWinding
public import TiltedIsing.Impl.RG.WardResidualWindingLimit
import Mathlib.Tactic

/-! # Native residual winding with the derivative and degree weights -/

public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem wardResidualIntegral_scale_legs
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (x y : Fin q → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    let J (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w M t h).det
    J (fun i k => x i * C i k * y k) =
      ((∏ i, x (contractionResidualBlack h i)) * ∏ k, y (contractionResidualWhite h k)) * J C := by
  intro J
  let X := Matrix.diagonal (x ∘ contractionResidualBlack h)
  let Y := Matrix.diagonal (y ∘ contractionResidualWhite h)
  have hdet (t : S → ℝ) :
      wickResidualMatrix S b w (fun i k => x i * C i k * y k) t h =
        X * wickResidualMatrix S b w C t h * Y := by
    ext i k
    simp only [wickResidualMatrix, X, Y, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
    ring
  dsimp only [J]
  simp_rw [hdet, Matrix.det_mul]
  rw [show (fun t : S → ℝ => X.det * (wickResidualMatrix S b w C t h).det * Y.det) =
      (fun t => (X.det*Y.det) * (wickResidualMatrix S b w C t h).det) from funext fun _ => by ring,
    integral_const_mul]
  simp only [X, Y, Matrix.det_diagonal, Function.comp_apply]

/-- The native residual determinant integral pays the spatial winding
reserve and the degree reserve. The short-chart implication is the
geometric comparison for the residual slots of the given tree. -/
theorem selectedWardNativeResidual_winding_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {V : Type*} [Fintype V] [LinearOrder V] {q degree : ℕ}
          (S : Finset (ForestPair V)) (b w : Fin q → V) (_ : S ∈ wickSpanningTrees (V := V))
          (h : ContractionHistory q S.toList.length) (_ : q - S.toList.length ≤ degree)
          (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
          (reach len : ℝ), reach ≤ Real.sqrt (R*L) → 0 ≤ len →
          (∀ l k, (d l).length + (e k).length ≤ 4) →
          (len < reach → ∀ l k, ‖(packet7InitialRadius D/2)⁻¹ •
            (v (contractionResidualWhite h k) - u (contractionResidualBlack h l))‖ ≤ L/4) →
          let A := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
          let B := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e
          let J (M : Matrix (Fin q) (Fin q) ℂ) :=
            ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S b w M t h).det
          let k := (∑ l, (d (contractionResidualBlack h l)).length) +
            ∑ k, (e (contractionResidualWhite h k)).length
          (4/5 : ℝ)^degree * ‖J B - J A‖ ≤
            (((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) *
              (C * Real.exp (-a*reach) * Real.exp (a*len)) := by
  classical
  obtain ⟨M, a, hM, ha, hLine⟩ := selectedWardSquarePlacement_winding_le P
  let G : ℝ := 384/Real.pi^2
  have hG : 0 < G := by dsimp only [G]; positivity
  let K := 2*M/G
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨max (250*K) 2, a, (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _), ha, ?_⟩
  intro i g j D R hz L hrL V _ _ q degree S b w hS h hDeg χ ψ u v d e reach len hReach hLen hDirs
    hShort A B J k
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let P₀ := packet7C3Parameters D
  let c := packet7InitialRadius D
  let σ := c/2
  let Γ := (192*c/(Real.pi^2*P₀.sqrtDisc))*R
  let scale (k : ℕ) := Real.sqrt Γ * (c*R)^k
  let H (t : ℝ) := PiLp 2 (fun _ : ℤˣ => PiLp 2 (fun _ : {k // k ∈ irModes c t} => ℂ))
  let x (l : Fin q) : ℂ := (-(P₀.sqrtDisc : ℂ) / (σ : ℂ)) * (-(σ : ℂ)⁻¹)^(d l).length *
    (scale (d l).length : ℂ)
  let y (k : Fin q) : ℂ := (-(σ : ℂ)⁻¹)^(e k).length * (scale (e k).length : ℂ)
  let T (L : ℝ) := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
  let N (C : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
    fun l k => (x l)⁻¹ * C l k * (y k)⁻¹
  have hScale (l k : Fin q) : ‖x l * y k‖ = (G*R)*(2*R)^((d l).length+(e k).length) :=
    wardNativeJet_scale_norm D j (d l).length (e k).length
  have hx (l : Fin q) : x l ≠ 0 := by
    intro hx
    have hh := hScale l l
    rw [hx, zero_mul, norm_zero] at hh
    exact (ne_of_gt (by positivity : (0 : ℝ) < (G*R)*(2*R)^((d l).length+(e l).length))) hh.symm
  have hy (k : Fin q) : y k ≠ 0 := by
    have hh := hScale k k
    intro hy
    rw [hy, mul_zero, norm_zero] at hh
    exact (ne_of_gt (by positivity : (0 : ℝ) < (G*R)*(2*R)^((d k).length+(e k).length))) hh.symm
  have hGram (t : ℝ) : ∃ U V : Fin q → H t, (∀ i, ‖U i‖ ≤ 1) ∧ (∀ k, ‖V k‖ ≤ 1) ∧
      (0 < t → ∀ l k, N (T t) l k = ⟪U l,V k⟫_ℂ) := by
    by_cases ht : 0 < t
    · obtain ⟨U, V, hU, hV, hUV⟩ := wardNativeJet_unitGram D g j ht hz χ ψ u v d e
      refine ⟨U,V,hU,hV,fun _ l k => ?_⟩
      change (x l)⁻¹ * T t l k * (y k)⁻¹ = _
      rw [show T t l k = x l * ⟪U l,V k⟫_ℂ * y k from hUV l k]
      field_simp [hx, hy]
    · exact ⟨0,0,by simp,by simp,fun hp => (ht hp).elim⟩
  choose U V hU hV hUV using hGram
  have hLim (l k : Fin q) : Tendsto (fun t => ⟪U t l, V t k⟫_ℂ) atTop (𝓝 (N B l k)) := by
    have hT := tendsto_nativeSquarePlacementCovariance D g j hz χ ψ u v d e
    have hi := ((continuous_apply k).comp (continuous_apply l)).tendsto B
    refine Tendsto.congr' ?_ (((hi.comp hT).const_mul ((x l)⁻¹)).mul_const ((y k)⁻¹))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hUV t ht l k
  have hPair (T₀ T₁ : Matrix (Fin q) (Fin q) ℂ) (l k : Fin q) :
      ‖N T₁ l k - N T₀ l k‖ * ‖x l*y k‖ = ‖T₁ l k - T₀ l k‖ := by
    dsimp only [N]
    rw [← sub_mul, ← mul_sub]
    simp only [norm_mul, norm_inv]
    field_simp [norm_ne_zero_iff.mpr (hx l), norm_ne_zero_iff.mpr (hy k)]
  have hClose (hshort : len < reach) : ∀ᶠ t in atTop, ∀ l k,
      ‖⟪U t (contractionResidualBlack h l), V t (contractionResidualWhite h k)⟫_ℂ -
        ⟪U L (contractionResidualBlack h l), V L (contractionResidualWhite h k)⟫_ℂ‖ ≤
        K * Real.exp (-a*reach) := by
    filter_upwards [eventually_ge_atTop L] with t ht l k
    let l₀ := contractionResidualBlack h l
    let k₀ := contractionResidualWhite h k
    let d₀ := (d l₀).length + (e k₀).length
    have ht₀ : 0 < t := hL.trans_le ht
    have htR : 1 ≤ R*t := hrL.trans (mul_le_mul_of_nonneg_left ht hR.le)
    have hl := hLine i g j hz L hrL χ ψ u v d e l₀ k₀ (hDirs _ _) (hShort hshort l k)
    have hlt := hLine i g j hz t htR χ ψ u v d e l₀ k₀ (hDirs _ _)
      ((hShort hshort l k).trans (by linarith))
    have hExp (m : ℝ) (hm : L ≤ m) : Real.exp (-a*Real.sqrt (R*m)) ≤ Real.exp (-a*reach) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (hReach.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm hR.le))) (neg_nonpos.mpr ha.le))
    have hSub : ‖T t l₀ k₀ - T L l₀ k₀‖ ≤ (2*M) * R^(1+d₀) * Real.exp (-a*reach) := by
      rw [← sub_sub_sub_cancel_right _ _ (B l₀ k₀)]
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add (hlt.trans (mul_le_mul_of_nonneg_left (hExp t ht) (by positivity)))
        (hl.trans (mul_le_mul_of_nonneg_left (hExp L le_rfl) (by positivity)))).trans_eq (by ring)
    rw [← hUV t ht₀, ← hUV L hL]
    apply (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr (mul_ne_zero (hx l₀) (hy k₀)))).mp
    rw [hPair, hScale]
    refine hSub.trans ?_
    have hPow : R^d₀ ≤ (2*R)^d₀ := pow_le_pow_left₀ hR.le (by linarith) _
    calc
      _ = 2*M * R * R^d₀ * Real.exp (-a*reach) := by rw [pow_add, pow_one]; ring
      _ ≤ 2*M * R * (2*R)^d₀ * Real.exp (-a*reach) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
      _ = _ := by dsimp only [K, d₀]; field_simp
  have hBound := wardResidualIntegral_lift_defect_le_of_gramLimit (l := atTop) S b w hS h hDeg
    (U L) (V L) U V (hU L) (hV L) (Eventually.of_forall hU) (Eventually.of_forall hV)
    (N B) hLim K a reach len hK.le ha.le hLen hClose
  let F := (∏ l, x (contractionResidualBlack h l)) * ∏ k, y (contractionResidualWhite h k)
  have hFactor (M : Matrix (Fin q) (Fin q) ℂ) : J M = F * J (N M) := by
    have hM : (fun l k => x l * N M l k * y k) = M := by
      funext l k
      dsimp only [N]
      field_simp [hx, hy]
    have hScale := wardResidualIntegral_scale_legs S b w h x y (N M)
    change J (fun l k => x l * N M l k * y k) = F * J (N M) at hScale
    rwa [hM] at hScale
  have hNorm : ‖F‖ = (G*R)^(q-S.toList.length) * (2*R)^k := by
    dsimp only [F]
    rw [norm_mul, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
    simp only [← norm_mul, hScale, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, k, mul_pow]
  have hJ : J (fun l k => ⟪U L l, V L k⟫_ℂ) = J (N A) := by
    congr 1
    funext l k
    exact (hUV L hL l k).symm
  change (4/5 : ℝ)^degree * ‖J (N B) - J (fun l k => ⟪U L l, V L k⟫_ℂ)‖ ≤ _ at hBound
  rw [hJ] at hBound
  rw [hFactor B, hFactor A, ← mul_sub, norm_mul, mul_left_comm, ← hNorm]
  exact mul_le_mul_of_nonneg_left hBound (norm_nonneg _)

end TiltedIsing.Impl.RG.Weak51.WardMerger
