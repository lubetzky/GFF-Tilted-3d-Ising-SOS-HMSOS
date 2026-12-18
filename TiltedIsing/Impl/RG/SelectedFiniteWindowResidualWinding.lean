-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowDifferentiatedWinding
public import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights
import TiltedIsing.Impl.Reference.PlaneWickTerm
import TiltedIsing.Impl.RG.WardNativeJetGram
import TiltedIsing.Impl.RG.WardResidualWindingLimit
import all TiltedIsing.Impl.RG.WardNativeResidualWinding
import all TiltedIsing.Impl.Reference.SelectedOrdinaryGramJets
import all TiltedIsing.Impl.Reference.ContinuumShellDeterminant
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Winding of the residual determinant at the actual window ratio -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The actual signed native covariance admits unit Gram vectors after
extracting one diagonal factor from each differentiated leg. The factors
are independent of the period, allowing a comparison of signed residual
determinants in the same normalization. -/
private theorem selectedJet_unitGram_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖z‖ ≤ 1/2) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let σ := c/2
    let R := ((2 : ℝ)^j)⁻¹
    let Γ := (192*c/(Real.pi^2*P.sqrtDisc))*R
    let scale (k : ℕ) := Real.sqrt Γ * (c*R)^k
    let H := PiLp 2 (fun _ : ℤˣ => PiLp 2 (fun _ : {k // k ∈ irModes c L} => ℂ))
    let x (i : Fin q) : ℂ := (-(P.sqrtDisc : ℂ) / (σ : ℂ)) * (-(σ : ℂ)⁻¹)^(d i).length *
      (scale (d i).length : ℂ)
    let y (k : Fin q) : ℂ := (-(σ : ℂ)⁻¹)^(e k).length * (scale (e k).length : ℂ)
    ∃ A B : Fin q → H, (∀ i, ‖A i‖ ≤ 1) ∧ (∀ k, ‖B k‖ ≤ 1) ∧
      ∀ i k, torusCovarianceAtRatio D z j L χ ψ u v d e i k =
        x i * ⟪A i, B k⟫_ℂ * y k := by
  classical
  intro P c σ R Γ scale H x y
  have hc : 0 < c := packet7Radius_pos D
  have hR : 0 < R := by dsimp only [R]; positivity
  have hΓ : 0 < Γ := by dsimp only [Γ]; positivity [P.sqrtDisc_pos]
  have hs (k : ℕ) : 0 < scale k := by dsimp only [scale]; positivity
  choose A B hAB hA hB using fun w => absorbedTorusShell_coordinateGram P hc hL j hz w
  let α (i : Fin q) : ℤˣ := if χ i then 1 else -1
  let β (k : Fin q) : ℤˣ := if ψ k then 1 else -1
  let x₀ (i : Fin q) := -(σ⁻¹ • u i)
  let y₀ (k : Fin q) := -(σ⁻¹ • v k)
  let du (i : Fin q) := ((d i).count 0, (d i).count 1)
  let ev (k : Fin q) := ((e k).count 0, (e k).count 1)
  let X (i : Fin q) : H := PiLp.single 2 (α i) (A (α i) (du i) (x₀ i))
  let Y (k : Fin q) : H := PiLp.single 2 (β k) (B (β k) (ev k) (y₀ k))
  let U (i : Fin q) := ((scale (d i).length)⁻¹ : ℝ) • X i
  let V (k : Fin q) := ((scale (e k).length)⁻¹ : ℝ) • Y k
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i
    have h := hA (α i) (du i) (x₀ i)
    change ‖A (α i) (du i) (x₀ i)‖ ≤ Real.sqrt Γ * (c*R)^((du i).1+(du i).2) at h
    simp only [du, list_count_fin_two] at h
    rw [show U i = (scale (d i).length)⁻¹ • X i from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hs _).le)]
    rw [show ‖X i‖ = ‖A (α i) (du i) (x₀ i)‖ from PiLp.norm_single (p := 2) _ _ _]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hs _).le)).trans_eq (inv_mul_cancel₀ (hs _).ne')
  · intro k
    have h := hB (β k) (ev k) (y₀ k)
    change ‖B (β k) (ev k) (y₀ k)‖ ≤ Real.sqrt Γ * (c*R)^((ev k).1+(ev k).2) at h
    simp only [ev, list_count_fin_two] at h
    rw [show V k = (scale (e k).length)⁻¹ • Y k from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hs _).le)]
    rw [show ‖Y k‖ = ‖B (β k) (ev k) (y₀ k)‖ from PiLp.norm_single (p := 2) _ _ _]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hs _).le)).trans_eq (inv_mul_cancel₀ (hs _).ne')
  · intro i k
    have hT := nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j (χ i) (ψ k) (u i) (v k) (d i) (e k)
    change torusCovarianceAtRatio D z j L χ ψ u v d e i k = _ at hT
    have hχ : α i = β k ↔ χ i = ψ k := by
      dsimp only [α, β]
      cases χ i <;> cases ψ k <;> decide
    have hPos : x₀ i-y₀ k = σ⁻¹ • (v k-u i) := by
      simp only [x₀, y₀, smul_sub]
      abel
    have hDel :
        x i * ⟪U i, V k⟫_ℂ * y k =
        ((-(P.sqrtDisc : ℂ) / (σ : ℂ)) * (-(σ : ℂ)⁻¹)^(d i).length) *
          ⟪X i, Y k⟫_ℂ * (-(σ : ℂ)⁻¹)^(e k).length := by
      change _ * ⟪((scale (d i).length)⁻¹ : ℝ) • X i, ((scale (e k).length)⁻¹ : ℝ) • Y k⟫_ℂ * _ = _
      rw [← Complex.coe_smul, ← Complex.coe_smul]
      simp only [x, y, inner_smul_left, inner_smul_right, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
      have hne (k : ℕ) : (scale k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs k).ne'
      field_simp [hne]
    rw [hDel, hT]
    dsimp only [X, Y]
    rw [inner_chirality_single, if_congr hχ rfl rfl]
    by_cases hEq : χ i = ψ k
    · simp only [hEq, ite_true]
      have hh := hAB (α i) (du i) (ev k) (x₀ i) (y₀ k)
      rw [show β k = α i from (hχ.mpr hEq).symm, hh, hPos]
      simp only [du, ev, list_count_fin_two, α, hEq]
      have hf (z : ℂ) (m n : ℕ) :
          z^(m+n) * (-1 : ℂ)^m = (-z)^m * (-1 : ℂ)^n * (-z)^n := by
        rw [pow_add, neg_pow, neg_pow]
        have hh : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by rw [← mul_pow]; simp
        calc
          _ = (z^m * z^n * (-1 : ℂ)^m) * ((-1 : ℂ)^n * (-1 : ℂ)^n) := by simp only [hh, one_pow, mul_one]
          _ = _ := by ring
      rw [hf]
      ac_rfl
    · simp [hEq]

/-- The native residual determinant integral pays the spatial winding
reserve and the degree reserve. The short-chart implication is the
geometric comparison for the residual slots of the given tree. -/
theorem selectedWindowResidual_winding_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖z‖ < 1/4 → ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {V : Type*} [Fintype V] [LinearOrder V] {q degree : ℕ}
          (S : Finset (ForestPair V)) (b w : Fin q → V) (_ : S ∈ wickSpanningTrees (V := V))
          (h : ContractionHistory q S.toList.length) (_ : q - S.toList.length ≤ degree)
          (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
          (reach len : ℝ), reach ≤ Real.sqrt (R*((packet7InitialRadius D/2)*L)) → 0 ≤ len →
          (∀ l, (d l).length ≤ 2) → (∀ k, (e k).length ≤ 2) →
          (len < reach → ∀ l k, ‖(packet7InitialRadius D/2)⁻¹ •
            (v (contractionResidualWhite h k) - u (contractionResidualBlack h l))‖ ≤ L/4) →
          let A := torusCovarianceAtRatio D z j L χ ψ u v d e
          let B := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e
          let J (M : Matrix (Fin q) (Fin q) ℂ) :=
            ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S b w M t h).det
          let k := (∑ l, (d (contractionResidualBlack h l)).length) +
            ∑ k, (e (contractionResidualWhite h k)).length
          (4/5 : ℝ)^degree * ‖J B - J A‖ ≤
            (((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) *
              (C * Real.exp (-a*reach) * Real.exp (a*len)) := by
  classical
  obtain ⟨M, a, hM, ha, hLine⟩ := selectedPlacedCovariance_winding_atRatio P
  let G : ℝ := 384/Real.pi^2
  have hG : 0 < G := by dsimp only [G]; positivity
  let K := 2*M/G
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨max (250*K) 2, a, (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _), ha, ?_⟩
  intro i z j D R hz L hrL V _ _ q degree S b w hS h hDeg χ ψ u v d e reach len hReach hLen hD hE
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
  let T (t : ℝ) := torusCovarianceAtRatio D z j t χ ψ u v d e
  have hz' : ‖z‖ ≤ 1/2 := hz.le.trans (by norm_num)
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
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
    · obtain ⟨U, V, hU, hV, hUV⟩ := selectedJet_unitGram_atRatio D z j ht hz' χ ψ u v d e
      refine ⟨U,V,hU,hV,fun _ l k => ?_⟩
      change (x l)⁻¹ * T t l k * (y k)⁻¹ = _
      rw [show T t l k = x l * ⟪U l,V k⟫_ℂ * y k from hUV l k]
      field_simp [hx, hy]
    · exact ⟨0,0,by simp,by simp,fun hp => (ht hp).elim⟩
  choose U V hU hV hUV using hGram
  have hLim (l k : Fin q) : Tendsto (fun t => ⟪U t l, V t k⟫_ℂ) atTop (𝓝 (N B l k)) := by
    have hT : Tendsto T atTop (𝓝 B) :=
      selectedTorusWickMatrix_tendsto_of_moving_ratio P i j (fun _ => z) z
        tendsto_const_nhds hz χ ψ u v d e hD hE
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
    have hDirs : d₀ ≤ 4 := Nat.add_le_add (hD l₀) (hE k₀)
    have hsL : ‖v k₀ - u l₀‖ ≤ σ*L/2 := by
      have hs := hShort hshort l k
      change ‖σ⁻¹ • (v k₀ - u l₀)‖ ≤ L/4 at hs
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le, inv_mul_le_iff₀ hσ] at hs
      nlinarith only [hs, mul_nonneg hσ.le hL.le]
    have hst : ‖v k₀ - u l₀‖ ≤ σ*t/2 := hsL.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hσ.le) (by norm_num))
    have hl := hLine i z j hz' L hL hrL χ ψ u v d e l₀ k₀ hDirs hsL
    have hlt := hLine i z j hz' t ht₀ htR χ ψ u v d e l₀ k₀ hDirs hst
    have hExp (m : ℝ) (hm : L ≤ m) :
        Real.exp (-a*Real.sqrt (R*(σ*m))) ≤ Real.exp (-a*reach) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (hReach.trans (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hσ.le) hR.le)))
        (neg_nonpos.mpr ha.le))
    have hSpatial : Real.exp (-a*Real.sqrt (R*‖v k₀-u l₀‖)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (Real.sqrt_nonneg _))
    have hOne (m : ℝ) (hm : L ≤ m)
        (hb : ‖T m l₀ k₀ - B l₀ k₀‖ ≤ M * R^(1+d₀) *
          Real.exp (-a*Real.sqrt (R*‖v k₀-u l₀‖)) * Real.exp (-a*Real.sqrt (R*(σ*m)))) :
        ‖T m l₀ k₀ - B l₀ k₀‖ ≤ M * R^(1+d₀) * Real.exp (-a*reach) := by
      refine hb.trans ?_
      simpa only [mul_one] using mul_le_mul
        (mul_le_mul_of_nonneg_left hSpatial (by positivity : 0 ≤ M * R^(1+d₀)))
        (hExp m hm) (Real.exp_pos _).le (by positivity)
    have hSub : ‖T t l₀ k₀ - T L l₀ k₀‖ ≤ (2*M) * R^(1+d₀) * Real.exp (-a*reach) := by
      rw [← sub_sub_sub_cancel_right _ _ (B l₀ k₀)]
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add (hOne t ht hlt) (hOne L le_rfl hl)).trans_eq (by ring)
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

/-- Long residual displacements cost the lengths of the actual placed
tree and the incoming word diameters. The bound keeps the signed
residual integral and its derivative weights at the window ratio. -/
theorem selectedWindowResidualTree_winding_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖z‖ < 1/4 → ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {r q n degree : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
          (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
          (p : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)),
          let S := H.1.val
          let h := H.2.val
          let u l := p (Fin.castAdd n (Fin.castAdd q l))
          let v k := p (Fin.castAdd n (Fin.natAdd q k))
          let T := torusCovarianceAtRatio D z j L χ ψ u v d e
          let P₀ := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e
          let J (M : Matrix (Fin q) (Fin q) ℂ) :=
            ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S A.blackVertex A.whiteVertex M t h).det
          let k := (∑ l, (d (contractionResidualBlack h l)).length) +
            ∑ l, (e (contractionResidualWhite h l)).length
          let len :=
            (∑ w, Real.sqrt (R * Metric.diam (Set.range (fun k => p ((A.words w).get k))))) +
            ∑ l : Fin S.toList.length, Real.sqrt (R * dist
              (u (jetKernelOneStepHistoryBlackEmbedding h l))
              (v (jetKernelOneStepHistoryWhiteEmbedding h l)))
          q - S.toList.length ≤ degree → (∀ l, (d l).length ≤ 2) → (∀ k, (e k).length ≤ 2) →
          (4/5 : ℝ)^degree * ‖J P₀ - J T‖ ≤
            (((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) *
              (C * Real.exp (-a*Real.sqrt (R*(σ*L/4))) * Real.exp (a*len)) := by
  obtain ⟨C,a,hC,ha,hWind⟩ := selectedWindowResidual_winding_atRatio P
  refine ⟨C,a,hC,ha,?_⟩
  intro i z j D R σ hz L hrL r q n degree A H p χ ψ d e S h u v T P₀ J k len hDeg hD hE
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  have hlen : 0 ≤ len := add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  refine hWind i z j hz L hrL S A.blackVertex A.whiteVertex H.1.property h hDeg χ ψ u v d e
    (Real.sqrt (R*(σ*L/4))) len ?_ hlen hD hE ?_
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_self (mul_nonneg hσ.le hL.le) (by norm_num)) hR.le)
  · intro hshort l k
    by_contra! hfar
    let p₁ := Fin.castAdd n (Fin.castAdd q (contractionResidualBlack h l))
    let p₂ := Fin.castAdd n (Fin.natAdd q (contractionResidualWhite h k))
    have hdist : σ*L/4 ≤ dist (p p₁) (p p₂) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le] at hfar
      rw [dist_comm, dist_eq_norm]
      change σ*L/4 ≤ ‖v (contractionResidualWhite h k) - u (contractionResidualBlack h l)‖
      rw [← div_eq_inv_mul] at hfar
      calc
        _ = (L/4)*σ := by ring
        _ ≤ _ := ((lt_div_iff₀ hσ).mp hfar).le
    exact (not_le_of_gt hshort) (jetBBF_metric_winding_charge A H 0 p R (σ*L/4) hR.le p₁ p₂ hdist)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
