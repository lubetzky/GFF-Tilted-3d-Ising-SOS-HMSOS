-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryPretrimOrderSum
public import TiltedIsing.Impl.Reference.PositionTorusTupleMass
import all TiltedIsing.Impl.Reference.PositionTorusConnectedBudget
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The positive ordinary orders have a depth-uniform pretrim
Lipschitz estimate on the actual torus rows. -/
theorem selectedWardOrdinaryPositive_pretrimDifference_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels)
        (a A : ℝ), 0 ≤ a → a+4*Real.sqrt Γ ≤ A →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ l, IsFiniteMeasure (U 0 l).variation) → (∀ l, IsFiniteMeasure (V 0 l).variation) →
      let price l := nativeJetMass T κ A R R (labels.directions 0 l)
      let e l := max (price l (U 0 l)) (price l (V 0 l))
      let d l := price l (U 0 l-V 0 l)
      ENNReal.ofReal θ*(∑' l, e l) ≤ 1/2 →
      let tor := wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L)
      ENNReal.ofReal (4/R^2) * (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0, ∑' K,
        let l : WardOrdinaryPretrimLabel labels := .inr ⟨n+1,nativePositionRootedTuple h p,K⟩
        ENNReal.ofReal ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*
          R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor U l-tor V l).variation) ≤
        160 * ∑' l, d l := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  let θ := 2*(B/Γ)
  have hθ : 0 < θ := by dsimp only [θ]; positivity [zero_lt_one.trans_le hΓ]
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ hcap I labels U V a A ha hReserve hDirs hU hV price e d hSmall tor
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hA : 0 ≤ A := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hReserve
  let M (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) := ENNReal.ofReal (4/R^2) *
    (∑' K, let l : WardOrdinaryPretrimLabel labels := .inr ⟨n+1,nativePositionRootedTuple h p,K⟩
      ENNReal.ofReal ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*
        R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l))) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor U l-tor V l).variation)
  have hM (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :
      M n h p ≤ 4*(8*e h)*ENNReal.ofReal θ^(n+1) *
        (∑ l : Fin (n+1), ∏ k, if k = l then d (p k) else e (p k)) +
        4*(8*d h)*ENNReal.ofReal θ^(n+1)*(∏ k, e (p k)) := by
    let r := n+1
    let q : NativePositionShellTuple I 0 r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector 0 l).val
    let keep : Fin (0 : Fin 2).val ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective 0 r)
    let factor : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    let vol := ENNReal.ofReal (4/R^2)
    let X (k : Fin (r+1)) (Z : VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂Z.variation
    let w (K : NativePositionRetainedSubset f β) :=
      ENNReal.ofReal ((a*Real.sqrt R)^K.degree*R^(ordinaryJetOrder (K.directions dirs))) *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(
            nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryT D g j L) U q K -
            nativePositionOrdinaryTupleRows labels (nativePositionShellGeometryT D g j L) V q K).variation
    let replace (l k : Fin (r+1)) :=
      if k = l then U _ (q k)-V _ (q k) else if k < l then U _ (q k) else V _ (q k)
    have hSources : (0 : ℕ) = ∑ l, src l := by
      simpa only [Fin.val_zero, Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keep
    have hIn (Y : NativePositionWords labels) (hY : ∀ l, IsFiniteMeasure (Y 0 l).variation)
        (l : Fin (r+1)) : IsFiniteMeasure (Y _ (q l)).variation :=
      Fin.cases (hY h) (fun k => hY (p k)) l
    letI := hIn U hU
    letI := hIn V hV
    have hDir (l : Fin (r+1)) (k : Fin (f l)) : (dirs l k).length ≤ 2 := by
      revert k
      exact Fin.cases (hDirs h) (fun k => hDirs (p k)) l
    have hEven (l : Fin (r+1)) : Even (f l) := labels.even _ (q l)
    have hTupleRows := (hTuple i g j hz hL κ hκ hcap β (Nat.succ_pos n) 0 dirs hDir hEven keep
      (fun _ => 1) factor a A ha hReserve).2 (fun l => U _ (q l)) (fun l => V _ (q l))
    let cost :=
      (‖factor*(r.factorial : ℂ)⁻¹ * ∏ l : Fin (r+1), (1 : ℂ)^(f l/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ l, f l)*R^(∑ l, ordinaryJetOrder (dirs l))/R^(2*r))) *
      ENNReal.ofReal (((r-1).factorial : ℝ)/4^(r+1)*(B/Γ)^r*A^(∑ l, f l))
    have hKeep : (⇑keep : Fin 0 → Σ l, Fin (src l)) = nativePositionTupleSource :=
      funext fun x => x.elim0
    have hSub : (∑' K, w K) ≤ (∑ l, ∏ k, X k (replace l k))*cost := by
      rw [hKeep] at hTupleRows
      simpa only [w, nativePositionOrdinaryTupleRows, factor, cost, X, replace, Pi.smul_def] using hTupleRows
    have hAll : M n h p ≤ vol*((∑ l, ∏ k, X k (replace l k))*cost) := by
      exact mul_le_mul' le_rfl ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective w).trans hSub)
    have hFac : ‖factor‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [factor, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    let E := Fin.cons (α := fun _ : Fin (r+1) => ℝ≥0∞) (e h) (fun i => e (p i))
    let D' := Fin.cons (α := fun _ : Fin (r+1) => ℝ≥0∞) (d h) (fun i => d (p i))
    have hGeo (l : Fin (r+1)) :
        vol*((∏ k, X k (replace l k))*cost) ≤
        32*ENNReal.ofReal θ^r*(∏ k, if k = l then D' k else E k) := by
      have hScale := positionTorusTuple_geometricWeight_le (m := 0) (Nat.succ_pos n)
        f (fun i => ordinaryJetOrder (dirs i)) src hSources R A (B/Γ) hR hA
        (div_nonneg hB.le (zero_le_one.trans hΓ)) (fun _ => 1) factor 1 (fun k => X k (replace l k))
      let p' (k : Fin (r+1)) := ENNReal.ofReal
        (A^(f k)*(Real.sqrt R)^(f k)*R^(ordinaryJetOrder (dirs k)+src k)/R^2) * X k (replace l k)
      have hGeom : vol*((∏ k, X k (replace l k))*cost) ≤
          32*‖factor‖ₑ*ENNReal.ofReal θ^r*(∏ k, p' k) := by
        calc
          _ ≤ 8*(vol*((∏ k, X k (replace l k))*cost)) := le_mul_of_one_le_left' (by norm_num)
          _ = (∏ k, X k (replace l k))*(8*1*(vol*cost)) := by simp only [mul_one]; ac_rfl
          _ ≤ _ := by simpa only [vol, cost, p', θ, pow_zero, mul_one, one_mul, one_pow, enorm_one] using hScale
      have hPrices (k : Fin (r+1)) : p' k ≤ if k = l then D' k else E k := by
        refine Fin.cases (motive := fun k => p' k ≤ if k = l then D' k else E k) ?_ (fun k => ?_) k
        · change price h (if (0 : Fin (r+1)) = l then U 0 h-V 0 h
              else if 0 < l then U 0 h else V 0 h) ≤ if (0 : Fin (r+1)) = l then d h else e h
          split
          · exact le_rfl
          · split
            · exact le_max_left _ _
            · exact le_max_right _ _
        · change price (p k) (if k.succ = l then U 0 (p k)-V 0 (p k)
              else if k.succ < l then U 0 (p k) else V 0 (p k)) ≤
            if k.succ = l then d (p k) else e (p k)
          split
          · exact le_rfl
          · split
            · exact le_max_left _ _
            · exact le_max_right _ _
      have hProd := Finset.prod_le_prod (s := Finset.univ) fun k _ => hPrices k
      exact hGeom.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFac) le_rfl) hProd).trans_eq
        (by rw [mul_one]))
    refine hAll.trans ?_
    conv_lhs => rw [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ => hGeo l).trans_eq ?_
    dsimp only [D', E]
    rw [← Finset.mul_sum, nativeSquareRooted_telescope_split]
    simp only [mul_add, r, show (32 : ℝ≥0∞) = 4*8 by norm_num]
    congr 1 <;> ac_rfl
  have hBound := (nativeSquareRootedConnected_mass_le_of_tupleRows e d e d (ENNReal.ofReal θ) 8 hSmall
    (fun _ _ _ => 0) M (fun _ _ _ => zero_le) hM).2
  conv_lhs => simp only [← ENNReal.tsum_mul_left]
  dsimp only [M] at hBound
  simp only [← ENNReal.tsum_mul_left] at hBound
  refine hBound.trans ?_
  let E := ∑' l, e l
  let Δ := ∑' l, d l
  simp only [ENNReal.tsum_mul_left]
  change 8*(32*ENNReal.ofReal θ*E*Δ + 8*ENNReal.ofReal θ*E*Δ) ≤ 160*Δ
  calc
    _ = (8*(32+8))*(ENNReal.ofReal θ*E)*Δ := by simp only [mul_add, add_mul]; ac_rfl
    _ ≤ _ := (mul_le_mul' (mul_le_mul' le_rfl hSmall) le_rfl).trans_eq (by
      rw [show (8*(32+8) : ℝ≥0∞) = 160*2 by norm_num, one_div]
      calc
        _ = (2*(2 : ℝ≥0∞)⁻¹)*(160*Δ) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul])

end TiltedIsing.Impl.RG.Weak51.WardMerger
