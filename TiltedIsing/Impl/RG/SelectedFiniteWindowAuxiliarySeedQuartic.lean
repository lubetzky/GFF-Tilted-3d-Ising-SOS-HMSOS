-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedFieldUnits
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSummability
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftInversion
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import Mathlib.Analysis.Normed.Group.Tannery
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
public import TiltedIsing.Impl.Reference.C3QuarticPinnedOrder
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import all TiltedIsing.Impl.Reference.C3QuarticPinnedOrder
import TiltedIsing.Impl.Reference.C3QuarticPlanePair

/-! # The lifted auxiliary seed in the signed quartic test -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem quarticFourierPhase_translate_of_balance (T : ℝ) (n : ℤ × ℤ)
    (ε : Fin 4 → Bool) (h : (∑ i, if ε i then (1 : ℂ) else -1) = 0)
    (x : Pos 4 0) (a : ℝ × ℝ) :
    packet7C3QuarticFourierPhase T n ε (fun i => x i + a) = packet7C3QuarticFourierPhase T n ε x := by
  let phase := referenceDensityTorusRawFourierPhase T n
  let sign (i : Fin 4) := if ε i then (1 : ℂ) else -1
  have he (i : Fin 4) :
      phase (if ε i then x (.inl i) + a else -(x (.inl i) + a)) =
        phase (if ε i then x (.inl i) else -x (.inl i)) + sign i * phase a := by
    by_cases hi : ε i <;>
      simp [hi, sign, phase, add_comm, quarticRawPhase_add, quarticRawPhase_neg]
  change (∏ i : Fin 4, Complex.exp (phase
    (if ε i then x (.inl i) + a else -(x (.inl i) + a)))) = _
  simp only [he, Complex.exp_add]
  have hProd : (∏ i : Fin 4, Complex.exp (sign i * phase a)) = 1 := by
    rw [← Complex.exp_sum, ← Finset.sum_mul, show (∑ i, sign i) = 0 from h,
      zero_mul, Complex.exp_zero]
  rw [Finset.prod_mul_distrib, hProd, mul_one]
  rfl

/-- One auxiliary seed order at the common quartic mode is the signed
pinned test of that order's actual lifted plane measure. -/
theorem finiteWindowSeedCoeff_quartic_eq_pinned
    (w : Window) {B : ℝ} (hB : 0 < B) (r : ℕ) (n : ℤ × ℤ)
    (hn : n ∈ irModes (packet7InitialRadius w.D) B)
    (hμ : ∀ β : Fin 4 → Bool × Bool, IsFiniteMeasure (lift w r Fin.elim0 β (.inl 0)).plane.variation) :
    let c := packet7InitialRadius w.D
    let S := packet7C3QuarticSupport c B n hn
    (B : ℂ)^6 * seedCoeff w B r S =
      ∑ β : Fin 4 → Bool × Bool,
        (∏ i, if (β i).2 then (-1 : ℂ) else 1) *
          packet7C3QuarticPinnedTest c B B n hn β
            (lift w r Fin.elim0 β (.inl 0)).plane := by
  classical
  intro c S
  let I := Ioc (-(B/2)) (B/2)
  let μ (β : Fin 4 → Bool × Bool) := (lift w r Fin.elim0 β (.inl 0)).plane
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hCard : S.card = 4 := packet7C3QuarticSupport_card c B n hn
  have hExpand (U : Finset (Fin (4*irDim c B))) {f : ℕ} (hf : U.card = f) (hp : 0 < f) :
      seedCoeff w B r U = ∑ β : Fin f → Bool × Bool, ∫ y in I, ∫ z in I, ∫ᵛ x,
        (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + (y,z))).prod) U
          ∂[L; (lift w r Fin.elim0 β (.inl ⟨0,hp⟩)).plane] := by
    subst f
    rw [seedCoeff, dite_eq_left hp]
  have hArea : volume.real I = B := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hExpand S hCard (by decide), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  let sign := ∏ i, if (β i).2 then (-1 : ℂ) else 1
  have hs : sign * sign = 1 := by
    dsimp only [sign]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by cases (β i).2 <;> norm_num
  let coeff := packet7C3QuarticLabelSign c B n hn β
  let phase := packet7C3QuarticFourierPhase B n (fun i => (β i).2)
  have hProbe (x : Pos 4 0) (a : ℝ × ℝ) :
      (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + a)).prod) S =
        ((B : ℂ)^8)⁻¹ * sign * coeff * phase x := by
    have h := congrArg ((basis _).coord S)
      (finiteWindow_seedFieldWord_eq_scaledOccurrenceJets c B 1 hB one_pos 1 β
        (fun i => x (.inl i) + a))
    simp only [one_mul, one_smul, nativeOrdinaryOccurrenceJet_nil, Complex.ofReal_one, one_pow,
      inv_one, one_mul, map_smul, smul_eq_mul] at h
    rw [packet7C3RetainedPositionProbe_quartic c B B 1 n hn β (fun i => x i + a)] at h
    change (1⁻¹ * ((B : ℂ)^2)⁻¹)^4 * (coeff * phase (fun i => x i + a)) =
      sign * (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + a)).prod) S at h
    have hTranslation : coeff * phase (fun i => x i + a) = coeff * phase x := by
      rcases packet7C3QuarticLabelSign_zero_or_balanced c B n hn β with hZ | hBal
      · simp [coeff,hZ]
      · dsimp only [phase]
        rw [quarticFourierPhase_translate_of_balance B n _ hBal]
    rw [hTranslation, inv_one, one_mul, ← inv_pow, ← pow_mul] at h
    calc
      _ = sign * (sign * _) := by rw [← mul_assoc,hs,one_mul]
      _ = _ := by rw [← h]; ring
  have hIntegral (a : ℝ × ℝ) :
      (∫ᵛ x, (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + a)).prod) S
        ∂[L; μ β]) =
        (((B : ℂ)^8)⁻¹ * sign * coeff) * (∫ᵛ x, phase x ∂[L; μ β]) := by
    simp_rw [hProbe]
    letI : IsFiniteMeasure (μ β).variation := hμ β
    have hInt : (μ β).Integrable phase :=
      Integrable.of_bound (quarticPhase_continuous B n _).aestronglyMeasurable 1
        (ae_of_all _ fun x => (quarticPhase_norm B n _ x).le)
    exact referenceUV_pair_const_mul (μ β) phase hInt _
  change (B : ℂ)^6 * (∫ y in I, ∫ z in I, ∫ᵛ x,
    (basis _).repr ((List.ofFn fun i => field c B (β i) (x (.inl i) + (y,z))).prod) S
      ∂[L; μ β]) = sign * packet7C3QuarticPinnedTest c B B n hn β (μ β)
  simp only [hIntegral, setIntegral_const, hArea, Complex.real_smul, packet7C3QuarticPinnedTest,
    coeff, phase, L]
  field_simp [Complex.ofReal_ne_zero.mpr hB.ne']

/-- The fixed-window auxiliary seed quartic converges by dominated
convergence of its signed pinned tests. -/
theorem finiteWindowSeed_quartic_tendsto_of_orderVariation
    (w : Window) (g : ℝ) (M : ℕ → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hSeries : Summable fun r : ℕ => |g|^(r+1) * M r)
    (hMass : ∀ (r : ℕ) (β : Fin 4 → Bool × Bool),
      (lift w (r+1) Fin.elim0 β (.inl 0)).plane.variation univ ≤ ENNReal.ofReal (M r))
    (hSeed : ∀ B : ℝ, ∀ S : Finset (Fin (4*irDim (packet7InitialRadius w.D) B)),
      Summable fun r : ℕ => (g : ℂ)^r * seedCoeff w B r S) :
    ∃ q : ℂ, Tendsto (fun B : ℝ => (finiteLocalValues (packet7InitialRadius w.D)
      B (ordinary w g 0 B)).quartic) atTop (𝓝 q) := by
  classical
  let c := packet7InitialRadius w.D
  let n : ℤ × ℤ := (0,0)
  have hModes := wardKinetic_mode_eventually c (packet7InitialRadius_pos w.D) n
  obtain ⟨B₀,h₀⟩ := hModes.exists
  let A := ContinuousLinearMap.mul ℝ ℂ
  let μ (r : ℕ) (β : Fin 4 → Bool × Bool) := (lift w (r+1) Fin.elim0 β (.inl 0)).plane
  let sign (β : Fin 4 → Bool × Bool) :=
    (∏ i, if (β i).2 then (-1 : ℂ) else 1) * packet7C3QuarticLabelSign c B₀ n h₀ β
  let φ (B : ℝ) (β : Fin 4 → Bool × Bool) := packet7C3QuarticFourierPhase B n (fun i => (β i).2)
  let F (B : ℝ) (r : ℕ) :=
    (g : ℂ)^(r+1) * ∑ β, sign β * ∫ᵛ x, φ B β x ∂[A; μ r β]
  let q (r : ℕ) := (g : ℂ)^(r+1) * ∑ β, sign β * μ r β univ
  letI finite (r : ℕ) (β : Fin 4 → Bool × Bool) : IsFiniteMeasure (μ r β).variation :=
    ⟨(hMass r β).trans_lt ENNReal.ofReal_lt_top⟩
  have hLimit (r : ℕ) : Tendsto (fun B => F B r) atTop (𝓝 (q r)) := by
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro β _
    apply Tendsto.const_mul
    exact packet7C3QuarticPhase_pair_tendsto_mass id tendsto_id n (fun i => (β i).2)
      (fun _ => μ r β) (μ r β) (.of_forall fun _ => finite r β)
      (by simpa only [VectorMeasure.etvDist_self] using
        (show Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0) from tendsto_const_nhds))
  let C := ∑ β : Fin 4 → Bool × Bool, ‖sign β‖ * ‖A‖
  have hDom : ∀ᶠ B : ℝ in atTop, ∀ r, ‖F B r‖ ≤ C * (|g|^(r+1) * M r) := by
    refine .of_forall fun B r => ?_
    have hTerm (β : Fin 4 → Bool × Bool) :
        ‖∫ᵛ x, φ B β x ∂[A; μ r β]‖ ≤ ‖A‖ * M r := by
      have hReal : (μ r β).variation.real univ ≤ M r := by
        simpa only [Measure.real, ENNReal.toReal_ofReal (hM r)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass r β)
      refine (VectorMeasure.norm_integral_le_of_norm_le_const
        (ae_of_all _ fun x => (quarticPhase_norm B n (fun i => (β i).2) x).le)).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hReal (norm_nonneg _)
    have hSum : ‖∑ β, sign β * ∫ᵛ x, φ B β x ∂[A; μ r β]‖ ≤ C * M r := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun β _ => by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hTerm β) (norm_nonneg _)
    calc
      ‖F B r‖ ≤ |g|^(r+1) * (C * M r) := by
        unfold F
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hSum (pow_nonneg (abs_nonneg g) _)
      _ = _ := by ring
  refine ⟨∑' r, q r, (tendsto_tsum_of_dominated_convergence (hSeries.mul_left C) hLimit hDom).congr' ?_⟩
  filter_upwards [hModes,eventually_gt_atTop (0 : ℝ)] with B hn hB
  let S := packet7C3QuarticSupport c B n hn
  let f (r : ℕ) := (g : ℂ)^r * seedCoeff w B r S
  have hZero : f 0 = 0 := by
    have hCard : S.card = 4 := packet7C3QuarticSupport_card c B n hn
    have hPos : 0 < S.card := by omega
    simp only [f,pow_zero,one_mul,seedCoeff,dite_eq_left hPos, lift,
      referenceUV_symmetrizeCoefficient, ordered_zero_of_positiveDegree hPos, map_zero, treeLift,
      VectorMeasure.withDensity_zero_vectorMeasure, VectorMeasure.map_zero,
      Finset.sum_const_zero, smul_zero, VectorMeasure.integral_zero_vectorMeasure, integral_zero]
  have hCoord : (basis _).repr (ordinary w g 0 B) S = ∑' r, f r := by
    simp [ordinary, seed, f, Module.Basis.repr_self, Finsupp.single_apply]
  change _ = quarticKernel c B (ordinary w g 0 B)
  rw [quarticKernel,dite_eq_left hn]
  change _ = (B : ℂ)^6 * (basis _).repr (ordinary w g 0 B) S
  rw [hCoord, tsum_eq_zero_add' (f := f) ((summable_nat_add_iff 1).mpr (hSeed B S)), hZero, zero_add,
    ← tsum_mul_left]
  apply tsum_congr
  intro r
  rw [show (B : ℂ)^6 * f (r+1) = (g : ℂ)^(r+1) * ((B : ℂ)^6 * seedCoeff w B (r+1) S) by
    dsimp only [f]; ring, finiteWindowSeedCoeff_quartic_eq_pinned w hB (r+1) n hn (finite r)]
  simp only [F,sign,φ,μ,A,packet7C3QuarticPinnedTest,
    packet7C3QuarticLabelSign_eq (packet7InitialRadius w.D) B c B₀ n n hn h₀,mul_assoc]

/-- The selected compact seed price gives the depth-zero quartic limit
on the same coupling disc as the signed seed sum. -/
theorem selectedFiniteWindowSeed_quartic_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∃ q : ℂ, Tendsto (fun B : ℝ => (finiteLocalValues (packet7InitialRadius w.D)
          B (ordinary w g 0 B)).quartic) atTop (𝓝 q) := by
  obtain ⟨dV,hdV,HV⟩ := selectedFiniteWindowAuxiliarySeed_variationPrice P
  obtain ⟨dS,hdS,HS⟩ := selectedFiniteWindowAuxiliarySeed_summable P
  refine ⟨min dV dS,lt_min hdV hdS,?_⟩
  intro i g hg
  obtain ⟨R,hR,hRatio,M,HV⟩ := HV i g (hg.trans_le (min_le_left ..))
  let price (r : ℕ) : ℝ := (M 2 : ℝ) / R^(r+1)
  have hPrice (r : ℕ) : 0 ≤ price r := div_nonneg (M 2).coe_nonneg (pow_nonneg hR.le _)
  have hSeries : Summable fun r : ℕ => |g|^(r+1) * price r := by
    have h := summable_geometric_of_lt_one (div_nonneg (abs_nonneg g) hR.le) hRatio
    exact (h.mul_left (M 2 : ℝ)).comp_injective Nat.succ_injective |>.congr (fun r => by
      dsimp only [price,Function.comp_apply,Nat.succ_eq_add_one]
      rw [div_pow]
      ring)
  filter_upwards [HV,HS i g (hg.trans_le (min_le_right ..))] with L hV hS
  intro hL
  filter_upwards [hV hL,hS hL] with N hV hS
  intro w
  exact finiteWindowSeed_quartic_tendsto_of_orderVariation w g price hPrice hSeries
    (fun r β => hV 2 (r+1) (by decide) (Nat.succ_pos r) β (.inl 0)) hS

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
