-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import TiltedIsing.Impl.RG.FirstSourcesBanachSeries
import all TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalLog
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! # Native terminal vacuum on the bounded active array -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeActiveVacuumNormedRing (n : ℕ) : NormedRing (Algebra n) :=
  FirstSourceGaussianBanach.externalRing n

local instance nativeActiveVacuumNormedAlgebra (n : ℕ) : NormedAlgebra ℂ (Algebra n) :=
  FirstSourceGaussianBanach.externalAlgebra n

local instance nativeActiveVacuumNormedSpace (n : ℕ) : NormedSpace ℂ (Algebra n) :=
  (FirstSourceGaussianBanach.externalAlgebra n).toNormedSpace

local instance nativeActiveVacuumTopologicalRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance nativeActiveVacuumTopologicalAdd (n : ℕ) : IsTopologicalAddGroup (Algebra n) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _ (nativeActiveVacuumTopologicalRing n)

local instance nativeActiveVacuumContinuousSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

local instance nativeActiveVacuumScalarNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

local instance nativeActiveVacuumRestrictionNorm (m : ℕ) :
    Norm (Algebra (m + 2) →L[ℂ] Algebra m) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- The scalar Gaussian expectation on the terminal active array. -/
def physicalT3NativeActiveVacuumFunctional {m : ℕ} (g : Fin m → ℂ) :
    Algebra (m + 2) →ₗ[ℂ] ℂ :=
  (gaussianCovarianceFunctional (Matrix.diagonal g)).comp
    (ExteriorAlgebra.map (lastModeGridRestriction (Fin.castAdd 2))).toLinearMap

private theorem nativeActiveVacuum_eq_rescale
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes)
    (hC : ∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) →
      physicalT3TerminalCovariance G A J (u J).1 selected i i = 0)
    (X : Algebra G.modes) :
    let z := KernelChart.z (u J).1
    let a := (1 + z)^(-(1/2 : ℂ))
    let C := physicalT3TerminalCovariance G A J (u J).1 selected
    let t := (Real.sqrt (T.scale : ℝ) : ℂ)
    let P := (diracScalarGeneratorMap t id id).comp
      ((lastModeGridRestriction E).comp (diracScalarGeneratorMap a id id))
    let g i := C (E (Fin.castAdd 2 i)) (E (Fin.castAdd 2 i)) / (T.scale : ℂ)
    nativeVacuumCovariance a C X = physicalT3NativeActiveVacuumFunctional g (ExteriorAlgebra.map P X) := by
  intro z a C t P g
  let v i := C i i
  have hD : C = Matrix.diagonal v := by
    dsimp only [C, physicalT3TerminalCovariance, v]
    simp only [Matrix.diagonal_apply_eq]
  have ht : t^2 = (T.scale : ℂ) := by
    dsimp only [t]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hN : (T.scale : ℂ) ≠ 0 := by exact_mod_cast T.scale.ne_zero
  have hscale i : t ^ 2 * g i = v (E (Fin.castAdd 2 i)) := by
    rw [ht]
    dsimp only [g, v]
    field_simp
  let F := ExteriorAlgebra.map (diracScalarGeneratorMap a id id) X
  have h := congrArg (grassmannScalarPart 2)
    (lastMode_terminalSelectedMoment_rescale E v hC t g hscale F)
  rw [physicalTorusShellMoment_scalar, physicalTorusShellMoment_scalar,
    ExteriorAlgebra.map_id, AlgHom.id_apply, ← hD, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    LinearMap.comp_assoc] at h
  rw [nativeVacuumCovariance, ← LinearMap.congr_fun
    (gaussianCovarianceFunctional_scalar_change (a^2 • C) C a rfl) X]
  simp only [physicalT3NativeActiveVacuumFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, P, ← LinearMap.comp_assoc]
  exact h

/-- Each signed terminal vacuum order uses only the active contraction,
with the original field normalization and the covariance divided by N. -/
theorem physicalT3_nativeTerminalVacuumOrder_eq_active
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
    {m : ℕ} (E : Fin (m + 2) ↪ Fin G.modes)
    (hC : ∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) →
      physicalT3TerminalCovariance G A J (u J).1 selected i i = 0)
    (r : ℕ) :
    let C := physicalT3TerminalCovariance G A J (u J).1 selected
    let g i := C (E (Fin.castAdd 2 i)) (E (Fin.castAdd 2 i)) / (T.scale : ℂ)
    let V := physicalT3NativeTerminalPrepared G A u J UV E
    physicalT3NativeTerminalVacuumOrder G A u J selected UV r =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (physicalT3NativeActiveVacuumFunctional g) V) r := by
  intro C g V
  unfold physicalT3NativeTerminalVacuumOrder nativeVacuumOrder
  apply congrArg (fun f => firstSourceOrdinaryLogCoefficient f r)
  apply PowerSeries.ext
  intro n
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  congr 1
  rw [nativeActiveVacuum_eq_rescale G A u J selected E hC]
  dsimp only [V, physicalT3NativeTerminalPrepared, nativeVacuumInput]
  rw [map_pow]

private theorem native_geometric_tail_mass {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Summable (fun n : ℕ => if n = 0 then 0 else x ^ n) ∧
      (∑' n : ℕ, if n = 0 then 0 else x ^ n) ≤ 2 * x := by
  have hx₁ : x < 1 := hx'.trans_lt (by norm_num)
  have hs : Summable (fun n : ℕ => if n = 0 then 0 else x ^ n) :=
    (summable_geometric_of_lt_one hx hx₁).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity)
      (fun n => by
        split_ifs
        · positivity
        · exact le_rfl)
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, ite_eq_left rfl, zero_add]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hx hx₁]
  have hi : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hx₁)]
    linarith
  exact (mul_le_mul_of_nonneg_right hi hx).trans_eq (by ring)

private theorem nativeOrdinaryLog_mass_le (f : PowerSeries ℂ)
    (h₀ : PowerSeries.constantCoeff (f - 1) = 0)
    (hf : Summable (fun n => ‖PowerSeries.coeff n (f - 1)‖))
    (hp' : (∑' n, ‖PowerSeries.coeff n (f - 1)‖) ≤ 1 / 2) :
    let a n := firstSourceOrdinaryLogCoefficient f n
    Summable (fun n => ‖a n‖) ∧ (∑' n, ‖a n‖) ≤
      2 * ∑' n, ‖PowerSeries.coeff n (f - 1)‖ := by
  intro a
  let p := ∑' n, ‖PowerSeries.coeff n (f - 1)‖
  have hp : 0 ≤ p := tsum_nonneg fun _ => norm_nonneg _
  obtain ⟨hpsum, hpt⟩ := native_geometric_tail_mass hp hp'
  let g (r n : ℕ) : ℝ :=
    ‖((((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) • PowerSeries.coeff n ((f - 1) ^ r))‖
  have hfactor (r : ℕ) : ‖((-1 : ℂ) ^ (r - 1)) / (r : ℂ)‖ ≤ 1 := by
    simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · exact div_le_one_of_le₀ (by exact_mod_cast hr) (Nat.cast_nonneg _)
  have hrow (r : ℕ) : Summable (g r) := by
    simpa only [g, norm_smul] using
      ((firstSourceBanachSeries_pow (f - 1) hf r).1.mul_left
        ‖((-1 : ℂ) ^ (r - 1)) / (r : ℂ)‖)
  have hrow_le (r : ℕ) : (∑' n, g r n) ≤ if r = 0 then 0 else p ^ r := by
    by_cases hr : r = 0
    · subst r
      simp [g]
    · rw [ite_eq_right hr]
      calc
        _ ≤ ∑' n, ‖PowerSeries.coeff n ((f - 1) ^ r)‖ :=
          (hrow r).tsum_le_tsum
            (fun n => by
              simpa only [g, norm_smul, one_mul] using mul_le_mul_of_nonneg_right
                (hfactor r) (norm_nonneg (PowerSeries.coeff n ((f - 1) ^ r))))
            (firstSourceBanachSeries_pow (f - 1) hf r).1
        _ ≤ _ := firstSourceBanachSeries_pow_norm_le (f - 1) hf r
  have hrows := hpsum.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hrow_le
  have hsum : Summable (fun t : ℕ × ℕ => g t.1 t.2) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow, hrows⟩
  have hcols := (summable_prod_of_nonneg (fun t : ℕ × ℕ =>
    show 0 ≤ g t.2 t.1 from norm_nonneg _)).mp hsum.prod_symm
  have habs (n : ℕ) : ‖a n‖ ≤ ∑' r, g r n := by
    refine (norm_sum_le _ _).trans ?_
    rw [tsum_eq_sum (s := (Finset.range (n + 1)).erase 0)]
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp [g]
    · have hnr : n < r := by
        by_contra! hnr
        exact hr (Finset.mem_erase.mpr ⟨hrpos.ne', Finset.mem_range.mpr (by omega)⟩)
      have hz := firstSource_normalized_high_power f (by
        simpa only [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, sub_eq_zero]
          using h₀) n r hnr
      simp only [g, hz, smul_zero, norm_zero]
  have ha := hcols.2.of_nonneg_of_le (fun _ => norm_nonneg _) habs
  refine ⟨ha, (ha.tsum_le_tsum habs hcols.2).trans ?_⟩
  have hSwap : (∑' r, ∑' n, g r n) = ∑' n, ∑' r, g r n :=
    (Summable.tsum_comm (f := g) hsum).symm
  rw [← hSwap]
  calc
    _ ≤ ∑' r : ℕ, if r = 0 then 0 else p ^ r := hrows.tsum_le_tsum hrow_le hpsum
    _ ≤ 2 * p := hpt

private theorem nativeMomentLog_mass_le {d : ℕ}
    (L : Algebra d →L[ℂ] ℂ) (hL : L 1 = 1) (U : Algebra d) (K : ℝ)
    (hK : 1 ≤ K) (hop : ∀ X, ‖L X‖ ≤ K * ‖X‖)
    (hU : ‖U‖ ≤ 1 / (4 * K)) :
    let a n := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries L.toLinearMap U) n
    Summable (fun n => ‖a n‖) ∧ (∑' n, ‖a n‖) ≤ 4 * K * ‖U‖ := by
  intro a
  let f := firstSourceExternalMomentSeries L.toLinearMap U
  let q := K * ‖U‖
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hq : 0 ≤ q := mul_nonneg hK₀.le (norm_nonneg _)
  have hq' : q ≤ 1 / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp hU
    dsimp only [q]
    linarith
  have h₀ : PowerSeries.constantCoeff (f - 1) = 0 := by
    simp [f, ← PowerSeries.coeff_zero_eq_constantCoeff, firstSourceExternalMomentSeries, hL]
  have hcoeff (n : ℕ) :
      ‖PowerSeries.coeff n (f - 1)‖ ≤ if n = 0 then 0 else q ^ n := by
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, h₀]
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, map_sub, PowerSeries.coeff_one, sub_zero,
        f, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, norm_smul, norm_inv,
        Complex.norm_natCast, ContinuousLinearMap.coe_coe]
      have hfac : ((n + 1).factorial : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1))
      calc
        _ ≤ ‖L (U ^ (n + 1))‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        _ ≤ K * ‖U‖ ^ (n + 1) :=
          (hop _).trans (mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos n)) hK₀.le)
        _ ≤ q ^ (n + 1) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by omega)) (by positivity)
  obtain ⟨hqsum, hqt⟩ := native_geometric_tail_mass hq (hq'.trans (by norm_num))
  have hf := hqsum.of_nonneg_of_le (fun _ => norm_nonneg _) hcoeff
  have hpq : (∑' n, ‖PowerSeries.coeff n (f - 1)‖) ≤ 2 * q :=
    (hf.tsum_le_tsum hcoeff hqsum).trans hqt
  obtain ⟨ha, hmass⟩ := nativeOrdinaryLog_mass_le f h₀ hf (by linarith)
  exact ⟨ha, hmass.trans (by dsimp only [q] at hpq; linarith)⟩

/-- The absolute mass of the signed terminal vacuum orders is linear in
the prepared norm on the same bounded native active array. -/
theorem physicalT3_nativeTerminalVacuum_mass_le_of_prepared
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ m ≤ b, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
      (E : Fin (m + 2) ↪ Fin G.modes),
      let Q := physicalT3TerminalCovariance G A J (u J).1 selected
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → Q i i = 0) →
      (∀ i, ‖Q (E (Fin.castAdd 2 i)) (E (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ B) →
      let V := physicalT3NativeTerminalPrepared G A u J UV E
      let a r := physicalT3NativeTerminalVacuumOrder G A u J selected UV r
      ‖V‖ ≤ η →
      Summable (fun r => ‖a r‖) ∧ (∑' r, ‖a r‖) ≤ C * ‖V‖ := by
  have fixed (m : ℕ) :
      ∃ K > (0 : ℝ), ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ X : Algebra (m+2), ‖physicalT3NativeActiveVacuumFunctional g X‖ ≤ K * ‖X‖ := by
    let ξ := lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2))
    let ψ := lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))
    obtain ⟨D, hD, hmoment⟩ := lastMode_terminalPartialMoment_bound ξ ψ B hB
    let L := (grassmannScalarPart 2).toContinuousLinearMap
    refine ⟨max 1 ‖L‖ * D, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hD, ?_⟩
    intro g hg X
    change ‖gaussianCovarianceFunctional (Matrix.diagonal g) (ExteriorAlgebra.map ξ X)‖ ≤ _
    rw [← physicalTorusShellMoment_scalar (Matrix.diagonal g) ξ ψ X, mul_assoc]
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hmoment g hg X) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hD.le (norm_nonneg _))))
  choose K hK hbound using fixed
  let C := max 1 (∑ m ∈ Finset.range (b+1), K m)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨1/(4*C), 4*C, by positivity, by positivity, ?_⟩
  intro m hm T G A u J selected UV E Q hs hg V a hV
  let g i := Q (E (Fin.castAdd 2 i)) (E (Fin.castAdd 2 i)) / (T.scale : ℂ)
  let L := (physicalT3NativeActiveVacuumFunctional g).toContinuousLinearMap
  have hL : L 1 = 1 := by
    change gaussianCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.map (lastModeGridRestriction (Fin.castAdd 2)) 1) = 1
    rw [map_one]
    simpa using gaussianCovarianceFunctional_pairWord (Matrix.diagonal g) (r := 0) Fin.elim0 Fin.elim0
  have hKC : K m ≤ C := (Finset.single_le_sum (fun j _ => (hK j).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right _ _)
  have hb (X : Algebra (m + 2)) : ‖L X‖ ≤ C * ‖X‖ :=
    (hbound m g hg X).trans (mul_le_mul_of_nonneg_right hKC (norm_nonneg _))
  have he (r : ℕ) : a r = firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries L.toLinearMap V) r :=
    physicalT3_nativeTerminalVacuumOrder_eq_active G A u J selected UV E hs r
  simpa only [he] using nativeMomentLog_mass_le L hL V C hC hb hV

/-- Small prepared input gives absolute summability of the terminal
vacuum orders on the same native active array. -/
theorem physicalT3_nativeTerminalVacuum_summable_of_prepared
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η > (0 : ℝ), ∀ m ≤ b, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
      (E : Fin (m + 2) ↪ Fin G.modes),
      let C := physicalT3TerminalCovariance G A J (u J).1 selected
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → C i i = 0) →
      (∀ i, ‖C (E (Fin.castAdd 2 i)) (E (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ B) →
      ‖physicalT3NativeTerminalPrepared G A u J UV E‖ ≤ η →
      Summable (fun r => ‖physicalT3NativeTerminalVacuumOrder G A u J selected UV r‖) := by
  obtain ⟨η, C, hη, _, hmass⟩ := physicalT3_nativeTerminalVacuum_mass_le_of_prepared b B hB
  refine ⟨η, hη, ?_⟩
  intro m hm T G A u J selected UV E Q hs hg hV
  exact (hmass m hm G A u J selected UV E hs hg hV).1

/-- The terminal vacuum increment is a small logarithm on the actual
bounded native array. Its exponential multiplies the incoming
augmentation to give the physical stopped polynomial's augmentation. -/
theorem physicalT3_nativeTerminalVacuum_log_le_of_prepared
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ m ≤ b, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
      (E : Fin (m + 2) ↪ Fin G.modes),
      E ∘ Fin.natAdd m = selected →
      let Q := physicalT3TerminalCovariance G A J (u J).1 selected
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → Q i i = 0) →
      (∀ i, ‖Q (E (Fin.castAdd 2 i)) (E (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ B) →
      GrassmannEven UV →
      let μ := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J)
      μ ≠ 0 →
      let V := physicalT3NativeTerminalPrepared G A u J UV E
      ‖V‖ < η →
      let aug := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected UV)
      ∃ ℓ : ℂ, aug = μ * Complex.exp ℓ ∧ ‖ℓ‖ ≤ C * ‖V‖ := by
  obtain ⟨η, C, hη, hC, hlog⟩ := lastMode_terminalGaussian_log_of_boundedModes b B hB
  let P (m : ℕ) : Algebra (m + 2) →ₐ[ℂ] Algebra m :=
    ExteriorAlgebra.map (lastModeGridRestriction (Fin.castAdd 2))
  let L (m : ℕ) := (P m).toLinearMap.toContinuousLinearMap
  let K := 1 + ∑ m ∈ Finset.range (b+1), ‖L m‖
  have hL₀ (m : ℕ) : 0 ≤ ‖L m‖ :=
    ContinuousLinearMap.opNorm_nonneg (σ₁₂ := RingHom.id ℂ) (L m)
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun m _ => hL₀ m))
  refine ⟨η / K, C * K, div_pos hη hK, mul_pos hC hK, ?_⟩
  intro m hm T G A u J selected UV E hE Q hs hg he μ hμ V hV aug
  let g i := Q (E (Fin.castAdd 2 i)) (E (Fin.castAdd 2 i)) / (T.scale : ℂ)
  have hL : ‖L m‖ ≤ K := by
    have hsum := Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => hL₀ j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [K]
    linarith only [hsum]
  have hP : ‖P m V‖ ≤ K * ‖V‖ :=
    ((L m).le_opNorm V).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hread : ‖P m V‖ < η :=
    hP.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hV)
  let Z := gaussianCovarianceFunctional (Matrix.diagonal g) (NormedSpace.exp (P m V))
  obtain ⟨_, hExp, hsmall⟩ := hlog m hm g hg (P m V) hread
  change Complex.exp (Complex.log Z) = Z at hExp
  have hMoment := physicalT3_nativeStoppedInteraction_eq_activeMoment G A u J selected UV E
    hE hs he hμ
  have hScalar := congrArg (grassmannScalarPart 2) hMoment
  rw [map_smul, smul_eq_mul, physicalTorusShellMoment_scalar] at hScalar
  change _ = μ * gaussianCovarianceFunctional (Matrix.diagonal g) (P m (NormedSpace.exp V))
    at hScalar
  have hVnil : IsNilpotent V := by
    let Y := physicalT3RegularMoment G A u UV J
    let K := Matrix.diagonal fun i => -KernelChart.z (u J).1 *
      linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
    have hUnit : grassmannScalarPart G.modes (μ⁻¹ • Y) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hμ]
    have hW := (finiteVolume_exp_connectedInteraction _
      ((physicalT3_regularMoment_even_of_uvEven G A u UV he J).smul _) hUnit).1
    have hB : IsNilpotent (bilinearForm G.modes K) := ⟨_, bilinearForm_pow_eq_zero _⟩
    exact (((bilinearForm_even K).commute _).symm.isNilpotent_add hW hB).map (ExteriorAlgebra.map _)
  rw [firstBulkNormedExp_eq_nilpotentExp V hVnil, IsNilpotent.map_exp hVnil,
    ← firstBulkNormedExp_eq_nilpotentExp _ (hVnil.map (P m))] at hScalar
  have hAmt : aug = grassmannScalarPart 2 (physicalT3NativeStoppedInteraction G A u J selected UV) := by
    dsimp only [aug]
    rw [physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare,
      grassmannScalarPart_eq_augmentation]
    let f : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    let K := bilinearForm 2 (Matrix.diagonal fun w =>
      (T.scale : ℂ) * (physicalT3TerminalDenominator G A J (u J).1 (selected w) /
        (1 + KernelChart.z (u J).1)))
    let Y := physicalT3NativeStoppedInteraction G A u J selected UV
    change f (Y * IsNilpotent.exp K) = f Y
    have hNil : IsNilpotent K := ⟨_, bilinearForm_pow_eq_zero _⟩
    rw [map_mul, IsNilpotent.map_exp hNil, isNilpotent_iff_eq_zero.mp (hNil.map f),
      IsNilpotent.exp_zero, mul_one]
  refine ⟨Complex.log Z, hAmt.trans (hScalar.trans (congrArg (μ * ·) hExp.symm)), ?_⟩
  exact hsmall.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP hC.le)

end

end TiltedIsing.Impl.RG.Packet3
