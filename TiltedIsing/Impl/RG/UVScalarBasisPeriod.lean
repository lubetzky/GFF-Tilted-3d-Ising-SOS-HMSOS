-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVHigherScalarPeriod

public import TiltedIsing.Impl.RG.UVPositiveBasisControl
public import TiltedIsing.Impl.RG.UVMarkedScalarModes
public import TiltedIsing.Impl.RG.UVScalarBareFourier
import all TiltedIsing.Impl.RG.UVPositiveBasisControl
import all TiltedIsing.Impl.RG.UVPhysicalCoefficientGeometric
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-! # Actual centred scalar basis coefficients at fixed UV period -/

public section

open Filter Topology
open scoped ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The centred scalar basis words have one exponential rate across all admissible
periods for a fixed chart and UV band. The prefactor absorbs the restoration area and
the finite list of Gaussian inverses. -/
theorem packet9UV_scalarBasisControl_uniformInPeriod
    (D : AdaptedInfraredCutoffData) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ A > (0 : ℝ), ∀ {m : ℕ} {L : ℝ} (hL : 0 < L) (k : ℤ)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
    [Fact (0 < (packet7InitialRadius D / 2)*L)] (hT₁ : 1 ≤ (packet7InitialRadius D / 2)*L)
    (htop : ∀ M : ℕ, ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
    (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
    let E := ℂ × (Fin m → ℂ)
    let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod 0
    ∃ p : ℕ → FormalMultilinearSeries ℂ E ℂ,
      let p' M l := p M l - (p M l).compContinuousLinearMap (fun _ => drop)
      (∀ M l z, p M l (fun _ => z) = scalarPart
        (gmt20NativeRestrictModes (gmt20NativeUVRadius ((M : ℤ)+k+1)) c L
          (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L ((M : ℤ)+k+1))
            (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L ((M : ℤ)+k+1) +
              gmt20SignedUVSourceTerm P packet7C3UVProfile L ((M : ℤ)+k+1) J z.2)) l))) ∧
      (∃ C ≥ (0 : ℝ), ∀ᶠ M : ℕ in atTop,
        ∀ l (i : Fin l → Unit ⊕ Fin m), ‖p' M l (packet9UV_jointBasis m ∘ i)‖ ≤ C*A^l) ∧
      ∀ l (i : Fin l → Unit ⊕ Fin m), ∃ z : ℂ,
        Tendsto (fun M => p' M l (packet9UV_jointBasis m ∘ i)) atTop (𝓝 z) := by
  classical
  let s := packet7InitialRadius D / 2
  let P := packet7C3Parameters D
  obtain ⟨b, hb, γ, hγ, hMarkUniform⟩ :=
    packet9UV_markedScalarModes_control_uniformInPeriod hs top ε hε hsmall
  let W := min 1 (min (1 : ℝ≥0∞) (min (ENNReal.ofReal b) (ENNReal.ofReal γ)))
  have hW : 0 < W := lt_min zero_lt_one (lt_min zero_lt_one
    (lt_min (ENNReal.ofReal_pos.mpr hb) (ENNReal.ofReal_pos.mpr hγ)))
  let B := max ‖((P.discriminant : ℂ)⁻¹)‖ₑ ‖((P.sqrtDisc : ℂ) * (s : ℂ))⁻¹‖ₑ
  let A := max 1 (B * W⁻¹)
  have hA : A ≠ ⊤ := by
    have hB : B ≠ ⊤ := by dsimp [B]; finiteness
    exact (max_lt_iff.mpr ⟨by simp,
      (ENNReal.mul_ne_top hB (ENNReal.inv_ne_top.mpr hW.ne')).lt_top⟩).ne
  have hAPos : 0 < A.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (le_max_left _ _)).ne' hA
  refine ⟨A.toReal, hAPos, ?_⟩
  intro m L hL k hk _ hT₁ htop w n c P' J E drop
  let T := s*L
  let hT := mul_pos hs hL
  let N (M : ℕ) : ℤ := (M : ℤ)+k+1
  have hp (M : ℕ) := packet9UV_exists_projectedSeries_with_labelledCumulant D L (N M) J ∅
  let p (M : ℕ) := (hp M).choose
  let p' (M l : ℕ) := p M l - (p M l).compContinuousLinearMap (fun _ => drop)
  have hDiag (M : ℕ) := (hp M).choose_spec.1
  have hSym (M : ℕ) := (hp M).choose_spec.2.1
  have hWord (M : ℕ) := (hp M).choose_spec.2.2
  have hSym' (M l : ℕ) (v : Fin l → E) (σ : Equiv.Perm (Fin l)) :
      p' M l (v ∘ σ) = p' M l v := by
    simp only [p', ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Function.comp_apply]
    have h (u : Fin l → E) : p M l (u ∘ σ) = p M l u := hSym M l u σ
    exact congrArg₂ (· - ·) (h v) (h (fun i => drop (v i)))
  have hDropApply (z : E) : drop z = (z.1, 0) := rfl
  let word (q r : ℕ) (a : Fin q → Fin m) (i : Fin (q+r)) : E :=
    if hi : i.val < r then (1, 0) else (0, Pi.single (a ⟨i.val-r, by omega⟩) 1)
  let frac (q r : ℕ) : ℂ := (r.factorial : ℂ)*(q.factorial : ℂ)/(Nat.factorial (q+r) : ℂ)
  let phys (q r : ℕ) (i : Fin (q+r)) : ℂ :=
    if i.val < r then (P.discriminant : ℂ)⁻¹
    else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)
  have hPure (M r : ℕ) (a : Fin 0 → Fin m) : p' M (0+r) (word 0 r a) = 0 := by
    simp only [p', ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [show (fun i => drop (word 0 r a i)) = word 0 r a from by
      funext i
      have hi : i.val < r := by omega
      simp [word, hi, hDropApply], sub_self]
  have hRead (M q r : ℕ) (hM : 1 ≤ M) (hq : 0 < q) (a : Fin q → Fin m) :
      p' M (q+r) (word q r a) = frac q r * (∏ i, phys q r i) *
        packet9UV_markedScalarMode hT hs top M r hq
          ((fun j => decide (w j = 1)) ∘ a) (n ∘ a) := by
    simp only [p', ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hDrop : p M (q+r) (fun i => drop (word q r a i)) = 0 := by
      let j : Fin (q+r) := ⟨r, by omega⟩
      apply (p M (q+r)).map_coord_zero j
      simp [hDropApply, word, j]
    rw [hDrop, sub_zero, hWord M q r a]
    let U (i : Fin (q+r)) := if hi : i.val < r then
      gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L (N M)
      else gmt20NativeProfileInsertion P packet7C3UVProfile L (N M) (J (a ⟨i.val-r, by omega⟩))
    let Y := gaussianCovarianceJointCumulant (Matrix.diagonal
      (gmt20NativeUVCovariance P packet7C3UVProfile c L (N M)))
      (fun i => splitAlg (substitute (U i)))
    change _ * scalarPart (gmt20NativeRestrictModes (gmt20NativeUVRadius (N M)) c L
      (phiEmbed Y)) = _
    rw [scalarPart_restrictModes, scalarPart_phiEmbed]
    let : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
    have hScalar := packet9UV_nativeScalarCumulant_eq_pinnedFourier (r := r)
      (packet9UV_markedScalarAnchor hq) D hL k hs hk hT₁ top M hM (htop M) (w ∘ a) (n ∘ a)
    have hAug : ExteriorAlgebra.algebraMapInv Y = grassmannScalarPart _ Y :=
      (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation _) Y).symm
    rw [hAug]
    change ((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * grassmannScalarPart _ Y =
      (∏ i, phys q r i) * packet9UV_markedScalarMode hT hs top M r hq
        ((fun j => decide (w j = 1)) ∘ a) (n ∘ a) at hScalar
    calc
      _ = frac q r * (((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * grassmannScalarPart _ Y) := by
        dsimp [frac]
        field_simp [show (r.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero r,
          show (q.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero q,
          show (Nat.factorial (q+r) : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (q+r)]
      _ = _ := by rw [hScalar, mul_assoc]
  have hOrder {l : ℕ} (i : Fin l → Unit ⊕ Fin m) :
      ∃ (q r : ℕ) (h : q+r = l) (a : Fin q → Fin m),
        ∀ M, p' M l (packet9UV_jointBasis m ∘ i) =
          p' M l (word q r a ∘ (finCongr h).symm) := by
    obtain ⟨q, r, e, a, he⟩ := packet9UV_reorder_jointBasisWord i
    have hl : q+r = l := by simpa using Fintype.card_congr e
    subst l
    refine ⟨q,r,rfl,a,fun M => ?_⟩
    rw [← hSym' M (q+r) _ e]
    congr 1
    funext j
    simp only [Function.comp_apply, finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, he]
    by_cases hj : j.val < r <;>
      simp [packet9UV_jointBasis, word, hj, Module.Basis.prod_apply, Pi.basisFun_apply]
  obtain ⟨C, hC, hMark⟩ := hMarkUniform hT hT₁ (fun j => decide (w j = 1)) n
  have hPhys (q r : ℕ) : ‖∏ i, phys q r i‖ₑ ≤ B^(q+r) := by
    simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    rw [← Fin.prod_const]
    apply Finset.prod_le_prod
    intro i _
    unfold phys B
    split
    · exact le_max_left _ _
    · rw [show (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2) =
          ((P.sqrtDisc : ℂ) * (s : ℂ))⁻¹ from by
        dsimp [T]
        push_cast
        by_cases hd : (P.sqrtDisc : ℂ) = 0
        · simp [hd]
        field_simp [hd, Complex.ofReal_ne_zero.mpr hs.ne',
          Complex.ofReal_ne_zero.mpr hL.ne']]
      exact le_max_right _ _
  refine ⟨p, hDiag, ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM l i
    obtain ⟨q, r, hl, a, ha⟩ := hOrder i
    subst l
    rw [ha M]
    change ‖p' M (q+r) (word q r a)‖ ≤ _
    by_cases hq : 0 < q
    · rw [hRead M q r hM hq a]
      have hm := (hMark q r hq a).1 M
      have hm' := geometric_of_jointWeight (a := 1) (f := 0) zero_lt_one
        (ENNReal.ofReal_pos.mpr hb) (ENNReal.ofReal_pos.mpr hγ)
        (x := ‖packet9UV_markedScalarMode hT hs top M r hq ((fun j => decide (w j = 1)) ∘ a)
          (n ∘ a)‖ₑ) (B := 1)
        (by simpa only [pow_zero, mul_one, one_pow, one_mul, mul_comm] using hm)
      have hm'' : ‖packet9UV_markedScalarMode hT hs top M r hq
          ((fun j => decide (w j = 1)) ∘ a) (n ∘ a)‖ₑ ≤ C * W⁻¹^(q+r) := by
        simpa only [W, pow_zero, mul_one, one_mul] using hm'
      have hz : ‖frac q r‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (fracFactorial_norm_le_one q r)
      have hBig : ‖frac q r * (∏ i, phys q r i) *
          packet9UV_markedScalarMode hT hs top M r hq ((fun j => decide (w j = 1)) ∘ a)
          (n ∘ a)‖ₑ ≤ C * A^(q+r) := by
        rw [enorm_mul, enorm_mul]
        calc
          _ ≤ 1 * B^(q+r) * (C * W⁻¹^(q+r)) :=
            mul_le_mul' (mul_le_mul' hz (hPhys q r)) hm''
          _ = C * (B*W⁻¹)^(q+r) := by rw [mul_pow]; ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
      simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_pow] using
        (ENNReal.toReal_le_toReal (by finiteness)
          (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hA))).mpr hBig
    · have h : q = 0 := by omega
      subst q
      rw [hPure, norm_zero]
      positivity
  · intro l i
    obtain ⟨q, r, hl, a, ha⟩ := hOrder i
    subst l
    by_cases hq : 0 < q
    · obtain ⟨z, hz⟩ := (hMark q r hq a).2
      refine ⟨frac q r * (∏ i, phys q r i) * z,
        (hz.const_mul _).congr' ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      rw [ha M]
      change _ = p' M (q+r) (word q r a)
      exact (hRead M q r hM hq a).symm
    · have h : q = 0 := by omega
      subst q
      refine ⟨0, tendsto_const_nhds.congr fun M => ?_⟩
      rw [ha M]
      exact (hPure M r a).symm

end TiltedIsing.Impl.RG.Weak51
