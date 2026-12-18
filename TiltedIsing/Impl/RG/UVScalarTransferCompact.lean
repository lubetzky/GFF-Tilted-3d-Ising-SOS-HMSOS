-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVScalarBareFourier
public import TiltedIsing.Impl.RG.UVMarkedScalarModesCompact
import all TiltedIsing.Impl.RG.UVPhysicalCoefficientGeometric
import Mathlib.Tactic

/-! # Scalar geometric bounds at every selected finite cutoff -/

public section

open Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The marked scalar cumulants have a geometric rate chosen before the list
of transfers. The prefactor may depend on that list. The bound holds at each
selected cutoff, so the finite transfer list may be chosen at that cutoff. -/
theorem packet9UV_scalarTransfer_geometric_on_compact_of_smoothedPairing
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hSmooth : Packet9UVCompactSmoothedPairBound (Icc lo hi)
      (fun _ h => hlo.trans_le h.1)) :
    ∃ A > (0 : ℝ), ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    let s := packet7InitialRadius D / 2
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∀ (top : NativeUVC3TopDilation), ∀ {L : ℝ} (hL : 0 < L) [Fact (0 < s*L)], 1 ≤ s*L →
    ∀ {m : ℕ} (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ), ∃ C ≥ (0 : ℝ),
    ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ M : ℕ, 1 ≤ M →
    (∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
    ∀ (q r : ℕ), 0 < q → ∀ a : Fin q → Fin m,
      let N : ℤ := (M : ℤ)+k+1
      let U (i : Fin (q+r)) := if hi : i.val < r then
        gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
        else let j := a ⟨i.val-r, by omega⟩
          gmt20NativeProfileInsertion P packet7C3UVProfile L N
            (packet8UVPlaneWave L (w j) (packet8UVTransfer D L (n j)))
      ‖((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * grassmannScalarPart _
        (gaussianCovarianceJointCumulant
          (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
          (fun i => splitAlg (substitute (U i))))‖ ≤ C*A^(q+r) := by
  classical
  have hPos : Icc lo hi ⊆ Ioi (0 : ℝ) := fun _ hw => hlo.trans_le hw.1
  obtain ⟨b, hb, γ, hγ, hMode⟩ :=
    packet9UV_markedScalarModes_bound_on_compact_of_smoothedPairing
      (Icc lo hi) isCompact_Icc hPos ε hε hsmall hSmooth
  let W := min 1 (min (1 : ℝ≥0∞) (min (ENNReal.ofReal b) (ENNReal.ofReal γ)))
  have hW : 0 < W := lt_min zero_lt_one (lt_min zero_lt_one
    (lt_min (ENNReal.ofReal_pos.mpr hb) (ENNReal.ofReal_pos.mpr hγ)))
  let B₀ := ENNReal.ofReal (max d₀⁻¹ (Real.sqrt d₀ * lo)⁻¹)
  let A := max 1 (B₀ * W⁻¹)
  have hA : A ≠ ⊤ :=
    (max_lt_iff.mpr ⟨by simp,
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hW.ne')).lt_top⟩).ne
  refine ⟨A.toReal, ENNReal.toReal_pos (zero_lt_one.trans_le (le_max_left _ _)).ne' hA, ?_⟩
  intro D hWidth hDisc s c P top L hL _ hT₁ m w n
  have hs : 0 < s := hPos hWidth
  let B := max ‖((P.discriminant : ℂ)⁻¹)‖ₑ ‖((P.sqrtDisc : ℂ) * (s : ℂ))⁻¹‖ₑ
  have hSqrt : Real.sqrt d₀ ≤ P.sqrtDisc := Real.sqrt_le_sqrt hDisc
  have hBase : B ≤ B₀ := by
    apply max_le
    · have hNorm : ‖P.discriminant‖ = P.discriminant :=
        Real.norm_of_nonneg P.discriminant_pos.le
      rw [← ofReal_norm, norm_inv, Complex.norm_real, hNorm]
      exact ENNReal.ofReal_le_ofReal
        ((inv_anti₀ hd₀ hDisc).trans (le_max_left _ _))
    · rw [← ofReal_norm, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg P.sqrtDisc_pos.le, Real.norm_of_nonneg hs.le]
      have hprod := mul_le_mul hSqrt hWidth.1 hlo.le P.sqrtDisc_pos.le
      exact ENNReal.ofReal_le_ofReal
        ((inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hd₀) hlo) hprod).trans (le_max_right _ _))
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let χ (i : Fin m) := decide (w i = 1)
  obtain ⟨C, hC, H⟩ := hMode s hWidth hT hT₁ χ n
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro k hk M hM htop q r hq a N U
  let : Nonempty (Fin (r+q)) := ⟨⟨0, by omega⟩⟩
  let phys (i : Fin (q+r)) : ℂ := if i.val < r then (P.discriminant : ℂ)⁻¹
    else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)
  have hPhys : ‖∏ i, phys i‖ₑ ≤ B^(q+r) := by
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
        field_simp [hd, Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hL.ne']]
      exact le_max_right _ _
  let mode := packet9UV_markedScalarMode hT hs top M r hq (χ ∘ a) (n ∘ a)
  have hModeBound : ‖mode‖ₑ ≤ C * W⁻¹^(q+r) := by
    have h := H q r hq a top M
    change ENNReal.ofReal b^q * ENNReal.ofReal γ^r * ‖mode‖ₑ ≤ C at h
    simpa only [W, pow_zero, mul_one, one_mul] using
      (geometric_of_jointWeight (a := 1) (f := 0) zero_lt_one
        (ENNReal.ofReal_pos.mpr hb) (ENNReal.ofReal_pos.mpr hγ) (B := 1)
        (by simpa only [pow_zero, mul_one, one_pow, one_mul, mul_comm] using h))
  have hGeom : ‖(∏ i, phys i) * mode‖ₑ ≤ C*A^(q+r) := by
    rw [enorm_mul]
    calc
      _ ≤ B^(q+r) * (C * W⁻¹^(q+r)) := mul_le_mul' hPhys hModeBound
      _ = C*(B*W⁻¹)^(q+r) := by rw [mul_pow]; ac_rfl
      _ ≤ _ := by
        gcongr
        exact (mul_le_mul' hBase le_rfl).trans (le_max_right _ _)
  have hEq := packet9UV_nativeScalarCumulant_eq_pinnedFourier (r := r)
    (packet9UV_markedScalarAnchor hq) D hL k hs hk hT₁ top M hM htop (w ∘ a) (n ∘ a)
  change _ = (∏ i, phys i) * mode at hEq
  have hEq' : ((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * grassmannScalarPart _
      (gaussianCovarianceJointCumulant
        (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
        (fun i => splitAlg (substitute (U i)))) = (∏ i, phys i) * mode := by
    simpa only [N, U, P, c, Function.comp_apply] using hEq
  rw [hEq']
  simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_pow] using
    (ENNReal.toReal_le_toReal (by finiteness)
      (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hA))).mpr hGeom

end TiltedIsing.Impl.RG.Weak51
