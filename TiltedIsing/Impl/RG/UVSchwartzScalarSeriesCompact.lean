-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVSchwartzScalarCumulantCompact
public import TiltedIsing.Impl.RG.UVSortedBasisScaling
import TiltedIsing.Impl.RG.UVPureCouplingCompact
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import all TiltedIsing.Impl.RG.UVPositiveBasisControl
import TiltedIsing.Impl.RG.UVProjectedBasisTaylor
import Mathlib.Tactic

/-! # Finite normalized vacuum series for Schwartz profiles -/

public section

open Filter Set Topology
open scoped SchwartzMap NNReal ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- At each sufficiently large cutoff the scalar Taylor series is summable on
the common coupling ball with a source rescaling. The scalar coefficients
may have a prefactor depending on the cutoff. -/
theorem packet9UV_schwartzScalarSeries_on_compact_of_smoothedPairing
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hSmooth : Packet9UVCompactSmoothedPairBound (Icc lo hi)
      (fun _ h => hlo.trans_le h.1)) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
    ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (cal : ℤˣ → ℂ),
      let F := packet9BareProfileFourier J cal
      ∃ δ > (0 : ℝ), ∀ᶠ N : ℤ in atTop,
      ∃ p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ,
        (∀ n z, p n (fun _ => z) = (basis _).coord ∅
          (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
            (stepLogCoefficient (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
              (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
                gmt20SignedUVSourceTerm P packet7C3UVProfile L N F ((δ : ℂ) • z.2))) n))) ∧
        Summable fun n => ‖p n‖ * (R : ℝ)^n := by
  classical
  obtain ⟨A, hA, H⟩ :=
    packet9UV_schwartzScalarCumulant_geometric_on_compact_of_smoothedPairing hlo hd₀ ε hε hsmall hSmooth
  obtain ⟨Rv, hRv, HV⟩ := packet9UV_pureCouplingSeries_on_compact hlo hd₀ ε hε hsmall
  let R₁ : ℝ≥0 := Real.toNNReal (4*A)⁻¹
  let R := min Rv R₁
  have hR : 0 < R := lt_min hRv (Real.toNNReal_pos.mpr (by positivity))
  have hAR : (2*A)*(R : ℝ) ≤ 1/2 := by
    have hle : (R : ℝ) ≤ (4*A)⁻¹ := by
      have h : (R : ℝ) ≤ (R₁ : ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
      simpa only [R₁, Real.coe_toNNReal _ (by positivity : 0 ≤ (4*A)⁻¹)] using h
    calc
      _ ≤ (2*A)*(4*A)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1/2 := by field_simp; ring
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc c P L hL hT m J cal F
  have hs : 0 < c/2 := hlo.trans_le hWidth.1
  obtain ⟨n₀, hChart⟩ := H D hWidth hDisc
  obtain ⟨B, hB, HB⟩ := hChart hL hT J cal
  let η := B⁻¹
  have hη : 0 < η := inv_pos.mpr (zero_lt_one.trans_le hB)
  have hηB : η*B = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le hB).ne'
  let δ := η/(m+1)
  refine ⟨δ, div_pos hη (by positivity), ?_⟩
  obtain ⟨_, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  let : Fact (0 < (c/2)*L) := ⟨mul_pos hs hL⟩
  filter_upwards [eventually_ge_atTop (max n₀ (k+2))] with N hN
  let M := (N-k-1).toNat
  have hM : 1 ≤ M := by dsimp [M]; have := (le_max_right n₀ (k+2)).trans hN; omega
  have hMN : (M : ℤ)+k+1 = N := by dsimp [M]; have := (le_max_right n₀ (k+2)).trans hN; omega
  obtain ⟨C, hC, HC⟩ := HB N ((le_max_left _ _).trans hN)
  obtain ⟨p, hDiag, hSym, hRead⟩ := packet9UV_exists_projectedSeries_with_labelledCumulant D L N F ∅
  let E := ℂ × (Fin m → ℂ)
  let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod 0
  let T : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ _).prod
    ((δ : ℂ) • ContinuousLinearMap.snd ℂ ℂ _)
  let p' : FormalMultilinearSeries ℂ E ℂ := fun n => (p n).compContinuousLinearMap (fun _ => T)
  let u (n : ℕ) := p n - (p n).compContinuousLinearMap (fun _ => drop)
  let u' (n : ℕ) := (u n).compContinuousLinearMap (fun _ => T)
  have hSymU n (x : Fin n → E) (e : Equiv.Perm (Fin n)) : u n (x ∘ e) = u n x := by
    simp only [u, sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact congrArg₂ (· - ·) (hSym n x e) (hSym n (fun j => drop (x j)) e)
  have hDrop (z : E) : drop z = (z.1, 0) := rfl
  have hCenter (q r : ℕ) (a : Fin q → Fin m) :
      let word (i : Fin (q+r)) : E :=
        if hi : i.val < r then (1, 0) else (0, Pi.single (a ⟨i.val-r, by omega⟩) 1)
      ‖u (q+r) word‖ ≤ C*A^(q+r)*B^q := by
    intro word
    simp only [u, sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    by_cases hq : 0 < q
    · have hZero : p (q+r) (fun i => drop (word i)) = 0 := by
        let i : Fin (q+r) := ⟨r, by omega⟩
        apply (p (q+r)).map_coord_zero i
        have hi : ¬ i.val < r := by dsimp [i]; omega
        simp [word, hi, hDrop]
      rw [hZero, sub_zero, hRead q r a]
      let U (i : Fin (q+r)) := if hi : i.val < r then
        gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
        else gmt20NativeProfileInsertion P packet7C3UVProfile L N (F (a ⟨i.val-r, by omega⟩))
      let Y := gaussianCovarianceJointCumulant
        (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
        (fun i => splitAlg (substitute (U i)))
      change ‖(Nat.factorial (q+r) : ℂ)⁻¹ * scalarPart
        (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L (phiEmbed Y))‖ ≤ _
      rw [scalarPart_restrictModes, scalarPart_phiEmbed]
      have hEq : (Nat.factorial (q+r) : ℂ)⁻¹ * grassmannScalarPart _ Y =
          ((r.factorial : ℂ)*(q.factorial : ℂ)/(Nat.factorial (q+r) : ℂ)) *
            (((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ * grassmannScalarPart _ Y) := by
        field_simp [show (r.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero r,
          show (q.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero q,
          show (Nat.factorial (q+r) : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (q+r)]
      have hAug : ExteriorAlgebra.algebraMapInv Y = grassmannScalarPart _ Y :=
        (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation _) Y).symm
      rw [hAug, hEq, norm_mul]
      exact (mul_le_mul_of_nonneg_right (fracFactorial_norm_le_one q r) (norm_nonneg _)).trans
        (by simpa only [one_mul, Y, U, P, c, F] using HC q r hq a)
    · obtain rfl : q = 0 := by omega
      have hz : (fun i => drop (word i)) = word := by
        funext i
        have hi : i.val < r := by omega
        simp [hDrop, word, hi]
      rw [hz, sub_self, norm_zero]
      positivity
  have hNorm (n : ℕ) : ‖u' n‖ ≤ C*(2*A)^n := by
    have h := packet9UV_rescaledBasis_norm_of_ordered_bounds (u n) (C*A^n) B η
      (by positivity) hB hη.le hηB.le (hSymU n) (by
        intro q r h a
        subst n
        exact hCenter q r a)
    rw [mul_pow, mul_comm ((2 : ℝ)^n) (A^n), ← mul_assoc]
    exact h
  have hSource : Summable fun n => ‖u' n‖ * (R : ℝ)^n := by
    apply ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_left C).of_nonneg_of_le (fun _ => by positivity)
    intro n
    exact (mul_le_mul_of_nonneg_right (hNorm n) (by positivity)).trans (by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAR n) hC)
  have hPure : Summable fun n => ‖(p n).compContinuousLinearMap (fun _ => drop)‖ * (Rv : ℝ)^n := by
    have h' := HV D hWidth hDisc hL hT k hk (top := top)
    exact (h' (htop L hL) m M hM p (fun n g => by
      rw [hMN]
      simpa only [scalarPart, gmt20SignedUVSourceTerm_zero, add_zero] using hDiag n ((g : ℂ), 0)))
  have hPure' : Summable fun n => ‖(p n).compContinuousLinearMap (fun _ => drop)‖ * (R : ℝ)^n :=
    hPure.of_nonneg_of_le (fun _ => by positivity) fun n =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (NNReal.coe_le_coe.mpr (min_le_left _ _)) n) (norm_nonneg _)
  have hAdd n : p' n = u' n + (p n).compContinuousLinearMap (fun _ => drop) := by
    ext x
    have hDT (z : E) : drop (T z) = drop z := rfl
    simp only [p', u', u, sub_apply, add_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hDT, sub_add_cancel]
  refine ⟨p', fun n z => hDiag n (T z), ?_⟩
  refine (hSource.add hPure').of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rw [hAdd, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

end TiltedIsing.Impl.RG.Weak51
