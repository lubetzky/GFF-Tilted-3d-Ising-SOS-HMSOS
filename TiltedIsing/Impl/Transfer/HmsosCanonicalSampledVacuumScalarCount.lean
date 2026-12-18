-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingPrefix
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLinearChart
import Mathlib.Tactic

/-! # Summing the scalar degrees and Wick histories -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

private theorem vacuumScalar_arityReserve (r : ℕ) {Λ t : ℝ} (hΛ : 0 ≤ Λ)
    (ht : 0 ≤ t) (ht' : 4 * t ≤ 1 / 4) (f : Fin (r + 1) → ℕ) :
    Λ ^ r * ∏ i, (4 * t) ^ (f i + 2) ≤ sampledOmitted_countedArityFactor (r + 1) Λ := by
  let k := r + 1
  have hle : ∏ i, (4 * t) ^ (f i + 2) ≤ (1 / 8 : ℝ) ^ k := by
    calc
      _ ≤ ∏ _i : Fin k, (1 / 8 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (mul_nonneg (by norm_num) ht) _)
        intro i _
        calc
          _ ≤ (1 / 4 : ℝ) ^ (f i + 2) := pow_le_pow_left₀ (by positivity) ht' _
          _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ _ := by norm_num
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hle (pow_nonneg hΛ _)).trans ?_
  cases r with
  | zero => norm_num [k, sampledOmitted_countedArityFactor]
  | succ r =>
    have hK : 1 < k := by omega
    have hne : k ≠ 1 := Nat.ne_of_gt hK
    have hkn : 0 < (k : ℝ) * (k - 1 : ℕ) := mul_pos (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast (show 0 < k - 1 by omega))
    have hnat : k * (k - 1) ≤ 4 ^ k := calc
      _ ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le _ _)
      _ = k ^ 2 := (pow_two _).symm
      _ ≤ 2 * k ^ 2 + 1 := by omega
      _ ≤ 2 ^ (2 * k) := Nat.two_mul_sq_add_one_le_two_pow_two_mul _
      _ = _ := by rw [pow_mul]; rfl
    have hcard : (k : ℝ) * (k - 1 : ℕ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hnat
    have hGeometry : (1 / 8 : ℝ) ^ k ≤ (4 / ((k : ℝ) * (k - 1 : ℕ))) * (1 / 2 : ℝ) ^ k := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hkn).mpr
      calc
        _ ≤ (1 / 8 : ℝ) ^ k * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left hcard (by positivity)
        _ ≤ 4 * (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow, show (1 / 8 : ℝ) * 4 = 1 / 2 by norm_num]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
    rw [sampledOmitted_countedArityFactor, ite_eq_right hne]
    exact (mul_le_mul_of_nonneg_left hGeometry (pow_nonneg hΛ r.succ)).trans_eq (by
      rw [show k - 1 = r.succ from rfl]
      ring)

/-- Sum complete field-free colours and histories after assigning a
fixed Taylor tuple to the incoming children. At fixed degree the
colour map is injective. Every child profile is summed at its own
complete degree and at its own colour. -/
theorem hmsosSampledShell_vacuumScalarMass_le_of_profiles
    (r : ℕ) {Λ t ε : ℝ} (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (ht' : 4 * t ≤ 1 / 4) (hε : 0 ≤ ε)
    (child : (i : Fin (r + 1)) → (d : ℕ) → (Fin (d + 2) → Bool) → ℝ)
    (hChild : ∀ i d b, 0 ≤ child i d b)
    (hProfile : ∀ i, Summable (fun d => ∑ b, child i d b))
    (mass : (D : SourceRGVacuumColorDatum (r + 1)) →
      JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex → ℝ)
    (hMass₀ : ∀ D h, 0 ≤ mass D h)
    (hMass : ∀ D h, mass D h ≤
      (ε * (Λ ^ r / ((r + 1).factorial : ℝ)) * ∏ i, t ^ (D.degree i + 2)) *
        ∏ i, child i (D.degree i) (D.color i)) :
    Summable (fun D => ∑ h, mass D h) ∧
      (∑' D, ∑ h, mass D h) ≤
        ε * sampledOmitted_countedArityFactor (r + 1) Λ * ∏ i, ∑' d, ∑ b, child i d b := by
  let A (i : Fin (r + 1)) (d : ℕ) := ∑ b, child i d b
  have hA i d : 0 ≤ A i d := Finset.sum_nonneg fun b _ => hChild i d b
  let I (f : Fin (r + 1) → ℕ) := {D : SourceRGVacuumColorDatum (r + 1) // D.degree = f}
  let M (D : SourceRGVacuumColorDatum (r + 1)) := ∑ h, mass D h
  let P f := ∑ D : I f, M D.val
  have hP₀ f : 0 ≤ P f := Finset.sum_nonneg fun D _ => Finset.sum_nonneg fun h _ => hMass₀ D.val h
  have hP f : P f ≤ ε * sampledOmitted_countedArityFactor (r + 1) Λ * ∏ i, A i (f i) := by
    let b (D : I f) (i : Fin (r + 1)) (j : Fin (f i + 2)) :=
      D.val.color i (Fin.cast (congrArg (fun g : Fin (r + 1) → ℕ => g i + 2) D.property.symm) j)
    have hb : Function.Injective b := vacuumDegreeFiber_color_injective f
    let μ (c : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) := ∏ i, child i (f i) (c i)
    have hμ (c) : 0 ≤ μ c := Finset.prod_nonneg fun i _ => hChild i (f i) (c i)
    let S := ε * (Λ ^ r * ∏ i, (4 * t) ^ (f i + 2))
    have hS₀ : 0 ≤ S := by dsimp only [S]; positivity
    have hD (D : I f) : M D.val ≤ S * μ (b D) := by
      obtain ⟨D, hD⟩ := D
      subst f
      let H := JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex
      let fact : ℝ := (r + 1).factorial
      let W := ∏ i, t ^ (D.degree i + 2)
      let m := ∏ i, child i (D.degree i) (D.color i)
      have hfact : 0 < fact := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hNum : (Fintype.card H : ℝ) ≤ fact * ∏ i, (4 : ℝ) ^ (D.degree i + 2) := by
        have hNum := sourceRGVacuumHistories_card_le D
        rw [Nat.card_eq_fintype_card] at hNum
        dsimp only [fact, H]
        exact_mod_cast hNum
      have hPos : 0 ≤ ε * (Λ ^ r / fact) * W * m :=
        mul_nonneg (mul_nonneg (mul_nonneg hε (div_nonneg (pow_nonneg hΛ _) hfact.le))
          (Finset.prod_nonneg fun _ _ => pow_nonneg ht _))
          (Finset.prod_nonneg fun i _ => hChild i (D.degree i) (D.color i))
      calc
        _ ≤ ∑ _ : H, ε * (Λ ^ r / fact) * W * m := Finset.sum_le_sum fun h _ => hMass D h
        _ = (Fintype.card H : ℝ) * (ε * (Λ ^ r / fact) * W * m) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hNum hPos).trans_eq (by
          dsimp only [S, μ, b, W, m]
          simp only [Fin.cast_refl, id_eq, mul_pow, Finset.prod_mul_distrib]
          field_simp [hfact.ne'])
    calc
      P f ≤ ∑ D : I f, S * μ (b D) := Finset.sum_le_sum fun D _ => hD D
      _ ≤ S * ∑ c, μ c := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hS₀
        exact Finset.sum_le_sum_of_injOn b hb.injOn (by simp)
          (fun _ _ => le_rfl) (fun c _ _ => hμ c)
      _ = S * ∏ i, A i (f i) := congrArg (S * ·) (Fintype.prod_sum _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (vacuumScalar_arityReserve r hΛ ht ht' f) hε)
        (Finset.prod_nonneg fun i _ => hA i (f i))
  let factor := ε * sampledOmitted_countedArityFactor (r + 1) Λ
  have hFactor : 0 ≤ factor := by
    unfold factor sampledOmitted_countedArityFactor
    split_ifs <;> positivity
  obtain ⟨hProd, hBound⟩ := jetKernelOneStep_fintype_product_rows A
    (fun i => ∑' d, A i d) hA hProfile (fun _ => le_rfl)
  have hMajor := hProd.mul_left factor
  have hPsum : Summable P := hMajor.of_nonneg_of_le hP₀ hP
  let equiv : SourceRGVacuumColorDatum (r + 1) ≃ (Σ f, I f) :=
    ⟨fun D => ⟨D.degree, D, rfl⟩, fun f => f.2.val, fun _ => rfl,
      fun ⟨f, D, hD⟩ => by subst f; rfl⟩
  have hSig : Summable (fun x : (Σ f, I f) => M x.2.val) :=
    (summable_sigma_of_nonneg (fun x => Finset.sum_nonneg fun h _ => hMass₀ x.2.val h)).2
      ⟨fun _ => Summable.of_finite, by simpa only [tsum_fintype] using hPsum⟩
  refine ⟨equiv.symm.summable_iff.mp hSig, ?_⟩
  calc
    _ = ∑' x : (Σ f, I f), M x.2.val := (equiv.symm.tsum_eq M).symm
    _ = ∑' f, P f := by simpa only [tsum_fintype] using hSig.tsum_sigma
    _ ≤ ∑' f : Fin (r + 1) → ℕ, factor * ∏ i, A i (f i) := hPsum.tsum_le_tsum hP hMajor
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hBound hFactor

end TiltedIsing.Impl.Transfer

end
