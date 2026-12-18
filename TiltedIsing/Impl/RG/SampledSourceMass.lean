-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StatementCards
import all TiltedIsing.Impl.Height.SmoothEdgeSource
import Mathlib.Tactic

/-! # Lattice profile norms at the observation scale -/

public section

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The sampled profiles have mass at most (Ck) and pointwise size at most (C/k)
uniformly in the profiles and scale. These are the lattice norms used in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. -/
theorem packet9LatticeProfiles_sampledMass_and_pointwise
    {m : ℕ} (ε R : ℝ) (S : ℕ × ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin m → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ (k : ℕ+) (i : Fin m),
      (∑' e, ‖packet9LatticeProfiles a k i e‖) ≤ C * (k : ℕ) ∧
        ∀ e, ‖packet9LatticeProfiles a k i e‖ ≤ C / (k : ℕ) := by
  let W := ∑' q : ℤ × ℤ, edgeSourcePlaneLatticeWeight q
  have hW : 0 ≤ W := tsum_nonneg edgeSourcePlaneLatticeWeight_nonneg
  let B := 2 ^ 4 * ∑ p ∈ Finset.Iic (4, 0), S p
  refine ⟨max 0 (max (48 * B * W) (S (0, 0))), le_max_left _ _, ?_⟩
  intro a ha k i
  let n := (k : ℕ)
  let K := (n : ℝ)
  have hn : 0 < n := k.pos
  have hK : 0 < K := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn
  let : NeZero n := ⟨hn.ne'⟩
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => ha.2.2.1 p.1 p.2)
  have hbound (r : Fin 3) : edgeSourceSchwartzBound (a i k r) ≤ B := by
    unfold edgeSourceSchwartzBound B
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun p _ => ha.2.2.1 p.1 p.2)
      fun p hp => (ha.2.2.2.2 p.1 p.2 i k r).trans
        (Finset.single_le_sum (f := S) (fun q _ => ha.2.2.1 q.1 q.2) hp)
  let cell := Int.divModEquiv n
  let splitPoint := (cell.prodCongr cell).trans (Equiv.prodProdProdComm ℤ (Fin n) ℤ (Fin n))
  let splitEdge := (splitPoint.prodCongr (Equiv.refl (Fin 3))).trans
    (Equiv.prodAssoc (ℤ × ℤ) (Fin n × Fin n) (Fin 3))
  let value (p : (ℤ × ℤ) × (Fin n × Fin n) × Fin 3) :=
    ‖packet9LatticeProfiles a k i (splitEdge.symm p)‖
  let bound (p : (ℤ × ℤ) × (Fin n × Fin n) × Fin 3) :=
    (16 * B / K) * edgeSourcePlaneLatticeWeight p.1
  have hv : Summable value :=
    splitEdge.symm.summable_iff.mpr (packet9_latticeProfile_summable (a i) k)
  have hb : Summable bound := by
    let f : ℤ × ℤ → ℝ := fun q => (16 * B / K) * edgeSourcePlaneLatticeWeight q
    have hfin : Summable (fun _ : (Fin n × Fin n) × Fin 3 => (1 : ℝ)) := Summable.of_finite
    simpa [bound, f] using (edgeSourcePlaneLatticeWeight_summable.mul_left (16 * B / K)).mul_of_nonneg
      hfin (fun q => mul_nonneg (by positivity) (edgeSourcePlaneLatticeWeight_nonneg q)) (fun _ => zero_le_one)
  have hcoord (q : ℤ) (r : Fin n) (x : ℝ) (hx : x = ((q : ℝ) * K + (r : ℕ)) / K) :
      1 + |(q : ℝ)| ≤ 2 * (1 + |x|) := by
    have hr : (r : ℕ) < K := by
      change ((r : ℕ) : ℝ) < (n : ℝ)
      exact_mod_cast r.isLt
    have hfrac : (0 : ℝ) ≤ (r : ℕ) / K := by positivity
    have hfrac' : ((r : ℕ) : ℝ) / K ≤ 1 := (div_le_iff₀ hK).2 (by simpa using hr.le)
    have hq : (q : ℝ) = x - (r : ℕ) / K := by
      rw [hx, add_div, mul_div_cancel_right₀ _ hK.ne']
      ring
    calc
      _ = 1 + |x - (r : ℕ) / K| := by rw [← hq]
      _ ≤ 1 + (|x| + |((r : ℕ) : ℝ) / K|) := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hfrac]; linarith [abs_nonneg x]
  have hpt : ∀ p, value p ≤ bound p := by
    rintro ⟨⟨q₀, q₁⟩, ⟨r₀, r₁⟩, l⟩
    let e := splitEdge.symm ((q₀, q₁), (r₀, r₁), l)
    let u := edgeSourcePoint k e.1
    have hx₀ : u 0 = ((q₀ : ℝ) * K + (r₀ : ℕ)) / K := by
      change (((q₀ * (n : ℤ) + (r₀ : ℕ) : ℤ) : ℝ) / K) = _
      push_cast
      rfl
    have hx₁ : u 1 = ((q₁ : ℝ) * K + (r₁ : ℕ)) / K := by
      change (((q₁ * (n : ℤ) + (r₁ : ℕ) : ℤ) : ℝ) / K) = _
      push_cast
      rfl
    have h₀ := (hcoord q₀ r₀ (u 0) hx₀).trans
      (by have hn₀ := PiLp.norm_apply_le u 0; rw [Real.norm_eq_abs] at hn₀; linarith :
        2 * (1 + |u 0|) ≤ 2 * (1 + ‖u‖))
    have h₁ := (hcoord q₁ r₁ (u 1) hx₁).trans
      (by have hn₁ := PiLp.norm_apply_le u 1; rw [Real.norm_eq_abs] at hn₁; linarith :
        2 * (1 + |u 1|) ≤ 2 * (1 + ‖u‖))
    let D := (1 + |(q₀ : ℝ)|) ^ 2 * (1 + |(q₁ : ℝ)|) ^ 2
    have hD : D ≤ 16 * (1 + ‖u‖) ^ 4 := by
      calc
        D ≤ (2 * (1 + ‖u‖)) ^ 2 * (2 * (1 + ‖u‖)) ^ 2 := by
          dsimp [D]
          gcongr
        _ = _ := by ring
    have hdecay : (1 + ‖u‖) ^ 4 * ‖a i k l u‖ ≤ B := by
      refine le_trans ?_ (hbound l)
      simpa only [norm_iteratedFDeriv_zero, edgeSourceSchwartzBound] using
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (k := 4) (n := 0)
          (m := (4, 0)) le_rfl le_rfl (a i k l) u)
    have hm : D * ‖a i k l u‖ ≤ 16 * B := by
      calc
        _ ≤ (16 * (1 + ‖u‖) ^ 4) * ‖a i k l u‖ :=
          mul_le_mul_of_nonneg_right hD (norm_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdecay (by norm_num)
    have hweight : edgeSourcePlaneLatticeWeight (q₀, q₁) = D⁻¹ := by
      simp [D, edgeSourcePlaneLatticeWeight, edgeSourceOneDimWeight, mul_inv, mul_comm]
    change ‖packet9LatticeProfiles a k i e‖ ≤ _
    rw [packet9LatticeProfiles, packet9_latticeProfile_eq, Complex.norm_real]
    change ‖K⁻¹ * a i k l u‖ ≤ (16 * B / K) * edgeSourcePlaneLatticeWeight (q₀, q₁)
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le), hweight]
    have hDpos : 0 < D := by dsimp [D]; positivity
    calc
      _ ≤ K⁻¹ * ((16 * B) / D) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hDpos).2 (by simpa [mul_comm] using hm)) (by positivity)
      _ = _ := by ring
  constructor
  · calc
      (∑' e, ‖packet9LatticeProfiles a k i e‖) = ∑' p, value p :=
        (splitEdge.symm.tsum_eq (fun e => ‖packet9LatticeProfiles a k i e‖)).symm
      _ ≤ ∑' p, bound p := hv.tsum_le_tsum hpt hb
      _ = (48 * B * W) * K := by
        rw [hb.tsum_prod]
        simp only [bound, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        change (∑' q, ((K * K) * 3) * ((16 * B / K) * edgeSourcePlaneLatticeWeight q)) = _
        simp_rw [← mul_assoc, tsum_mul_left]
        rw [show (∑' q, edgeSourcePlaneLatticeWeight q) = W from rfl]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_left (48 * B * W) (S (0, 0))).trans (le_max_right _ _)) hK.le
  · intro e
    rw [packet9LatticeProfiles, packet9_latticeProfile_eq, Complex.norm_real,
      smoothEdgeAmplitude, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((SchwartzMap.norm_le_seminorm ℝ _ _).trans
      ((ha.2.2.2.2 0 0 i k e.2).trans ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity)

end TiltedIsing.Impl.RG.Weak51
end
