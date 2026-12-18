-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledOmittedDegreeCount
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSeriesBudget
import Mathlib.Tactic

/-! # Summing all arities and positive Taylor orders of an omitted contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem sampledOmitted_arityFactor_succ (Λ : ℝ) (r : ℕ) :
    sampledOmitted_countedArityFactor (r + 1 + 1) Λ =
      2 * ((Λ / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) := by
  have hne : r + 1 + 1 ≠ 1 := by omega
  rw [sampledOmitted_countedArityFactor, ite_eq_right hne]
  rw [show (r + 1 + 1 - 1 : ℕ) = r + 1 by omega,
    show (r + 1 + 1 : ℕ) = r + 2 by omega, pow_succ (1 / 2 : ℝ) (r + 1),
    div_pow, one_pow, div_pow]
  ring

private theorem sampledOmitted_arityScalarSum_le {u θ Λ b : ℝ}
    (hu : 0 ≤ u) (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hb : 0 ≤ b)
    (hSmall : Λ * (u + θ * b) ≤ 1 / 2) :
    let f (r : ℕ) := sampledOmitted_countedArityFactor (r + 1) Λ *
      (((u + θ * b) ^ (r + 1) - u ^ (r + 1)) / θ)
    Summable f ∧ (∑' r, f r) ≤ 6 * b := by
  intro f
  let t := Λ / 2 * (u + θ * b)
  have ht : t ≤ 1 / 4 := by
    have hEq : t = (Λ * (u + θ * b)) / 2 := by dsimp only [t]; ring
    rw [hEq]
    exact (div_le_div_of_nonneg_right hSmall zero_le_two).trans_eq (by norm_num)
  let g (r : ℕ) := ((Λ / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
    (((u + θ * b) ^ (r + 2) - u ^ (r + 2)) / θ)
  have hg := sourceAllocation_fixedMark_branchingMajorant_le hθ hu hb hΛ
    (show t < 1 from ht.trans_lt (by norm_num))
  have hUnit : f 0 = 4 * b := by
    dsimp only [f, Nat.zero_add]
    rw [sampledOmitted_countedArityFactor, ite_eq_left rfl, pow_one, pow_one,
      add_sub_cancel_left, mul_div_cancel_left₀ _ hθ.ne']
  have hTail (r : ℕ) : f (r + 1) = 2 * g r := by
    dsimp only [f, g]
    rw [sampledOmitted_arityFactor_succ, mul_assoc]
  have hArity : Summable f :=
    (summable_nat_add_iff 1).mp ((hg.1.mul_left 2).congr (fun r => (hTail r).symm))
  refine ⟨hArity, ?_⟩
  rw [← hArity.sum_add_tsum_nat_add 1, Finset.sum_range_one, hUnit]
  simp only [hTail, tsum_mul_left]
  have hBound : (∑' r, g r) ≤ b := by
    apply hg.2.trans
    apply (div_le_iff₀ (by linarith only [ht] : 0 < 1 - t)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [ht] : t ≤ 1 - t) hb
  linarith only [hBound]

private theorem sampledOmitted_allocationMass_nonneg
    {u θ Λ : ℝ} (hu : 0 ≤ u) (hθ : 0 ≤ θ) (hΛ : 0 ≤ Λ)
    (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (r m : ℕ) :
    0 ≤ sampledOmitted_countedArityFactor (r + 1) Λ *
      sourceRGFixedMarkAllocationRow θ u v (r + 1) (m + 1) := by
  apply mul_nonneg
  · unfold sampledOmitted_countedArityFactor
    split_ifs <;> positivity
  · unfold sourceRGFixedMarkAllocationRow
    exact Finset.sum_nonneg fun o _ =>
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by split_ifs; exacts [hv _, hu])

private theorem sampledOmitted_allocationRow_sum {k : ℕ} {u θ : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ)
    (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (hs : Summable fun m => v (m + 1)) :
    (Summable fun m => sourceRGFixedMarkAllocationRow θ u v k (m + 1)) ∧
      (∑' m, sourceRGFixedMarkAllocationRow θ u v k (m + 1)) =
        (((u + θ * ∑' m, v (m + 1)) ^ k - u ^ k) / θ) := by
  unfold sourceRGFixedMarkAllocationRow
  exact sourceAllocation_fixedMark_tsum_of_summable hθ hu v hv hs

private theorem sampledOmitted_allocationMass_row
    {u θ : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) (Λ : ℝ)
    (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (hs : Summable fun m => v (m + 1)) (r : ℕ) :
    let a (m : ℕ) := sampledOmitted_countedArityFactor (r + 1) Λ *
      sourceRGFixedMarkAllocationRow θ u v (r + 1) (m + 1)
    Summable a ∧ (∑' m, a m) = sampledOmitted_countedArityFactor (r + 1) Λ *
      (((u + θ * ∑' m, v (m + 1)) ^ (r + 1) - u ^ (r + 1)) / θ) := by
  intro a
  have hAlloc := sampledOmitted_allocationRow_sum (k := r + 1) hu hθ v hv hs
  exact ⟨hAlloc.1.mul_left _, tsum_mul_left.trans (congrArg (_ * ·) hAlloc.2)⟩

private theorem sampledOmitted_sum_arityRows
    (a : ℕ × ℕ → ℝ) (f : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (h : ∀ r, Summable (fun m => a (r, m)) ∧ (∑' m, a (r, m)) = f r)
    (hf : Summable f) {b : ℝ} (hb : ∑' r, f r ≤ b) :
    Summable a ∧ (∑' p, a p) ≤ b := by
  have hOuter := hf.congr (fun r => (h r).2.symm)
  have hSA := (summable_prod_of_nonneg ha).mpr ⟨fun r => (h r).1, hOuter⟩
  exact ⟨hSA, (hSA.tsum_prod.trans (tsum_congr fun r => (h r).2)).trans_le hb⟩

/-- The scalar allocation majorant at the certified arity cap sums over
every arity, with one term for the unary row. -/
theorem sampledOmitted_allocationAllArities_le
    {u θ Λ : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) (hΛ : 0 ≤ Λ)
    (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) (hs : Summable fun m => v (m + 1))
    (hSmall : Λ * (u + θ * ∑' m, v (m + 1)) ≤ 1 / 2) :
    let a (p : ℕ × ℕ) := sampledOmitted_countedArityFactor (p.1 + 1) Λ *
      sourceRGFixedMarkAllocationRow θ u v (p.1 + 1) (p.2 + 1)
    Summable a ∧ (∑' p, a p) ≤ 6 * ∑' m, v (m + 1) := by
  intro a
  let b := ∑' m, v (m + 1)
  have hb : 0 ≤ b := tsum_nonneg fun m => hv _
  let f (r : ℕ) := sampledOmitted_countedArityFactor (r + 1) Λ *
    (((u + θ * b) ^ (r + 1) - u ^ (r + 1)) / θ)
  have hf : Summable f ∧ (∑' r, f r) ≤ 6 * b :=
    sampledOmitted_arityScalarSum_le hu hθ hΛ hb hSmall
  exact sampledOmitted_sum_arityRows a f
    (fun p => sampledOmitted_allocationMass_nonneg hu hθ.le hΛ v hv p.1 p.2)
    (sampledOmitted_allocationMass_row hu hθ Λ v hv hs) hf.1 hf.2

/-- The packed disc turns the fixed-tuple mass bound into one summable
majorant for all datums and positive Taylor orders. -/
theorem sampledOmitted_supportTsum_le_of_tuple
    {I E : Type*} [Fintype E] {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hPack : (Fintype.card E : ℝ) * r ≤ R)
    (a : (m : ℕ) → (Fin m → E) → I → ℝ) (B : ℕ → ℝ)
    (ha : ∀ m e i, 0 ≤ a m e i) (hB : ∀ m, 0 ≤ B m)
    (hSum : Summable fun m => B (m + 1))
    (hRow : ∀ m (e : Fin (m + 1) → E), Summable (a (m + 1) e) ∧
      (∑' i, a (m + 1) e i) * R ^ (m + 1) ≤ B (m + 1)) :
    let f (u : I × ℕ) := (∑ e : Fin (u.2 + 1) → E, a (u.2 + 1) e u.1) * r ^ (u.2 + 1)
    Summable f ∧ (∑' u, f u) ≤ ∑' m, B (m + 1) := by
  intro f
  have hS : Summable f := sourceRGFixedMarkSupport_majorant_summable hR hr hPack a B ha hB hSum hRow
  have hSwap : Summable (fun u : ℕ × I => f (u.2, u.1)) := hS.prod_symm
  refine ⟨hS, ?_⟩
  rw [← (Equiv.prodComm ℕ I).tsum_eq f]
  change (∑' u : ℕ × I, f (u.2, u.1)) ≤ _
  rw [hSwap.tsum_prod]
  apply hSwap.prod.tsum_le_tsum _ hSum
  intro m
  change (∑' i, (∑ e : Fin (m + 1) → E, a (m + 1) e i) * r ^ (m + 1)) ≤ _
  rw [tsum_mul_right, Summable.tsum_finsetSum (fun e _ => (hRow m e).1)]
  let c := B (m + 1) / R ^ (m + 1)
  have hrow (e : Fin (m + 1) → E) : (∑' i, a (m + 1) e i) ≤ c :=
    (le_div_iff₀ (pow_pos hR _)).mpr (hRow m e).2
  calc
    _ ≤ (∑ _ : Fin (m + 1) → E, c) * r ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun e _ => hrow e) (pow_nonneg hr _)
    _ = c * ((Fintype.card E : ℝ) * r) ^ (m + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
      ring
    _ ≤ c * R ^ (m + 1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hr) hPack _) (div_nonneg (hB _) (pow_nonneg hR.le _))
    _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')

/-- Sum one omitted Wick selection over all positive source orders and
arities on the same packed disc. The majorant stays in the fixed-mark
engineering units of the planar color rows. -/
theorem sampledOmitted_wickSupport_le_of_allocation
    {I : ℕ → Type*} {E : Type*} [Fintype E]
    {u θ Λ b R radius ε : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) (hΛ : 0 ≤ Λ)
    (hb : 0 ≤ b) (hR : 0 < R) (hr : 0 ≤ radius) (hPack : (Fintype.card E : ℝ) * radius ≤ R / 2)
    (hε : 0 ≤ ε) (hSmall : Λ * (u + θ * b) ≤ 1 / 2)
    (mass : (m : ℕ) → (Fin m → E) → ((r : ℕ) × I r) → ℝ)
    (hMass : ∀ m e i, 0 ≤ mass m e i)
    (hRows : ∀ r m (e : Fin (m + 1) → E),
      Summable (fun i : I r => mass (m + 1) e ⟨r, i⟩) ∧
        (∑' i : I r, mass (m + 1) e ⟨r, i⟩) ≤
          ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
            sourceRGFixedMarkAllocationRow θ u (fun k => b / R ^ k) (r + 1) (m + 1))) :
    let row (p : ((r : ℕ) × I r) × ℕ) :=
      (∑ e : Fin (p.2 + 1) → E, mass (p.2 + 1) e p.1) * radius ^ (p.2 + 1)
    Summable row ∧ (∑' p, row p) ≤ ε * (6 * b) := by
  classical
  intro row
  let v (m : ℕ) := b * (1 / 2 : ℝ) ^ m
  let a (p : ℕ × ℕ) := sampledOmitted_countedArityFactor (p.1 + 1) Λ *
    sourceRGFixedMarkAllocationRow θ u v (p.1 + 1) (p.2 + 1)
  have hv (m : ℕ) : 0 ≤ v m := mul_nonneg hb (pow_nonneg (by norm_num) _)
  have hGeo : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hVS : Summable (fun m => v (m + 1)) := ((summable_nat_add_iff 1).mpr hGeo).mul_left b
  have hV : (∑' m, v (m + 1)) = b := by
    simp only [v, pow_succ, ← mul_assoc, tsum_mul_right, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    ring
  obtain ⟨hAS, hAB⟩ := sampledOmitted_allocationAllArities_le hu hθ hΛ v hv hVS (by rwa [hV])
  change Summable a at hAS
  have hSwap : Summable (fun p : ℕ × ℕ => a (p.2, p.1)) := hAS.prod_symm
  have ha (p : ℕ × ℕ) : 0 ≤ a p :=
    sampledOmitted_allocationMass_nonneg hu hθ.le hΛ v hv p.1 p.2
  have hRadius (k : ℕ) : (b / R ^ k) * (R / 2) ^ k = v k := by
    change (b / R ^ k) * (R / 2) ^ k = b * (1 / 2 : ℝ) ^ k
    rw [show R / 2 = R * (1 / 2) by ring, mul_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  let cap (m : ℕ) := ε * ∑' r, a (r, m - 1)
  have hcap (m : ℕ) : 0 ≤ cap m := mul_nonneg hε (tsum_nonneg fun _ => ha _)
  have hCapS : Summable (fun m => cap (m + 1)) := by
    simpa only [cap, Nat.add_sub_cancel] using hSwap.prod.mul_left ε
  have hRow (m : ℕ) (e : Fin (m + 1) → E) :
      Summable (mass (m + 1) e) ∧
        (∑' i, mass (m + 1) e i) * (R / 2) ^ (m + 1) ≤ cap (m + 1) := by
    have hp := pow_pos (half_pos hR) (m + 1)
    have hBound (r : ℕ) :
        (∑' i : I r, mass (m + 1) e ⟨r, i⟩) * (R / 2) ^ (m + 1) ≤ ε * a (r, m) := by
      refine (mul_le_mul_of_nonneg_right (hRows r m e).2 hp.le).trans_eq ?_
      change (ε * (_ * sourceRGFixedMarkAllocationRow θ u (fun k => b / R ^ k)
        (r + 1) (m + 1))) * (R / 2) ^ (m + 1) = _
      rw [mul_assoc, mul_assoc, ← sourceRGFixedMarkAllocationRow_mul_radius]
      simp only [hRadius, a]
    have hScaled := ((hSwap.prod_factor m).mul_left ε).of_nonneg_of_le
      (fun r => mul_nonneg (tsum_nonneg fun i => hMass _ _ ⟨r, i⟩) hp.le) hBound
    have hUnscaled := hScaled.mul_right ((R / 2) ^ (m + 1))⁻¹
    have hFibre : Summable (fun r => ∑' i : I r, mass (m + 1) e ⟨r, i⟩) := by
      simpa only [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one] using hUnscaled
    have hS : Summable (mass (m + 1) e) :=
      (summable_sigma_of_nonneg (hMass _ e)).mpr ⟨fun r => (hRows r m e).1, hFibre⟩
    refine ⟨hS, ?_⟩
    rw [hS.tsum_sigma, ← tsum_mul_right, show cap (m + 1) = ε * ∑' r, a (r, m) by
      simp only [cap, Nat.add_sub_cancel], ← tsum_mul_left]
    exact hScaled.tsum_le_tsum hBound ((hSwap.prod_factor m).mul_left ε)
  obtain ⟨hS, hMassTotal⟩ := sampledOmitted_supportTsum_le_of_tuple (half_pos hR) hr hPack
    mass cap hMass hcap hCapS hRow
  refine ⟨hS, hMassTotal.trans ?_⟩
  simp only [cap, Nat.add_sub_cancel, tsum_mul_left]
  rw [← hSwap.tsum_prod]
  apply mul_le_mul_of_nonneg_left _ hε
  refine ((Equiv.prodComm ℕ ℕ).tsum_eq a).trans_le ?_
  exact hAB.trans_eq (congrArg (6 * ·) hV)

end TiltedIsing.Impl.Transfer

end
