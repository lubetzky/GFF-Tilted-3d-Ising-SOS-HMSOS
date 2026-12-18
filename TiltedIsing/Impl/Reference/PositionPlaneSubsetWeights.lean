-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.Reference.LabelledPretrim
import Mathlib.Tactic

/-! # Engineering weights of the shared plane Wick subsets -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The number of endpoint derivative factors in a contraction is paid
at the incoming shell radius. The extra factor two per derivative costs
at most sixteen for each contracted field pair. -/
theorem NativePositionRetainedSubset.contractedDerivativeCost_le
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i l, (dirs i l).length ≤ 2) :
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    (2 : ℝ)^(ordinaryJetOrder d + ordinaryJetOrder e) ≤ 16^K.pairs := by
  intro d e
  have hDegree (g : Fin K.pairs → List (Fin 2)) (hg : ∀ l, (g l).length ≤ 2) :
      ordinaryJetOrder g ≤ K.pairs * 2 := by
    unfold ordinaryJetOrder
    calc
      _ ≤ ∑ _ : Fin K.pairs, 2 := Finset.sum_le_sum fun l _ => hg l
      _ = _ := by simp
  have hd := hDegree d fun _ => hDirs _ _
  have he := hDegree e fun _ => hDirs _ _
  rw [show (16 : ℝ) = 2^4 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem plane_subset_scale
    (a B G R : ℝ) (hR : 0 < R) (r q n k l : ℕ) (hq : r ≤ q) :
    (a * Real.sqrt R)^n * R^l *
      ((B/R)^r * (G*R)^(q-r) * (2*R)^k) =
      ((Real.sqrt R)^(2*q+n) * R^(k+l) / R^(2*r)) *
        (a^n * B^r * G^(q-r) * 2^k) := by
  rw [pow_add (Real.sqrt R), pow_mul (Real.sqrt R) 2 q, Real.sq_sqrt hR.le,
    pow_add R k l, Nat.mul_comm 2 r, pow_mul R r 2, mul_pow a, div_pow B, mul_pow G,
    mul_pow (2 : ℝ)]
  have hPower : R^q = R^r * R^(q-r) := by
    rw [← pow_add, Nat.add_sub_of_le hq]
  rw [hPower]
  field_simp [hR.ne']

/-- Installing the surviving engineering factors in a plane subset
bound leaves the same derivative and field powers as the product of
incoming rows. The constants have the same degree reserve as the
torus subset estimate. -/
theorem NativePositionRetainedSubset.planeCost_le
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i l, (dirs i l).length ≤ 2) (hq : r ≤ K.pairs)
    (a B G R : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B) (hG : 0 ≤ G) (hR : 0 < R) :
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    (a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)) *
        ((B/R)^r * (G*R)^(K.pairs-r) * (2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)) ≤
      ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, ordinaryJetOrder (dirs i)) / R^(2*r)) *
        (a^K.degree * (16*B)^r * (16*G)^(K.pairs-r)) := by
  intro d e
  have hDegree : 2*K.pairs + K.degree = ∑ i, f i := by
    simpa only [two_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, add_assoc] using
      Fintype.card_congr K.pick
  have hOrder : ordinaryJetOrder d + ordinaryJetOrder e + ordinaryJetOrder (K.directions dirs) =
      ∑ i, ordinaryJetOrder (dirs i) := by
    rw [ordinaryJetOrder_eq_retained_add_contracted K.pick dirs]
    exact Nat.add_assoc _ _ _
  rw [plane_subset_scale a B G R hR r K.pairs K.degree _ _ hq, hDegree, hOrder]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ a^K.degree * B^r * G^(K.pairs-r) * 16^K.pairs :=
      mul_le_mul_of_nonneg_left (K.contractedDerivativeCost_le dirs hDirs) (by positivity)
    _ = _ := by
      rw [show (16 : ℝ)^K.pairs = 16^r * 16^(K.pairs-r) by
        rw [← pow_add, Nat.add_sub_of_le hq], mul_pow, mul_pow]
      ring

end TiltedIsing.Impl.Reference.Packet7R1
