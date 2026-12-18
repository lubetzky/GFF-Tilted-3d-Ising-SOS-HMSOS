-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTwoSourcePredecessors
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

/-! # Prepared positive sectors of order at least two -/

public section

open Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

private theorem routeB_higherSourceWeight_mul_inverseFieldPower_le
    {m : ℕ} (r : Item5RelativeSourceSlot m) (κ b s : ℝ) (u : Pt)
    (hb : 0 ≤ b) (hs : 0 < s) {ζ : ℂ} (hζ : ‖ζ⁻¹‖ ≤ 2) :
    r.weight κ b s s u * ‖ζ⁻¹ ^ ((r.1+2)/2)‖ₑ ≤ r.weight κ (2*b) s s u := by
  let n := r.1 + 2
  let p := item5TranslateSourcePlacement n m 0 u r.2.1
  let w := s ^ (-engineeringDimension n (m + 1)) * (s ^ jetWordOrder r.2.2 *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val)))))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hp : ‖ζ⁻¹ ^ (n/2)‖ ≤ (2 : ℝ)^n := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hζ _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hb' : 0 ≤ b^n / (n.factorial : ℝ) * w := by positivity
  simp only [Item5RelativeSourceSlot.weight, mul_assoc]
  change ENNReal.ofReal (b^n / (n.factorial : ℝ) * w) * ‖ζ⁻¹ ^ (n/2)‖ₑ ≤
    ENNReal.ofReal ((2*b)^n / (n.factorial : ℝ) * w)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hb']
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ b^n / (n.factorial : ℝ) * w * 2^n := mul_le_mul_of_nonneg_left hp hb'
    _ = _ := by rw [mul_pow]; ring

/-- A prepared row of order at least two only has the normalized remainder input.
A factor two in its degree price pays the inverse-field normalization. -/
theorem Item5PrimitivePrefix.higherSourcePrepared_env_of_prefix
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j m : ℕ) (hm : 0 < m)
    {κ b : ℝ} (hb : 0 ≤ b) (hInv : ‖(1 + (B.history j).2)⁻¹‖ ≤ 2) {C : ℝ≥0∞} :
    let s := infraredScale D.shell j
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ (2*b) s s u *
        ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ) C →
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ b s s u * ‖B.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ) C := by
  intro s hEnv
  refine hEnv.of_le ?_ le_rfl
  intro u r
  let p := r.atAnchor u
  change r.weight κ b s s u * ‖B.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ ≤
    r.weight κ (2*b) s s u *
      ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ
  have hLength : p.word.length = m + 1 := by simp [p, Item5RelativeSourceSlot.atAnchor]
  have hPower := routeB_higherSourceWeight_mul_inverseFieldPower_le r κ b s u hb
    (show 0 < s from div_pos D.shell.dStar.property (by positivity)) hInv
  cases hw : p.word with
  | nil => simp [hw] at hLength
  | cons e es =>
    cases ht : es with
    | nil =>
      simp [hw, ht] at hLength
      omega
    | cons f fs =>
      simp only [sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize,
        List.cons_ne_nil, and_false, ite_false, add_zero, Item5Expansion.positiveWords, enorm_mul]
      change r.weight κ b s s u * (‖(1 + (B.history j).2)⁻¹ ^ (p.degree/2)‖ₑ * _) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul' hPower le_rfl

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The untagged common-predecessor estimate pays the higher-source prepared
sector of a single expansion on the whole relative lattice. The same
cutoff exhaustion identifies the resulting prefix. -/
theorem higherSourcePrepared_env_of_commonPredecessor
    {D : KernelChart} (P : Item5PrescribedExpansion D)
    {κ κ₀ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ M δ E ET S ST : ℝ} {J j m : ℕ} (hm : 0 < m)
    (hValid : ∀ k, D.sampler.Valid D.shell (k+1))
    (hτ : 0 ≤ τ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hP : P.Admissible κ₀ (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 J)
    (hDiff : P.DifferenceBudget P κ₀ (2*b) ρ c₁ cΓ M 0 0 (fun _ => 0) J)
    (pred : Item5CommonPredecessorBounds D κ₀ ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ m E ET S ST)
    (hj : j ≤ J) (hInv : ‖(1 + (P.toPrimitive.history j).2)⁻¹‖ ≤ 2)
    (hsource : ∀ f n a x, Tendsto (fun F : Item5Cutoff =>
      (P.toPrimitive.centeredPrefix F.1 j).source f n a x) Item5Cutoff.exhaustion
      (𝓝 (P.toPrimitive.sourcePrefix j f n a x))) :
    let B := P.toPrimitive
    let s := infraredScale D.shell j
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ (b/2) s s u * ‖B.sourcePrepared j p.word p.degree p.legs p.positions‖ₑ)
      (ENNReal.ofReal S) := by
  intro B s
  let tags : Set (Option ℕ) := ∅
  have hTag : P.OrdinaryEndpointBudget κ₀ (2*b) J tags 0 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  have hOcc (F : Item5Cutoff) :
      Env (item5RelativeOccurrenceRow (B.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder B j m) F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s s) (ENNReal.ofReal S) := by
    have h := (pred P P J F tags hδ hδε le_rfl le_rfl hP hP
      hDiff hTag hTag
        none j (Nat.zero_le j) hj false).2.2.1 B (.inl rfl)
    simpa only [Bool.false_eq_true, false_implies, ite_false, zero_mul, Real.rpow_zero, one_pow,
      one_mul] using h.2
  have hMoving := B.relativeRemainder_env_exhaustion_of_occurrences j m hValid
    (D.item5PositiveAddressTransport.remainder B j) κ b s s hτ hOcc
  have hPrefix := B.sourcePrefix_env_of_movingRemainder j m κ b s s hsource hMoving
  apply B.higherSourcePrepared_env_of_prefix j m hm (div_nonneg hb (by norm_num)) hInv
  simpa only [show (2 : ℝ) * (b/2) = b by ring] using hPrefix

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
