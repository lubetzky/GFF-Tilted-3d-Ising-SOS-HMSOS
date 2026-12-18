-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import Mathlib.Tactic

/-! # Inherited numerator masses on the original field cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- The inherited numerator is bounded before the outgoing trim or
divisor at every positive source order. The full-order tagged term also
accounts for a distinct untouched sibling. The same estimate covers all
ordered allocations and includes zero tag activity and zero change cost. -/
theorem Item5PrescribedExpansion.sourceFieldMarksAtPin_inherited_le_of_predecessors
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q d B₀ Btag₀ E ET K : ℝ} {J m : ℕ}
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide) (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hB₀ : 0 ≤ B₀) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (tags : Set (Option ℕ)) (hTags : X.OrdinaryEndpointBudget κWide bWide J tags q)
    (F : Item5Cutoff) (j : ℕ) (hJ : j + 1 ≤ J) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j + 1)
    (B V : Bool → ℕ → ℝ) (hB : ∀ a u, u ≤ m → 0 ≤ B a u)
    (hK : 1 ≤ K) (hK₀ : B₀ ≤ K) (hKtag₀ : Btag₀ ≤ K)
    (hKB : ∀ a u, u ≤ m →
      B a u + (if a then 0 else inheritedSingletonConstant b Cs) ≤ K)
    (hKV : ∀ a u, u < m → V a u ≤ K) :
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let old := birth.elim P (fun k => P.replaceBefore Q k)
    let new := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let T := D.item5PositiveAddressTransport
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let N₀ (A : Item5RemainderSlot → Item5AddressFamily) (tag : Bool) :=
      Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (w tag)) κ b s s
    let N (A : Item5RemainderSlot → Item5AddressFamily)
        (pull : Item5RelativeOccurrenceTransport A) (tag : Bool) (u : ℕ) (cap : ℝ) :=
      Env (item5RelativeOccurrenceRow A (pull u) F (w tag) κ b s s) (ENNReal.ofReal cap)
    let G := (2 : ℝ) ^ (η * (j + 1 : ℕ))
    let V' (tag : Bool) u := if u = m then (if tag then ET else E) else V tag u
    let activity (tag : Bool) := if tag then q else 1
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let lam := c₁ / cΓ
    let L := ((ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m).toReal + 1
    let Cb := max 1 (2 * lam * U ^ 2)
    U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
    (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag,
      N₀ (Z.addressRemainder (j + 1)) tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
    (∀ tag, N₀ (old.addressRemainderChange new (j + 1)) tag ≤
      ENNReal.ofReal (d * activity tag * (if tag then Btag₀ else B₀))) →
    (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag u, u ≤ m →
      N (Z.addressRemainder (j + 1)) (T.remainder Z (j + 1)) tag u
        (activity tag * G ^ (u + 1) * B tag u)) →
    (∀ tag u, u ≤ m → N (old.addressRemainderChange new (j + 1))
      (T.marked old new (j + 1)) tag u (d * activity tag * G ^ (u + 1) * V' tag u)) →
    ∀ (tag : Bool) (u : Pt),
      item5SourceAddressMassAtPin (fun p =>
        (old.addressFieldMarks new (j + 1) p (old.addressRemainder (j + 1))
          (new.addressRemainder (j + 1)) (old.addressRemainderChange new (j + 1))).cutoffMass F (w tag))
        κ b s t m u ≤ ENNReal.ofReal
          (((item5SourceUnaryCost cΓ b + Cb * δ) * (if tag then ET else E) +
            (if tag then Cb * E + U * L else L)) * activity tag * G ^ (m + 1) * d) := by
  intro P Q old new s t T keep w N₀ N G V' activity U lam L Cb hUδ hLam hOrd hOrdMark hSide hChanged tag u
  have hWide : κ ≤ κWide :=
    (le_add_of_nonneg_right hτ).trans ((le_mul_of_one_le_right (add_nonneg hκ hτ)
      (show (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) from Real.le_sqrt_of_sq_le (by simp))).trans hrate)
  let C := if tag then ET else E
  let f := activity tag * G ^ (m + 1) * d
  let extra := if tag then Cb * E + U * L else L
  have hact : 0 ≤ activity tag := by cases tag <;> simp [activity, hq]
  have hf : 0 ≤ f := by unfold f; positivity
  have hC : 0 ≤ C := by cases tag <;> simp [C, hE, hET]
  have hCb : 0 ≤ Cb := zero_le_one.trans (le_max_left ..)
  have hU : 0 ≤ U := zero_le_one.trans (le_max_left ..)
  have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hExtra : 0 ≤ extra := by
    cases tag <;> simp only [extra, Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hCu := item5SourceUnaryCost_nonneg (b := b) hcΓ.le
  have hp : N (old.addressRemainderChange new (j + 1)) (T.marked old new (j + 1)) tag m (C * f) := by
    have h := hChanged tag m le_rfl
    rwa [show d * activity tag * G ^ (m + 1) * V' tag m = C * f by
      simp only [V', ite_eq_left rfl, C, f]
      ring] at h
  obtain ⟨leftBranch, taggedBranch⟩ := X.sourceWickBranch_env_of_admissible Y hX hκ hτ hrate hb
    hc₁ hcΓ hM hCs hδ hq hd hB₀ hE hET hsmall hzδ hdegree tags hTags F j hJ birth hbirth B V
    hB hK hK₀ hKtag₀ hKB hKV hUδ hLam hOrd hOrdMark hSide hChanged
  let cap (flag : Bool) := ENNReal.ofReal
    ((if flag then item5SourceUnaryCost cΓ b * C else Cb * δ * C + extra) * f)
  have hun := X.sourceWickUnary_env_of_admissible Y hX hκ hWide (zero_lt_one.trans_le hb)
    hsmall hdegree F τ m (keep tag) (j + 1) (Nat.succ_pos j) hJ birth hbirth hp
  have hu : Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) true)
      (T.wick old new (j + 1) true m) F (w tag) κ b s t) (cap true) := by
    refine hun.of_le (fun _ _ => le_rfl) ?_
    simp only [cap, ite_true, mul_assoc (item5SourceUnaryCost cΓ b) C f]
    rw [ENNReal.ofReal_mul hCu]
    have htwo : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hCu htwo)) _
  have hbr : Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) false)
      (T.wick old new (j + 1) false m) F (w tag) κ b s t) (ENNReal.ofReal ((Cb * δ * C + extra) * f)) := by
    cases tag
    · have he : (Cb * δ * E + L) * G ^ (m + 1) * d =
          (Cb * δ * C + extra) * f := by
        simp only [C, extra, f, activity, Bool.false_eq_true, ite_false, one_mul, mul_assoc]
      unfold L item5SourceAllocationCount at he
      with_reducible exact leftBranch.of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal he))
    · have he : (Cb * δ * ET + Cb * E + U * L) * q * G ^ (m + 1) * d =
          (Cb * δ * C + extra) * f := by
        simp only [C, extra, f, activity, ite_true, add_assoc, mul_assoc]
      unfold L item5SourceAllocationCount at he
      with_reducible exact taggedBranch.of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal he))
  have hcap (flag : Bool) :
      Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) flag)
        (T.wick old new (j + 1) flag m) F (w tag) κ b s t) (cap flag) := by
    cases flag
    · exact hbr
    · exact hu
  refine (old.sourceFieldMarksAtPin_le_of_wickEnvelopes new (j + 1) m F κ b τ (keep tag) cap hcap u).trans_eq ?_
  simp only [cap, Bool.false_eq_true, ite_true, ite_false]
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCu hC) hf)
    (mul_nonneg (add_nonneg (by positivity) hExtra) hf)]
  congr 1
  change item5SourceUnaryCost cΓ b * C * f + (Cb * δ * C + extra) * f =
    ((item5SourceUnaryCost cΓ b + Cb * δ) * C + extra) * activity tag * G ^ (m + 1) * d
  unfold f
  ring

end TiltedIsing.Impl.RG.Packet3
