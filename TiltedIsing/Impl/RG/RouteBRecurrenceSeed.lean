-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceAssembly
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import Mathlib.Tactic

/-! # Seed of the two-cap recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem geometricActivity_le (j : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    activities j (3 / 4) Q (fun t => Q * decay (1 / 32) ^ t) ≤
      (Q * (1 + (1 - decay (3 / 4) / decay (1 / 32))⁻¹) * 2 ^ (1 / 32 : ℝ)) *
        (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ)) := by
  let r := decay (3 / 4)
  let t := decay (1 / 32)
  have hr := decay_pos (3 / 4)
  have ht := decay_pos (1 / 32)
  have hrt : r < t := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have htj : t ^ j = (2 : ℝ) ^ (1 / 32 : ℝ) *
      (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ)) := by
    unfold t
    rw [decay_pow, ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [mul_assoc, ← htj]
  unfold activities
  simp only [Packet3.memory, ← decay_pow, Nat.sub_zero]
  change Q * r ^ j + (∑ k ∈ Finset.range (j + 1), r ^ (j - k) * (Q * t ^ k)) ≤ _
  have hsum :
      (∑ k ∈ Finset.range (j + 1), r ^ (j - k) * (Q * t ^ k)) =
        Q * ∑ k ∈ Finset.range (j + 1), r ^ (j - k) * t ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  calc
    _ ≤ Q * t ^ j + Q * ((1 - r / t)⁻¹ * t ^ j) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt.le _) hQ)
        (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hr.le ht hrt j) hQ)
    _ = _ := by ring

/-- Sum the marked predecessor budget over chronological switches on
one cutoff. The testing estimate is applied before collecting the
geometric memory. -/
theorem packet9RouteB_markedIncoming_le_of_commonPredecessors
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ} {q : ℕ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q E ET S ST)
    (P Y : Item5PrescribedExpansion G) (j : ℕ) (F : Item5Cutoff)
    {δ Q L : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hQ : 0 ≤ Q)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q
      (fun t => Q * decay (1 / 32) ^ t) (j + 1))
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (hb : 0 ≤ b) (hE : 0 ≤ E) (hL : 0 ≤ L) :
    let s := infraredScale G.shell (j + 1)
    (∀ (U : Item5RemainderSlot → Item5AddressFamily)
      (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot q),
        (U (r.atAnchor 0)).Ix ≃ (U (r.atAnchor u)).Ix) (c : ENNReal),
      Env (item5RelativeOccurrenceRow U pull F
        (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)) κ b s s) c →
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) U)
        A κ b s ≤ ENNReal.ofReal L * c) →
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none ≤
      ENNReal.ofReal (L * E *
        (Q * (1 + (1 - decay (3 / 4) / decay (1 / 32))⁻¹) * 2 ^ (1 / 32 : ℝ)) *
        (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ))) := by
  intro s hTest
  let gain : ℕ → ℝ := fun t => Q * decay (1 / 32) ^ t
  let f (t : Option (Fin (j + 1))) : ℝ :=
    (t.elim Q (gain ∘ Fin.val)) * memory (3 / 4) j (t.elim 0 Fin.val)
  have hf (t : Option (Fin (j + 1))) : 0 ≤ f t := by
    cases t <;> unfold f gain memory <;> simp only [Option.elim_none, Option.elim_some, Function.comp_apply]
    · positivity
    · exact mul_nonneg (mul_nonneg hQ (pow_nonneg (decay_pos _).le _)) (by positivity)
  have hfsum : (∑ t, f t) = activities j (3 / 4) Q gain := by
    rw [Fintype.sum_option]
    unfold activities
    congr 1
    change (∑ i : Fin (j + 1), gain i.val * memory (3 / 4) j i.val) = _
    refine (Fin.sum_univ_eq_sum_range (fun n => gain n * memory (3 / 4) j n) (j + 1)).trans ?_
    apply Finset.sum_congr rfl
    intro n hn
    exact mul_comm _ _
  have hgeo := geometricActivity_le j hQ
  rw [packet9RouteBTailIncomingMass_marked_eq_sum Y P A F hb j]
  let X := P.toPrimitive
  let Z := Y.toPrimitive
  let R : Option (Fin (j + 1)) → ℕ → Item5RemainderSlot → Item5AddressFamily
    | none => X.addressRemainderChange (X.replaceBefore Z 0)
    | some t => (X.replaceBefore Z t.val).addressRemainderChange (X.replaceBefore Z (t.val + 1))
  change (∑ t, packet9TestedPositiveCoverMass
    (packet9RemainderCutoffKernel G F τ (fun _ => True) (R t (j + 1))) A κ b s) ≤ _
  have noTags (U : Item5PrescribedExpansion G) :
      U.OrdinaryEndpointBudget κWide (2 * b) (j + 1) ∅ 1 := by
    simp [Item5PrescribedExpansion.OrdinaryEndpointBudget]
  have hrow (t : Option (Fin (j + 1))) :
      packet9TestedPositiveCoverMass
        (packet9RemainderCutoffKernel G F τ (fun _ => True) (R t (j + 1))) A κ b s ≤
      ENNReal.ofReal (L * E * f t) := by
    let birth := t.map Fin.val
    have hj : birth.getD 0 ≤ j := by
      cases t with
      | none => exact Nat.zero_le _
      | some t => exact Nat.le_of_lt_succ t.isLt
    let old := birth.elim X (X.replaceBefore Z)
    let new := X.replaceBefore Z (birth.elim 0 Nat.succ)
    have hr : R t = old.addressRemainderChange new := by cases t <;> rfl
    have hEnv := (hCommon P Y (j + 1) F ∅ hδ hδε zero_le_one le_rfl hP hY hD
      (noTags P) (noTags Y) birth j hj (Nat.le_succ _) false).1
    have hEnv' : Env (item5RelativeOccurrenceRow (old.addressRemainderChange new (j + 1))
        (G.item5PositiveAddressTransport.marked old new (j + 1) q) F
        (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)) κ b s s)
        (ENNReal.ofReal (E * f t)) := by
      cases t <;> simpa only [birth, old, new, X, Z, f, gain, Option.map_none, Option.map_some,
        Option.elim_none, Option.elim_some, Option.getD_none, Option.getD_some,
        Function.comp_apply, Bool.false_eq_true, false_implies, ite_false, zero_mul,
        Real.rpow_zero, one_pow, mul_one, mul_assoc] using hEnv
    rw [hr]
    exact (hTest _ _ _ hEnv').trans_eq (by
      rw [← ENNReal.ofReal_mul hL, mul_assoc])
  refine (Finset.sum_le_sum fun t _ => hrow t).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by have := hf t; positivity),
    ← Finset.mul_sum, hfsum]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (mul_assoc _ _ _).symm

/-- At the restart scale, sum the tested masses over the genuine
chronological switches using the marked part of the common predecessor
estimate. The same reserve also supplies the unmarked seed. -/
theorem packet9RouteB_markedSeed_le_of_commonPredecessors
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ} {m q : ℕ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q E ET S ST)
    (P Y : Item5PrescribedExpansion G) (j : ℕ) (F : Item5Cutoff)
    {δ Q B C θ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hQ : 0 ≤ Q)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q
      (fun t => Q * decay (1 / 32) ^ t) (j + 1))
    (a : Fin m → EdgeSourceProfiles) (slots : Fin (q + 1) ↪ Fin m) (k : ℕ+)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hE : 0 ≤ E) (hθ : 0 ≤ θ)
    (hMass : (∑' e, ‖packet9LatticeProfiles a k (slots 0) e‖) ≤ B * (k : ℕ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / (k : ℕ))
    (hC : 2 * B ^ (q + 1) * E *
      (Q * (1 + (1 - decay (3 / 4) / decay (1 / 32))⁻¹) * 2 ^ (1 / 32 : ℝ)) ≤ C) :
    let s := infraredScale G.shell (j + 1)
    1 ≤ (k : ℕ) * s → (k : ℕ) * s < 2 →
    packet9RouteBTailIncomingMass Y P (packet9LatticeProfiles (a ∘ slots) k)
      F κ b τ (j + 1) none ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ (j + 1) q none *
        (C * G.shell.dStar.val ^ (2 * θ * (q : ℝ)))) := by
  intro s hObs hObs'
  let A := packet9LatticeProfiles (a ∘ slots) k
  have hC₀ : 0 ≤ C := by
    have hr : decay (3 / 4) < decay (1 / 32) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have hh := sub_nonneg.mpr ((div_lt_one (decay_pos _)).mpr hr).le
    exact le_trans (by positivity) hC
  apply packet9RouteB_markedSubwordSeed_le Y P A F j hθ hC₀
  have hkernel :
      packet9TestedPositiveCoverMass (Item5Observation.kernel (fun o =>
        ((Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j o).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True))).toReal) 1) A κ b s =
      packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none := by
    unfold packet9RouteBTailIncomingMass packet9TestedPositiveCoverMass
    refine tsum_congr fun n => tsum_congr fun e => tsum_congr fun l => tsum_congr fun x => ?_
    rw [List.ofFn_succ]
    rfl
  change _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ)))
  rw [hkernel]
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  refine (packet9RouteB_markedIncoming_le_of_commonPredecessors hCommon P Y j F
    hδ hδε hQ hP hY hD A hb hE (by positivity : 0 ≤ 2 * B ^ (q + 1)) ?_).trans ?_
  · intro U pull c hEnv
    exact packet9_testedRestartSide_le_of_occurrenceEnvelope (a ∘ slots) k F U pull
      (fun _ => True) hs hb hB hObs hObs' hMass (fun i => hPoint (slots i)) hEnv
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))

/-- The seed for both caps on every ordered subword at the common
observation restart. The caps can be increased during uniform assembly. -/
theorem packet9RouteB_twoCapSeed_of_commonPredecessors
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M b ε B₀ δ Q B θ : ℝ} {m : ℕ}
    {κ τ E ET S ST C cap side : ℕ → ℝ}
    (hCommon : ∀ q, Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M (κ q) (τ q) b ε B₀ q (E q) (ET q) (S q) (ST q))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hE : ∀ q, 0 ≤ E q) (hS : ∀ q, 0 ≤ S q)
    (hC : ∀ q, 2 * B ^ (q + 1) * E q *
      (Q * (1 + (1 - decay (3 / 4) / decay (1 / 32))⁻¹) * 2 ^ (1 / 32 : ℝ)) ≤ C q)
    (hSide : ∀ q, 2 * B ^ (q + 1) * S q * G.shell.dStar.val ^ (2 * θ * (q : ℝ)) ≤ side q)
    (hCap : ∀ q, C q * G.shell.dStar.val ^ (2 * θ * (q : ℝ)) ≤ cap q)
    (P Y : Item5PrescribedExpansion G) {J : ℕ} (hJ : 0 < J)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 J)
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 J)
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q
      (fun t => Q * decay (1 / 32) ^ t) J)
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    (hMass : ∀ i, (∑' e, ‖packet9LatticeProfiles a k i e‖) ≤ B * (k : ℕ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / (k : ℕ))
    (hObs : 1 ≤ (k : ℕ) * infraredScale G.shell J)
    (hObs' : (k : ℕ) * infraredScale G.shell J < 2) :
    ∀ F (i : Σ q : ℕ, Fin (q + 1) ↪o Fin (m + 1)) t,
      packet9RouteBTailIncomingMass Y P (packet9LatticeProfiles a k ∘ i.2)
        F (κ i.1) b (τ i.1) (J + 0) t ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J i.1 t *
        (if t.isNone then cap i.1 else side i.1) * decay (1 / 4) ^ (0 : ℕ)) := by
  intro F ⟨q, slots⟩ t
  have hw : 0 ≤ packet9RouteBSubwordWeight G.shell θ J q t := by
    have hs : 0 < infraredScale G.shell J := div_pos G.shell.dStar.property (by positivity)
    unfold packet9RouteBSubwordWeight
    split <;> positivity
  let slots' := slots.toEmbedding
  simp only [Nat.add_zero, pow_zero, mul_one]
  cases t with
  | none =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    refine (packet9RouteB_markedSeed_le_of_commonPredecessors
      (hCommon q) P Y j F hδ hδε hQ hP hY hD a slots' k hb hB (hE q) hθ
      (hMass (slots 0)) hPoint (hC q) hObs hObs').trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hCap q) hw)
  | some p =>
    refine (packet9RouteB_unmarkedSubwordSeed_le_of_commonPredecessors
      (hCommon q) P Y J F hδ hδε hP hY hD a slots' k hb hB (hS q) hθ
      (hMass (slots 0)) hPoint hObs hObs' p).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hSide q) hw)

end TiltedIsing.Impl.RG.Weak51
end
