-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedBranchEstimate
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchArityEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PairedCofactorBirth
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalRoot
import Mathlib.Tactic

/-! # Positive inherited branching on an admissible chronological comparison -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel

private theorem KernelChart.item5ShellControl_positive_lowerRate {D : KernelChart}
    (j : ℕ) {g : JetKernelOneStepPairingData D.p} {κ κWide c₁ cΓ M : ℝ}
    (hκ : 0 ≤ κ) (hle : κ ≤ κWide)
    (h : D.item5ShellControl (j + 1) g κWide c₁ cΓ M) :
    D.item5ShellControl (j + 1) g κ c₁ cΓ M := by
  cases hD : D.loc with
  | taylor =>
    simp only [KernelChart.item5ShellControl, hD] at h ⊢
    exact h.map fun S => S.lowerRate hκ hle
  | sine =>
    simp only [KernelChart.item5ShellControl, hD] at h ⊢
    exact h.map fun S => S.lowerRate hκ hle

/-- The inherited branch on the original cutoff with the primitive
shell and local costs supplied by admissibility. Its only recursive
inputs are the ordinary masses and the positive predecessor envelopes. -/
theorem Item5PrescribedExpansion.sourceWickBranch_env_of_admissible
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
    let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
    let L := ((ENNReal.ofReal K) ^ (m + 3) * S).toReal + 1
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
    (Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) false)
      (T.wick old new (j + 1) false m) F (w false) κ b s t)
      (ENNReal.ofReal ((Cb * δ * E + L) * G ^ (m + 1) * d))) ∧
    (Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) false)
      (T.wick old new (j + 1) false m) F (w true) κ b s t)
      (ENNReal.ofReal ((Cb * δ * ET + Cb * E + U * L) * q * G ^ (m + 1) * d))) := by
  intro P Q old new s t T keep w N₀ N G V' activity U lam S L Cb hUδ hLam hOrd hOrdMark hSide hChanged
  let ζ := 1 + (old.history (j + 1)).2
  let C := D.item5OrdinaryBranchLocalConstant b M
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hword : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (c.family.words i).length := ⟨0, by rw [c.length i]; omega⟩
  have hcOld : old.history (j + 1) = X.history (j + 1) ∧
      old.source (j + 1) = X.source (j + 1) ∧
      old.paired (j + 1) = rescalePairing (X.oldPair (j + 1)) ζ := by
    cases birth with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some k =>
      have hk := Nat.not_lt.mpr (hbirth k rfl).le
      simp only [ζ, old, Option.elim, Item5PrimitivePrefix.replaceBefore, hk, ite_false,
        P, Item5PrescribedExpansion.toPrimitive, eq_self, and_self]
  obtain ⟨hLoc, hz, _, hSource, hShell⟩ := hX.2.2.2.2.2.2 (j + 1) hJ
  have hz' : ‖(old.history (j + 1)).2‖ ≤ 1 / 96 := by rw [hcOld.1]; exact hz.trans hsmall
  have hζlo : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have hh := norm_sub_le ζ (old.history (j + 1)).2
    rw [show ζ - (old.history (j + 1)).2 = 1 from add_sub_cancel_right .., norm_one] at hh
    linarith
  have hζhi : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (old.history (j + 1)).2
    rw [norm_one] at hh
    change ‖ζ‖ ≤ _ at hh
    linarith
  have hzpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlo
  have hζ : ζ ≠ 0 := norm_pos_iff.mp hzpos
  let c₁' := ‖ζ‖ * c₁
  let cΓ' := ‖ζ‖ * cΓ
  have hdiv : cΓ' / ‖ζ‖ = cΓ := by unfold cΓ'; field_simp
  have hRatio : c₁' / cΓ' = lam := by unfold c₁' cΓ' lam; exact mul_div_mul_left _ _ hzpos.ne'
  have hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1 := by
    rw [hdiv]
    have hs := jetKernelOneStep_history_self_reserve _ _ hζlo hdegree
    have ht : 0 ≤ Real.sqrt cΓ / b := by positivity
    linarith
  have hPaired : D.item5ShellControl (j + 1) (old.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hcOld.2.2]
    exact D.item5ShellControl_rescale _ (D.item5ShellControl_positive_lowerRate j (by positivity) hrate hShell) ζ hζ
  have hHistory : max ‖(old.history (j + 1)).1‖ ‖(old.history (j + 1)).2‖ ≤ δ := by
    rw [hcOld.1]
    exact max_le hLoc (hz.trans hzδ)
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hδ₁ : δ ≤ 1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hδ : δ ≤ U * δ).trans hUδ
  have hLocal a (ha : keep a [some (j + 1)]) :
      max ‖(old.history (j + 1)).1‖ ‖(old.history (j + 1)).2‖ ≤ if a then q else δ := by
    cases a
    · exact hHistory
    · have htag : some (j + 1) ∈ tags := by simpa using ha rfl
      rw [hcOld.1, ite_eq_left rfl]
      have h := hTags.2 (j + 1) hJ htag
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  let act (a : Bool) := if a then ENNReal.ofReal (U * q) else 1
  have hact a : ENNReal.ofReal (activity a) ≤ act a := by
    cases a
    · simp [activity, act]
    · exact ENNReal.ofReal_le_ofReal (by simpa only [activity, ite_true, one_mul] using mul_le_mul_of_nonneg_right hU hq)
  have hactivity a : 0 ≤ activity a := by cases a <;> simp [activity, hq]
  have hG : 0 ≤ G := by unfold G; positivity
  have hcast a (u : ℕ) Z :
      ENNReal.ofReal (activity a * G ^ (u + 1) * Z) ≤
        act a * (ENNReal.ofReal G) ^ (u + 1) * ENNReal.ofReal Z := by
    rw [ENNReal.ofReal_mul (mul_nonneg (hactivity a) (pow_nonneg hG _)), ENNReal.ofReal_mul (hactivity a),
      ENNReal.ofReal_pow hG]
    exact mul_le_mul_left (mul_le_mul_left (hact a) _) _
  have hR r (k : Fin (r + 2)) a :
      Item5OrdinaryRow.mass (old.inheritedOrdinaryRegularRows new (j + 1) F τ (keep a) k k) κ b s s ≤
        ENNReal.ofReal d * act a * ENNReal.ofReal (if a then Btag₀ else B₀) := by
    have hh : old.inheritedOrdinaryRegularRows new (j + 1) F τ (keep a) k k =
        fun v => (old.addressRemainderChange new (j + 1) v.slot).cutoffMass F (w a) := by
      funext v
      unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
      rw [ite_eq_left rfl]
    rw [hh]
    refine (hOrdMark a).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hd (hactivity a)), ENNReal.ofReal_mul hd]
    exact mul_le_mul_left (mul_le_mul_right (hact a) _) _
  have hSib r (k i : Fin (r + 2)) (hi : i ≠ k) a :
      Item5OrdinaryRow.mass (old.inheritedOrdinaryRegularRows new (j + 1) F τ (keep a) k i) κ b s s +
        ENNReal.ofReal (C * (if a then q else δ)) ≤ if a then ENNReal.ofReal (U * q) else ENNReal.ofReal (U * δ) := by
    let Z := if i < k then new else old
    have hZ : Z = old ∨ Z = new := by unfold Z; split <;> simp
    have hor := hOrd Z hZ a
    have hr : Item5OrdinaryRow.mass (old.inheritedOrdinaryRegularRows new (j + 1) F τ (keep a) k i) κ b s s ≤
        ENNReal.ofReal (B₀ * (if a then q else δ)) := by
      have hh : old.inheritedOrdinaryRegularRows new (j + 1) F τ (keep a) k i =
          fun v => (Z.addressRemainder (j + 1) v.slot).cutoffMass F (w a) := by
        funext v
        unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
        rw [ite_eq_right hi]
      rw [hh]
      exact hor
    have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
    have ha : 0 ≤ (if a then q else δ) := by cases a <;> assumption
    refine (add_le_add hr le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hB₀ ha) (mul_nonneg hC ha), ← add_mul]
    cases a
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hδ)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hq)
  have hKB' a u (hu : u ≤ m) :
      ENNReal.ofReal (B a u) + (if a then 0 else ENNReal.ofReal (inheritedSingletonConstant b Cs)) ≤
        ENNReal.ofReal K := by
    cases a
    · simp only [Bool.false_eq_true, ite_false]
      rw [← ENNReal.ofReal_add (hB false u hu) (by unfold inheritedSingletonConstant; positivity)]
      exact ENNReal.ofReal_le_ofReal (hKB false u hu)
    · simpa using ENNReal.ofReal_le_ofReal (hKB true u hu)
  have hK₀' (a : Bool) : ENNReal.ofReal (if a then Btag₀ else B₀) ≤ ENNReal.ofReal K := by
    cases a
    · exact ENNReal.ofReal_le_ofReal hK₀
    · exact ENNReal.ofReal_le_ofReal hKtag₀
  have hEstimate := sourceWickBranch_env_of_predecessorBounds
    (δ := δ) (q := q) (qOrd := ENNReal.ofReal (U * q)) (d := ENNReal.ofReal d) (K := ENNReal.ofReal K)
    P Q j birth hbirth word hword pivot F tags hκ hτ hb
    (mul_nonneg hzpos.le hc₁) (mul_pos hzpos hcΓ) hM hCs (mul_nonneg hU₀ hδ) hUδ hE hET
    (by rw [hRatio]; exact hLam)
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK)
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    (fun a => ENNReal.ofReal (if a then Btag₀ else B₀))
    (fun a u => ENNReal.ofReal (B a u)) (fun a u => ENNReal.ofReal (V' a u))
    hK₀' hKB'
    (fun a u hu => ENNReal.ofReal_le_ofReal (by simpa only [V', hu.ne, ite_false] using hKV a u hu))
    ⟨by simp [V'], by simp [V']⟩
    hζ hζhi hreserve hPaired (by rw [hcOld.2.1]; exact hSource) (hHistory.trans hδ₁) hLocal hR hSib
    (fun u hu a => (hChanged a u hu).of_le (fun _ _ => le_rfl) (by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hd (hactivity a)) (pow_nonneg hG _)),
        ENNReal.ofReal_mul (mul_nonneg hd (hactivity a)), ENNReal.ofReal_pow hG, ENNReal.ofReal_mul hd]
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right (hact a) _) _) _))
    (fun u hu a z => by
      cases z
      · exact (hSide old (Or.inl rfl) a u hu).of_le (fun _ _ => le_rfl) (hcast a u _)
      · exact (hSide new (Or.inr rfl) a u hu).of_le (fun _ _ => le_rfl) (hcast a u _))
  have hS : S < ⊤ := by
    unfold S
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Env.allocationArity_tsum_lt_top (m + 1))
  have hL : (ENNReal.ofReal K) ^ (m + 3) * S ≤ ENNReal.ofReal L := by
    let x := (ENNReal.ofReal K) ^ (m + 3) * S
    have hf : x < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hS
    calc
      x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hf.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have hu := hEstimate false
  have ht := hEstimate true
  dsimp only at hu ht
  rw [hRatio, hword] at hu ht
  have hLam₀ : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  have hL₀ : 0 ≤ L := by unfold L; positivity
  have hCb₀ : 0 ≤ Cb := zero_le_one.trans (le_max_left _ _)
  have hCb1 : 2 * lam * U ≤ Cb := by
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hU₀ (sub_nonneg.mpr hU)]) (by positivity)
  have hcastPow : ENNReal.ofReal G ^ (m + 1) = ENNReal.ofReal (G ^ (m + 1)) :=
    (ENNReal.ofReal_pow hG (m + 1)).symm
  constructor
  · refine hu.of_le (fun _ _ => le_rfl) ?_
    simp only [Bool.false_eq_true, ite_false, one_mul]
    change ENNReal.ofReal d * ENNReal.ofReal G ^ (m + 1) *
      (ENNReal.ofReal (2 * lam * (U * δ) * E) + ENNReal.ofReal K ^ (m + 3) * S) ≤ _
    refine (mul_le_mul_right (add_le_add le_rfl hL) _).trans ?_
    rw [hcastPow, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add (by positivity) hL₀,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb1 hδ) hE
    have he : 2 * lam * (U * δ) * E + L ≤ Cb * δ * E + L := by linarith only [hh]
    calc
      _ = (2 * lam * (U * δ) * E + L) * G ^ (m + 1) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hd
  · refine ht.of_le (fun _ _ => le_rfl) ?_
    simp only [ite_true]
    change ENNReal.ofReal (U * q) * (ENNReal.ofReal d * ENNReal.ofReal G ^ (m + 1)) *
      (ENNReal.ofReal (2 * lam * (U * δ * ET + E)) + ENNReal.ofReal K ^ (m + 3) * S) ≤ _
    refine (mul_le_mul_right (add_le_add le_rfl hL) _).trans ?_
    rw [hcastPow, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (mul_nonneg hU₀ hq),
      ← ENNReal.ofReal_add (by positivity) hL₀, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * lam * U ^ 2)) hδ) hET
    have h1 := mul_le_mul_of_nonneg_right hCb1 hE
    have he : U * (2 * lam * (U * δ * ET + E) + L) ≤ Cb * δ * ET + Cb * E + U * L := by
      linarith only [h0, h1]
    calc
      _ = (U * (2 * lam * (U * δ * ET + E) + L)) * q * G ^ (m + 1) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hq) (by positivity)) hd

end TiltedIsing.Impl.RG.Packet3
