-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceNormalized
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceGroupedEquiv

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly

/-! # Summing the relative requests of the original covariance births -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Covariance column coefficient after each selected sine radius and each
normalized child request have been charged in the child array. -/
@[expose] noncomputable def covarianceColumnCoefficient {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2)) (owner : Fin (m + 1) → Fin (r + 2))
    (b s t c₁ cΓ Uratio activity : ℝ) : ENNReal :=
  let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization d.family *
    ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
  let n (i : Fin (r + 2)) := (d.family.words i).length
  let g i := b ^ n i / (n i).factorial *
    s ^ (-engineeringDimension (n i) (item5AllocationSlots owner i).length)
  let G := activity * (((r + 1 : ℕ) : ℝ) + (d.pairs - (r + 1) : ℕ) ^ 2) *
    ((Uratio * (c₁ / s)) ^ (r + 1) * (Uratio * (cΓ * s)) ^ (d.pairs - (r + 1)))
  (d.external.factorial : ENNReal)⁻¹ *
    ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1))) * ‖A‖ₑ *
    ENNReal.ofReal G * ∏ i, (ENNReal.ofReal (g i))⁻¹

/-- Sum the line and cofactor birth columns over complete relative requests
at fixed color, allocation and history. Each child pays its own sine radius.
The tagged sum selects a provider among the unchanged covariance children. -/
theorem originalColumn_covarianceRelative_env_of_childSlices
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M Uratio relativeChange activity : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M relativeChange)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ relativeChange) (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hUratio : 1 ≤ Uratio)
    (hUX : ‖1 + (X.history j).2‖ ≤ Uratio) (hUY : ‖1 + (Y.history j).2‖ ≤ Uratio)
    (hact : ‖1 + (Y.history j).2‖ * relativeChange + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (q : ENNReal) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let Z i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let Mark := Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))
    let v (z : ∀ i, Z i) (x : P) (k : Mark) :
      Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩
    let a := d.family
    let α (z : ∀ i, Z i) i :=
      (jetKernelOneStepRelativeOccurrence a pivot (fun j => (z j).1) i).1
    let H : Hist j := fun i => X.history i.val
    let L (z : ∀ i, Z i) i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
      (fun j => (α z j, 0))).1
    let n (i : Fin (r + 2)) := (a.words i).length
    let g i := b ^ n i / (n i).factorial *
      s ^ (-engineeringDimension (n i) (item5AllocationSlots owner i).length)
    let e (z : ∀ i, Z i) i := ENNReal.ofReal (g i * s ^ jetWordOrder (α z ∘ (a.words i).get))
    let C := covarianceColumnCoefficient d owner b s t c₁ cΓ Uratio activity
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags
    let selected (z : ∀ i, Z i) :=
      ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)
    let v₀ (z : ∀ i, Z i) (x : P) (k : Mark) :=
      (rootedEquiv (u := 0) pivot).symm (v z x k)
    let I (z : ∀ i, Z i) (x : P) (k : Mark) := (childFamily old new j d (v₀ z x k)).Ix
    let row keep (u : Pt) (p : Σ z, Σ x, Sigma (I z x)) :=
      item5RelativeOccurrenceRow (old.sourceWickAddresses new j false)
        (D.item5PositiveAddressTransport.wick old new j false m) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s t u
        (originalColumn old new j d (v₀ p.1 p.2.1 p.2.2.1) p.2.2.2)
    ∀ (U T U' T' : (i : Fin (r + 2)) → Z i → ENNReal),
      (∀ z, selected z → ∀ x k i, Env
        (fun u a => e z i * rootedRequestMass old new j d pivot (v z x k) F κ τ i all u a)
        (U i (z i))) →
      (∀ z, selected z → ∀ x k i, Env
        (fun u a => e z i * rootedRequestMass old new j d pivot (v z x k) F κ τ i tagged u a)
        (q * T i (z i))) →
      (∀ z i, ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s)) * U i (z i) ≤ U' i (z i)) →
      (∀ z i, ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s)) * T i (z i) ≤ T' i (z i)) →
    Env (row all) (C * ∏ i, ∑' w, U' i w) ∧
      Env (row tagged) (q * (C * ∑ k, ∏ i, ∑' w, if i = k then T' i w else U' i w)) := by
  intro old new s t Z P Mark v a α H L n g e C all tagged selected v₀ I row U T U' T' hU hT hU' hT'
  let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a *
    ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
  let G := activity * (((r + 1 : ℕ) : ℝ) + (d.pairs - (r + 1) : ℕ) ^ 2) *
    ((Uratio * (c₁ / s)) ^ (r + 1) * (Uratio * (cΓ * s)) ^ (d.pairs - (r + 1)))
  let R z i := (L z i).elim 1 (fun _ => M * s)
  let K z := (d.external.factorial : ENNReal)⁻¹ *
    ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1))) * ‖A‖ₑ *
    ENNReal.ofReal (G * ∏ i, R z i) *
    ∏ i, (ENNReal.ofReal (g i))⁻¹
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hR z i : 0 ≤ R z i := by
    dsimp only [R]
    cases L z i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
  have hK z : K z = C * ∏ i, ENNReal.ofReal (R z i) := by
    have hact₀ : 0 ≤ activity :=
      (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
    have hUratio₀ := zero_le_one.trans hUratio
    have hG : 0 ≤ G := by unfold G; positivity
    change K z = ((d.external.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (b ^ d.external / d.external.factorial *
        t ^ (-engineeringDimension d.external (m + 1))) * ‖A‖ₑ *
      ENNReal.ofReal G * ∏ i, (ENNReal.ofReal (g i))⁻¹) * ∏ i, ENNReal.ofReal (R z i)
    unfold K
    rw [ENNReal.ofReal_mul hG, ENNReal.ofReal_prod_of_nonneg (fun i _ => hR z i)]
    ac_rfl
  have hrows (z : ∀ i, Z i) :
      Env (fun u p => row all u ⟨z, p⟩) (C * ∏ i, U' i (z i)) ∧
      Env (fun u p => row tagged u ⟨z, p⟩)
        (q * (C * ∑ k, ∏ i, if i = k then T' i (z i) else U' i (z i))) := by
    by_cases hselected : selected z
    · have hEnv :
          Env (fun u p => row all u ⟨z, p⟩) (K z * ∏ i, U i (z i)) ∧
          Env (fun u p => row tagged u ⟨z, p⟩)
            (q * (K z * ∑ k, ∏ i, if i = k then T i (z i) else U i (z i))) :=
        originalColumn_covarianceNormalized_env_of_rootedRequestMass X Y j d pivot π owner h c z
          F tags hκ hτ hb hX hY hXY hζX hζY hd hc₁ hcΓ hM hUratio hUX hUY hact
          q (fun i => U i (z i)) (fun i => T i (z i))
          hselected (hU z hselected) (hT z hselected)
      obtain ⟨hu, ht⟩ := hEnv
      rw [hK] at hu ht
      refine ⟨hu.of_le (fun _ _ => le_rfl) ?_, ht.of_le (fun _ _ => le_rfl) ?_⟩
      · rw [mul_assoc, ← Finset.prod_mul_distrib]
        exact mul_le_mul_right (Finset.prod_le_prod (fun i _ => hU' z i)) C
      · rw [mul_assoc C, Finset.mul_sum]
        refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) C) q
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod
        intro i _
        by_cases hi : i = k
        · subst i
          simpa only [ite_true] using hT' z k
        · simpa only [hi, ite_false] using hU' z i
    · have hz (keep : List (Option ℕ) → Prop) (u : Pt) (p : Σ x, Sigma (I z x)) :
          row keep u ⟨z, p⟩ = 0 :=
        originalColumn_row_eq_zero_of_unselectedComponent old new j d pivot (v z p.1 p.2.1)
          hselected F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s t u p.2.2
      exact ⟨⟨fun _ => 0, fun u p => (hz all u p).le, by simp⟩,
        ⟨fun _ => 0, fun u p => (hz tagged u p).le, by simp⟩⟩
  constructor
  · refine (env_sigma _ _ (fun z => (hrows z).1)).of_le (fun _ _ => le_rfl) ?_
    rw [ENNReal.tsum_mul_left, tsum_requestProduct]
  · refine (env_sigma _ _ (fun z => (hrows z).2)).of_le (fun _ _ => le_rfl) ?_
    simp_rw [ENNReal.tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact le_of_eq (congrArg (fun a : ENNReal => q * (C * a))
      (Finset.sum_congr rfl fun k _ => tsum_requestProduct
        (fun i w => if i = k then T' i w else U' i w)))

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
