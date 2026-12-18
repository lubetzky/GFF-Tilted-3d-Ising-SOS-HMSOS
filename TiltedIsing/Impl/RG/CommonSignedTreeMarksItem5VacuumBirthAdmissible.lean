-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthAssemble
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChildBirthBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedEstimate
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedScalarProjection

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import Mathlib.Tactic

/-! # Scalar births at an admissible positive-shell switch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel Item5VacuumRootedLabel

private theorem vacuumBirthSeries_real (m : ℕ) (lam : ℝ) :
    let f (r : ℕ) := (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
    let S := (max 1 lam) ^ (m + 2) * ∑' r, f r
    0 ≤ S ∧ ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
      (∑' r, ENNReal.ofReal (f r)) = ENNReal.ofReal S := by
  intro f S
  have hf : Summable f := by
    have ht := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (m + 3)
      (r := (1 / 2 : ℝ)) (by norm_num)
    have h := (summable_nat_add_iff 1).mpr ht
    convert h.mul_left (2 : ℝ) using 1
    ext r
    simp only [f, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hf₀ (r : ℕ) : 0 ≤ f r := by dsimp [f]; positivity
  refine ⟨mul_nonneg (by positivity) (tsum_nonneg hf₀), ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf₀ hf, ← ENNReal.ofReal_mul (by positivity)]

/-- The full scalar birth at an admissible positive-shell switch is bounded on
the original cutoff by the primitive change and the allocated source growth.
The inputs on the two cursors are the ordinary predecessor masses and the
positive predecessor envelopes. The same estimate applies to all allocations,
all arities and both tag choices, including a tag of zero activity. -/
theorem pinnedVacuumBirth_le_of_admissible_and_predecessors
    {D : KernelChart} (m : ℕ) {b c₁ cΓ M Cs B₀ B : ℝ}
    (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hCs : 0 ≤ Cs) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ), j + 1 ≤ J →
    ∀ (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
      {κ κWide τ bWide ρ Cend Cz δ q η aIn : ℝ} {a : ℕ → ℝ},
    0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
    0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
    P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
    P.OrdinaryEndpointBudget κWide bWide J tags q →
    Q.OrdinaryEndpointBudget κWide bWide J tags q →
    let k := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive k
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (k + 1)
    let s := infraredScale D.shell k
    let t := infraredScale D.shell (k + 1)
    let G := (2 : ℝ) ^ (η * (k : ℝ))
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (keep flag)
    U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag,
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z k F τ (keep flag)) κ b s s ≤
        ENNReal.ofReal (B₀ * (if flag then q else δ))) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag o, o ≤ m →
      Env (item5RelativeOccurrenceRow (Z.addressRemainder k)
        (D.item5PositiveAddressTransport.remainder Z k o) F (w flag) κ b s s)
          (ENNReal.ofReal ((if flag then q else 1) * G ^ (o + 1) * B))) →
    (∑' p : Item5PinnedSources m u, Item5Observation.vacuumWeight κ s t p.val *
      (Item5Observation.addressScalar X Y k (item5VacuumPinnedWord p)).cutoffMass F (w tag)) ≤
      ENNReal.ofReal (C * ((if tag then q else 1) * G ^ (m + 1) * a k)) := by
  obtain ⟨Lcov, hLcov, hCovariance⟩ := weightedVacuumCovariance_le_of_predecessorBounds
  let A := (Item5InputComponent.all.card : ℝ)
  let U := max 1 (A * (B₀ + D.item5OrdinaryBranchLocalConstant b M))
  let Uchild := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
  let V := max (A * (2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) + 18 * B₀)
    (18 * B + inheritedSingletonConstant b 1)
  let L := max 1 (max V (B + inheritedSingletonConstant b Cs))
  let K := max 1 (A * (B + inheritedSingletonConstant b Cs))
  let f (r : ℕ) := (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
  let S := (max 1 (c₁ / cΓ)) ^ (m + 2) * ∑' r, f r
  let price := (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)
  have hS : 0 ≤ S := (vacuumBirthSeries_real m (c₁ / cΓ)).1
  have hSreal : ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (m + 2)) *
      ∑' r, ENNReal.ofReal (f r) = ENNReal.ofReal S :=
    (vacuumBirthSeries_real m (c₁ / cΓ)).2
  have hU : 1 ≤ U := le_max_left _ _
  have hUchild : 1 ≤ Uchild := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hUc₀ : 0 ≤ Uchild := zero_le_one.trans hUchild
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hA : 1 ≤ A := by
    have hmem : Item5InputComponent.regular ∈ Item5InputComponent.all := by
      simp [Item5InputComponent.all]
    have hcard : 1 ≤ Item5InputComponent.all.card := Finset.card_pos.mpr ⟨_, hmem⟩
    unfold A
    exact_mod_cast hcard
  have hUcU : Uchild ≤ U := by
    unfold Uchild U
    refine max_le_max le_rfl ?_
    nth_rw 1 [← one_mul (B₀ + D.item5OrdinaryBranchLocalConstant b M)]
    exact mul_le_mul_of_nonneg_right hA (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M))
  let Cchild := price * L ^ (m + 1) * Uchild * L * S
  let Ccov := price * (Lcov * (193 / 96)) * K ^ (m + 1) * U * S
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hCchild : 0 ≤ Cchild := by dsimp [Cchild]; positivity
  have hCcov : 0 ≤ Ccov := by dsimp [Ccov]; positivity
  refine ⟨Cchild + Ccov, add_nonneg hCchild hCcov, ?_⟩
  intro P Q j J hj F tags tag u κ κWide τ bWide ρ Cend Cz δ q η aIn a
    hκ hτ hrate hδ hq hsmall hzδ hP hQ hPQ hTagsP hTagsQ k X Y s t G U₀ keep w hsmallU hsmallBranch hOrd hEnv
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hU₀δ : U * δ ≤ 1 := hsmallU
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU).trans hU₀δ
  have ha : 0 ≤ a k := (hPQ.2.2.2 k hj).1
  obtain ⟨hsP, hsQ, hrel, hζP, hζQ, _, _, hvariation⟩ :=
    P.covarianceBirth_ratioPrice_le_of_admissible Q hP hQ hPQ hsmall hj
  obtain ⟨hcP, hzP, _, hsrcP, _⟩ := hP.2.2.2.2.2.2 k hj
  obtain ⟨hcQ, hzQ, _, hsrcQ, _⟩ := hQ.2.2.2.2.2.2 k hj
  let ζP : ℂ := 1 + (P.history k).2
  let ζQ : ℂ := 1 + (Q.history k).2
  have hx := ratio_norm_bounds (hzP.trans hsmall)
  have hy := ratio_norm_bounds (hzQ.trans hsmall)
  have hOld : X.history k = P.history k := ite_eq_right (Nat.lt_irrefl k)
  have hNew : Y.history k = Q.history k := ite_eq_left (Nat.lt_succ_self k)
  have hSrcOld : X.source k = P.source k := ite_eq_right (Nat.lt_irrefl k)
  have hSrcNew : Y.source k = Q.source k := ite_eq_left (Nat.lt_succ_self k)
  let H : Hist k := fun i => X.history i.val
  let I : Hist k := fun i => Y.history i.val
  have hζH : 1 + KernelChart.z H = ζP := congrArg (fun h : JetFlowLocalVector × ℂ => 1 + h.2) hOld
  have hζI : 1 + KernelChart.z I = ζQ := congrArg (fun h : JetFlowLocalVector × ℂ => 1 + h.2) hNew
  have hBirth : Item5InputComponent.birthLocalSize H I ≤ a k := by
    change ‖(Y.history k).1 - (X.history k).1‖ + ‖(Y.history k).2 - (X.history k).2‖ ≤ _
    rw [hOld, hNew, norm_sub_rev (Q.history k).1, norm_sub_rev (Q.history k).2]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hPQ.2.2.2 k hj).2.1
  have hSrcChange : ∀ e v z, ‖Y.source k e v z - X.source k e v z‖ ≤ a k * G := by
    intro e v z
    rw [hSrcOld, hSrcNew, norm_sub_rev]
    exact (hPQ.2.2.2 k hj).2.2.1 e v z
  have hSrc : ∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ e v z,
      ‖Z.source k e v z‖ ≤ Cs * G := by
    intro Z hZ
    rcases hZ with rfl | rfl
    · rw [hSrcOld]; exact hsrcP
    · rw [hSrcNew]; exact hsrcQ
  have hLocalSide (R : Item5PrescribedExpansion D) (hR : R.OrdinaryEndpointBudget κWide bWide J tags q)
      (hc : ‖(R.history k).1‖ ≤ δ) (hz : ‖(R.history k).2‖ ≤ δ)
      (flag : Bool) (hk : keep flag [some k]) :
      max ‖(R.history k).1‖ ‖(R.history k).2‖ ≤ if flag then q else δ := by
    cases flag with
    | false => exact max_le hc hz
    | true =>
      obtain ⟨p, hp, ht⟩ := hk rfl
      have hp' : p = some k := List.mem_singleton.mp hp
      subst p
      have h := hR.2 k hj ht
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  have hLocal : ∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag,
      keep flag [some k] → max ‖(Z.history k).1‖ ‖(Z.history k).2‖ ≤ if flag then q else δ := by
    intro Z hZ
    rcases hZ with rfl | rfl
    · rw [hOld]; exact hLocalSide P hTagsP hcP (hzP.trans hzδ)
    · rw [hNew]; exact hLocalSide Q hTagsQ hcQ (hzQ.trans hzδ)
  have hrate₀ : 0 ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) := by positivity
  have hsP' := D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsP
  have hsQ' := D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsQ
  have hζpos : 0 < ‖ζP‖ := norm_pos_iff.mpr hζP
  have hPair : X.paired k = rescalePairing (P.oldPair k) ζP := ite_eq_right (Nat.lt_irrefl k)
  have hPaired : D.item5ShellControl k (X.paired k)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) (‖ζP‖ * c₁) (‖ζP‖ * cΓ) M := by
    rw [hPair]
    exact D.item5ShellControl_rescale k hsP' ζP hζP
  have hLambda : (‖ζP‖ * c₁) / (‖ζP‖ * cΓ) = c₁ / cΓ := by
    rw [mul_div_mul_left _ _ hζpos.ne']
  have hChildReserve : 4 * ((17 / 16 : ℝ) *
      (Real.sqrt ((‖ζP‖ * cΓ) / ‖1 + KernelChart.z H‖) / b)) ≤ 1 / 2 := by
    rw [hζH, mul_div_cancel_left₀ _ hζpos.ne']
    linarith only [hdegree]
  have hCovReserve : 4 * (Real.sqrt (((97 / 96 : ℝ) * cΓ) / ‖ζQ‖) / b) ≤ 1 / 4 := by
    have hrat : (97 / 96 : ℝ) / ‖ζQ‖ ≤ 4 := by
      apply (div_le_iff₀ (norm_pos_iff.mpr hζQ)).mpr
      linarith only [hy.1]
    have hsq : Real.sqrt ((97 / 96 : ℝ) / ‖ζQ‖) ≤ 2 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hrat⟩)
    have hfactor : ((97 / 96 : ℝ) * cΓ) / ‖ζQ‖ = ((97 / 96 : ℝ) / ‖ζQ‖) * cΓ := by ring
    rw [hfactor, Real.sqrt_mul (by positivity), mul_div_assoc]
    have hbase : 0 ≤ Real.sqrt cΓ / b := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hbase
    linarith only [hmul, hdegree]
  have hKBound (flag : Bool) (o : ℕ) (_ : o ≤ m) :
      A * (B + if flag then 0 else inheritedSingletonConstant b Cs) ≤ K := by
    refine le_trans ?_ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
    cases flag <;> simp [inheritedSingletonConstant]
    positivity
  have hUcδ : Uchild * δ ≤ 1 := (mul_le_mul_of_nonneg_right hUcU hδ).trans hU₀δ
  have hUcBranch : c₁ / cΓ * (Uchild * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUcU hδ) (by positivity)).trans hsmallBranch
  let word : SourceWord := List.replicate (m + 1) default
  have hw : word.length = m + 1 := List.length_replicate
  have hChild := weightedVacuumChildBirth_le_of_predecessorBounds P.toPrimitive Q.toPrimitive
    j word hw F tags tag u hκ hτ hb (mul_nonneg hζpos.le hc₁) (mul_pos hζpos hcΓ)
    hM hCs ha hδ hq hG hB₀ hB
    (hζH ▸ hx.1) (hζI ▸ hy.1) (hζH ▸ hx.2) (hζI ▸ hy.2) hChildReserve hPaired
    hUcδ (hLambda.symm ▸ hUcBranch) hBirth hSrcChange hSrc hLocal hOrd hEnv
  have hCov := hCovariance P Q j word hw F tags tag u hκ hτ (zero_lt_one.trans_le hb)
    hsP' hsQ' (hrel.lowerRate hrate) hζP hζQ ha hc₁ hcΓ hM (by norm_num : (1 : ℝ) ≤ 97 / 96)
    hx.2 hy.2 hvariation hCs hG hδ hq hB₀ hb (fun _ _ => B)
    (fun _ _ _ => hB) hK hKBound hCovReserve (hy.2.trans (by norm_num))
    hsmallU hsmallBranch hsrcQ (max_le (hcQ.trans hδ₁) ((hzQ.trans hzδ).trans hδ₁))
    (fun flag => hLocalSide Q hTagsQ hcQ (hzQ.trans hzδ) flag)
    (hOrd Y (.inr rfl)) (fun flag o ho => hEnv Y (.inr rfl) flag o ho)
  rw [hLambda, hSreal] at hChild
  rw [hSreal] at hCov
  have hsum := pinnedVacuumCutoff_le_of_child_and_covariance_bounds X Y k m F hκ τ tag tags u
    _ _ hChild hCov
  refine hsum.trans ?_
  let activity : ℝ := if tag then q else 1
  have hAct : 0 ≤ activity := by cases tag <;> simp [activity, hq]
  have hTag (W : ℝ) (hW : 1 ≤ W) :
      (if tag then ENNReal.ofReal (W * q) else 1) ≤ ENNReal.ofReal (W * activity) := by
    cases tag
    · simpa [activity] using ENNReal.ofReal_le_ofReal hW
    · exact le_rfl
  change (ENNReal.ofReal price *
      ((ENNReal.ofReal (G * L)) ^ (m + 1) *
        ((if tag then ENNReal.ofReal (Uchild * q) else 1) *
          (ENNReal.ofReal (a k * L) * ENNReal.ofReal S)))) +
    ((ENNReal.ofReal price * ENNReal.ofReal (Lcov * ((193 / 96) * a k))) *
      ((ENNReal.ofReal (K * G)) ^ (m + 1) *
        ((if tag then ENNReal.ofReal (U * q) else 1) * ENNReal.ofReal S))) ≤
    ENNReal.ofReal ((Cchild + Ccov) * (activity * G ^ (m + 1) * a k))
  calc
    _ ≤ ENNReal.ofReal price *
        ((ENNReal.ofReal (G * L)) ^ (m + 1) *
          (ENNReal.ofReal (Uchild * activity) * (ENNReal.ofReal (a k * L) * ENNReal.ofReal S))) +
        (ENNReal.ofReal price * ENNReal.ofReal (Lcov * ((193 / 96) * a k))) *
          ((ENNReal.ofReal (K * G)) ^ (m + 1) *
            (ENNReal.ofReal (U * activity) * ENNReal.ofReal S)) := by
      gcongr
      · exact hTag Uchild hUchild
      · exact hTag U hU
    _ = _ := by
      rw [← ENNReal.ofReal_pow (mul_nonneg hG hL), ← ENNReal.ofReal_pow (mul_nonneg hK₀ hG)]
      repeat' rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [Cchild, Ccov]
      rw [mul_pow, mul_pow]
      ring

/-- At any shell strictly after a birth, the original pinned scalar cutoff
costs the previous change activity and the current source growth. The same
estimate handles the initial endpoint and every earlier primitive switch. -/
theorem pinnedVacuumInherited_le_of_admissible_and_predecessors
    {D : KernelChart} (m : ℕ) {b c₁ cΓ M Cs B₀ B : ℝ}
    (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hCs : 0 ≤ Cs) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ), j + 1 ≤ J →
    ∀ (birth : Option ℕ), (∀ k, birth = some k → k < j + 1) →
    ∀ (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
      {κ κWide τ bWide ρ Cend Cz δ q η d : ℝ},
    0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
    0 ≤ δ → 0 ≤ q → 0 ≤ d → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
    P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    P.OrdinaryEndpointBudget κWide bWide J tags q →
    let k := j + 1
    let X := birth.elim P.toPrimitive (fun t => P.toPrimitive.replaceBefore Q.toPrimitive t)
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell k
    let t := infraredScale D.shell (k + 1)
    let G := (2 : ℝ) ^ (η * (k : ℝ))
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let activity (flag : Bool) : ℝ := if flag then q else 1
    let select (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (select flag)
    U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag,
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z k F τ (select flag)) κ b s s ≤
        ENNReal.ofReal (B₀ * (if flag then q else δ))) →
    (∀ flag, Item5OrdinaryRow.mass (fun p => (X.addressRemainderChange Y k p.slot).cutoffMass F (w flag))
        κ b s s ≤ ENNReal.ofReal (d * activity flag * B₀)) →
    (∀ o ≤ m, ∀ flag z, Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder k) (Y.addressRemainder k) z)
        (siblingRelativeTransport X Y k z o) F (w flag) κ b s s)
      (ENNReal.ofReal (activity flag * G ^ (o + 1) * B))) →
    (∀ o ≤ m, ∀ flag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y k)
        (D.item5PositiveAddressTransport.marked X Y k o) F (w flag) κ b s s)
      (ENNReal.ofReal (d * activity flag * G ^ (o + 1) * B))) →
    (∑' p : Item5PinnedSources m u, Item5Observation.vacuumWeight κ s t p.val *
      (Item5Observation.addressScalar X Y k (item5VacuumPinnedWord p)).cutoffMass F (w tag)) ≤
      ENNReal.ofReal (C * (activity tag * G ^ (m + 1) * d)) := by
  let C₀ := D.item5OrdinaryBranchLocalConstant b M
  let U := max 1 (B₀ + C₀)
  let K := max 1 (max B₀ (B + inheritedSingletonConstant b Cs))
  let f (r : ℕ) := (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
  let S := (max 1 (c₁ / cΓ)) ^ (m + 2) * ∑' r, f r
  let C := (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * K ^ (m + 2) * S * U
  have hS := (vacuumBirthSeries_real m (c₁ / cΓ)).1
  have hSreal : ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (m + 2)) *
      ∑' r, ENNReal.ofReal (f r) = ENNReal.ofReal S :=
    (vacuumBirthSeries_real m (c₁ / cΓ)).2
  have hS₀ : 0 ≤ S := hS
  have hC₀ : 0 ≤ C₀ := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hSingleton : 0 ≤ inheritedSingletonConstant b Cs := by
    unfold inheritedSingletonConstant
    positivity
  have hBK : B ≤ K :=
    (le_add_of_nonneg_right hSingleton).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro P Q j J hj birth hbirth F tags tag u κ κWide τ bWide ρ Cend Cz δ q η d
    hκ hτ hrate hδ hq hd hsmall hzδ hP hTags k X Y s t G U' activity select w
    hsmallU hsmallBranch hOrd hOrdMark hEnv hEnvMark
  let ζ : ℂ := 1 + (X.history k).2
  have hOld : X.history k = P.history k ∧ X.source k = P.source k ∧
      X.paired k = rescalePairing (P.oldPair k) ζ := by
    cases birth with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some l =>
      have hl : ¬ k < l := Nat.not_lt.mpr (hbirth l rfl).le
      simp only [ζ, X, Option.elim, Item5PrimitivePrefix.replaceBefore, hl, ite_false,
        Item5PrescribedExpansion.toPrimitive, and_self]
  obtain ⟨hcP, hzP, _, hsrcP, hShell⟩ := hP.2.2.2.2.2.2 k hj
  have hz : ‖(X.history k).2‖ ≤ 1 / 96 := (congrArg (fun h => ‖h.2‖) hOld.1) ▸ hzP.trans hsmall
  obtain ⟨hζlo, hζhi⟩ := ratio_norm_bounds hz
  have hpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlo
  have hζ : ζ ≠ 0 := norm_pos_iff.mp hpos
  have hζ₂ : ‖ζ‖ ≤ 2 := hζhi.trans (by norm_num)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU).trans hsmallU
  have hSrc : ∀ e v z, ‖X.source k e v z‖ ≤ Cs * G := by rw [hOld.2.1]; exact hsrcP
  have hLoc₀ : max ‖(X.history k).1‖ ‖(X.history k).2‖ ≤ δ := by
    rw [hOld.1]
    exact max_le hcP (hzP.trans hzδ)
  have hLoc : ∀ flag, select flag [some k] →
      max ‖(X.history k).1‖ ‖(X.history k).2‖ ≤ if flag then q else δ := by
    intro flag hf
    cases flag with
    | false => exact hLoc₀
    | true =>
      obtain ⟨p, hp, ht⟩ := hf rfl
      have hp' : p = some k := List.mem_singleton.mp hp
      subst p
      have h := hTags.2 k hj ht
      rw [hOld.1]
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  let c₁' := ‖ζ‖ * c₁
  let cΓ' := ‖ζ‖ * cΓ
  have hLambda : c₁' / cΓ' = c₁ / cΓ := mul_div_mul_left _ _ hpos.ne'
  have hReserve : 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1 / 2 := by
    rw [show cΓ' / ‖ζ‖ = cΓ from mul_div_cancel_left₀ _ hpos.ne']
    exact hdegree.trans (by norm_num)
  have hPaired : D.item5ShellControl k (X.paired k)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hOld.2.2]
    exact D.item5ShellControl_rescale k
      (D.item5ShellControl_positive_lowerRate j (by positivity) hrate hShell) ζ hζ
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  have hact (flag : Bool) : 0 ≤ activity flag := by cases flag <;> simp [activity, hq]
  have hactE (flag : Bool) : ENNReal.ofReal (activity flag) =
      if flag then ENNReal.ofReal q else 1 := by cases flag <;> simp [activity]
  have hOccMark (r : ℕ) (i : Fin (r + 1)) flag :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y k F τ (select flag) i i) κ b s s ≤
        ENNReal.ofReal d * (if flag then ENNReal.ofReal (U * q) else 1) * ENNReal.ofReal B₀ := by
    have hrow : X.inheritedOrdinaryRegularRows Y k F τ (select flag) i i =
        (fun p => (X.addressRemainderChange Y k p.slot).cutoffMass F (w flag)) := by
      funext p
      simp only [Item5PrimitivePrefix.inheritedOrdinaryRegularRows, ite_true, eq_self, w]
    rw [hrow]
    refine (hOrdMark flag).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hd (hact flag)), ENNReal.ofReal_mul hd, hactE]
    have hqU := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hq hU)
    cases flag <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> gcongr
  have hOcc (r : ℕ) (i l : Fin (r + 1)) (hl : l ≠ i) (flag : Bool) :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y k F τ (select flag) i l) κ b s s +
          ENNReal.ofReal (C₀ * (if flag then q else δ)) ≤
        if flag then ENNReal.ofReal (U * q) else ENNReal.ofReal (U * δ) := by
    have hrow : X.inheritedOrdinaryRegularRows Y k F τ (select flag) i l =
        emptyBirthPredecessorRows (if l < i then Y else X) k F τ (select flag) := by
      funext p
      simp only [Item5PrimitivePrefix.inheritedOrdinaryRegularRows, hl, ite_false, emptyBirthPredecessorRows]
    rw [hrow]
    have hSide : (if l < i then Y else X) = X ∨ (if l < i then Y else X) = Y := by split <;> simp
    refine add_le_add (hOrd _ hSide flag) le_rfl |>.trans ?_
    have hqδ : 0 ≤ (if flag then q else δ) := by cases flag <;> simp [hq, hδ]
    rw [← ENNReal.ofReal_add (mul_nonneg hB₀ hqδ) (mul_nonneg hC₀ hqδ), ← add_mul]
    have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 (B₀ + C₀)) hqδ)
    cases flag <;> exact h
  have hTag (flag : Bool) : ENNReal.ofReal (activity flag) ≤
      if flag then ENNReal.ofReal (U * q) else 1 := by
    rw [hactE]
    cases flag
    · exact le_rfl
    · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hq hU)
  have hWeighted := weightedVacuumRows_inherited_le_of_predecessorBounds
    P.toPrimitive Q.toPrimitive j birth hbirth word hw F tags tag u hκ hτ hb
    (mul_nonneg hpos.le hc₁) (mul_pos hpos hcΓ) hM hCs
    (mul_nonneg hU₀ hδ) hsmallU (hLambda.symm ▸ hsmallBranch)
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK)
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top (fun _ => ENNReal.ofReal B₀) (fun _ _ => ENNReal.ofReal B)
    (fun _ _ => ENNReal.ofReal B)
    (fun _ => ENNReal.ofReal_le_ofReal ((le_max_left B₀ _).trans (le_max_right _ _)))
    (fun flag _ _ => by
      cases flag
      · simp only [Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_add hB hSingleton]
        exact ENNReal.ofReal_le_ofReal ((le_max_right B₀ _).trans (le_max_right _ _))
      · simpa only [ite_true, add_zero] using ENNReal.ofReal_le_ofReal hBK)
    (fun _ _ _ => ENNReal.ofReal_le_ofReal hBK)
    hζ hζ₂ hReserve hPaired hSrc (hLoc₀.trans hδ₁) hLoc hOccMark hOcc
    (fun o ho flag => by
      obtain ⟨A, hA, hsum⟩ := hEnvMark o ho flag
      refine ⟨A, hA, hsum.trans ?_⟩
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hd, ENNReal.ofReal_pow hG]
      gcongr
      exact hTag flag)
    (fun o ho flag z => by
      obtain ⟨A, hA, hsum⟩ := hEnv o ho flag z
      refine ⟨A, hA, hsum.trans ?_⟩
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hact flag), ENNReal.ofReal_pow hG]
      gcongr
      exact hTag flag)
  rw [hw, hLambda, hSreal] at hWeighted
  refine (Item5Observation.pinnedVacuumCutoff_le_weightedRows X Y k m F hκ τ tag tags u).trans
    (hWeighted.trans ?_)
  have htag : (if tag then ENNReal.ofReal (U * q) else 1) ≤ ENNReal.ofReal (U * activity tag) := by
    cases tag
    · simpa [activity] using ENNReal.ofReal_le_ofReal hU
    · exact le_rfl
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)) *
        ((ENNReal.ofReal G * ENNReal.ofReal K) ^ (m + 1) *
          (ENNReal.ofReal (U * activity tag) * (ENNReal.ofReal d * ENNReal.ofReal K) *
            ENNReal.ofReal S)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_pow (mul_nonneg hG hK₀)]
      repeat' rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [C]
      rw [mul_pow, show m + 2 = (m + 1) + 1 by omega, pow_succ K (m + 1)]
      ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
