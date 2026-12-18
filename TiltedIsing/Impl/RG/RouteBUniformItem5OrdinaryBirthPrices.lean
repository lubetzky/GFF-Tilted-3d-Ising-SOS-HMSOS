-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthBranchSummed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnary
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedSummed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedWick
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimAddress
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible

/-! # Chart-uniform prices for positive-shell ordinary births -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel

/-- The covariance part of the ordinary branching mass is summable
over arities on the same cutoff. The bound uses the budget of the new
one-sided predecessor, with the tag retained on an unchanged child. -/
private theorem uniform_ordinaryWickMarkMass_branch_le_child_add_covariance_of_predecessor
    {b cΓ B M : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : KernelChart), D.loc = .taylor → 
    ∀ (P Q : Item5PrescribedExpansion D) (j : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool)
      {κ τ c₁ d δ q activity : ℝ}, 0 ≤ κ → 0 ≤ τ → 0 ≤ c₁ → 0 ≤ d →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q →
      let L := (95 / 96 : ℝ)
      let U := (97 / 96 : ℝ)
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
      D.item5ShellControl (j + 1) (P.oldPair (j + 1)) rate c₁ cΓ M →
      D.item5ShellControl (j + 1) (Q.oldPair (j + 1)) rate c₁ cΓ M →
      P.RelativePairing Q (j + 1) rate c₁ cΓ M d →
      ‖1 + (P.history (j + 1)).2‖ ≤ U →
      L ≤ ‖1 + (P.history (j + 1)).2‖ →
      ‖1 + (Q.history (j + 1)).2‖ ≤ U →
      L ≤ ‖1 + (Q.history (j + 1)).2‖ →
      ‖(Q.history (j + 1)).1‖ ≤ δ → ‖(Q.history (j + 1)).2‖ ≤ δ →
      (some (j + 1) ∈ tags → ‖(Q.history (j + 1)).1‖ ≤ q ∧ ‖(Q.history (j + 1)).2‖ ≤ q) →
      ‖1 + (Q.history (j + 1)).2‖ * d +
        ‖(Q.history (j + 1)).2 - (P.history (j + 1)).2‖ ≤ activity →
      let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
      let s := infraredScale D.shell (j + 1)
      let select (t : Bool) (ts : List (Option ℕ)) := t = true → ∃ u ∈ ts, u ∈ tags
      (∀ t : Bool, Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder (j + 1) u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (select t))) κ b s s ≤
        ENNReal.ofReal (B * (if t then q else δ))) →
      old.ordinaryWickMarkMass new F (j + 1) false κ b τ (select tag) ≤
        (∑' r, P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (select tag)) +
          ENNReal.ofReal (C * (if tag then q else δ) * activity) := by
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨C₀, hC₀, hcount⟩ := item5_ordinaryCovariance_series_le_of_massSlices hb₀ hΓ hdegree
  let C₁ := 6 * b ^ 2 + 5 * b ^ 4
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hBC : 0 ≤ B + C₁ := add_nonneg hB hC₁
  refine ⟨C₀ * (B + C₁), by positivity, ?_⟩
  intro D hLoc
  intro P Q j F tags tag κ τ c₁ d δ q activity hκ hτ hc₁ hd hδ hδ₁ hq L U x hx₁ hsmall rate
    hP hQ hPQ hUP hLP hUQ hLQ hc hz htag hact old new s select hPred
  have hTaylorPrice : D.item5OrdinaryBranchLocalConstant b M = C₁ := by
    simp only [KernelChart.item5OrdinaryBranchLocalConstant, hLoc, C₁]
  let hsel (r : ℕ) (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → select tag ts
  let A (r : ℕ) (p i : Fin (r + 2)) (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
    ∑ v ∈ Item5CenteredState.selection D (j + 1) [],
      emptyChildLabelMass new new j F κ τ b (M * s) (hsel r p i) (i + 1) i v n l
  let act := if tag then q else δ
  let e (r : ℕ) (p i : Fin (r + 2)) := if i = p then act else δ
  have hact₀ : 0 ≤ activity := (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hnew : new.history (j + 1) = Q.history (j + 1) := ite_eq_left (Nat.lt_succ_self _)
  have hArray (r : ℕ) (p i : Fin (r + 2)) :
      Item5OrdinaryRow.mass (new.inheritedOrdinaryRegularRows new (j + 1) F τ
        (hsel r p i) (i + 1) i) κ b s s < ⊤ ∧
      (∑' n, ∑ l, A r p i n l) ≤ ENNReal.ofReal ((B + C₁) * e r p i) := by
    let flag := if i = p then tag else false
    have hflag : hsel r p i = select flag := by
      funext ts
      by_cases hi : i = p <;> simp [hsel, select, flag, hi]
    have he : e r p i = if flag then q else δ := by
      by_cases hi : i = p <;> simp [e, act, flag, hi]
    have he₀ : 0 ≤ e r p i := by rw [he]; split <;> assumption
    have hp : Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder (j + 1) u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (hsel r p i))) κ b s s ≤
        ENNReal.ofReal (B * e r p i) := by
      rw [hflag, he]
      exact hPred flag
    have hζ : ‖1 + (new.history (j + 1)).2‖ ≤ 2 := by rw [hnew]; exact hUQ.trans (by norm_num [U])
    have hl (hk : hsel r p i [some (j + 1)]) :
        ∃ v : ℝ, v ≤ 1 ∧ v ≤ e r p i ∧ ‖(new.history (j + 1)).1‖ ≤ v ∧
          ‖(new.history (j + 1)).2‖ ≤ v := by
      rw [hflag] at hk
      rw [hnew, he]
      by_cases ht : flag = true
      · rw [ite_eq_left ht]
        obtain ⟨u, hu, hmem⟩ := hk ht
        have hq' := htag (List.mem_singleton.mp hu ▸ hmem)
        exact ⟨min δ q, (min_le_left ..).trans hδ₁, min_le_right ..,
          le_min hc hq'.1, le_min hz hq'.2⟩
      · rw [ite_eq_right ht]
        exact ⟨δ, hδ₁, le_rfl, hc, hz⟩
    have ha := new.ordinaryCovarianceArray_le_of_predecessor j r F hb hM he₀
      (mul_nonneg hB he₀) i (hsel r p i) hζ hl hp
    rw [add_mul]
    simpa only [hTaylorPrice] using ha
  have hζP : 1 + (P.history (j + 1)).2 ≠ 0 :=
    norm_pos_iff.mp ((by norm_num [L] : 0 < L).trans_le hLP)
  have hζQ : 1 + (Q.history (j + 1)).2 ≠ 0 :=
    norm_pos_iff.mp ((by norm_num [L] : 0 < L).trans_le hLQ)
  let Wgt (r : ℕ) (W : JetKernelOneStepColorDatum (r + 2)) : ENNReal :=
    if r + 1 ≤ W.pairs then ENNReal.ofReal
      (activity * ((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) *
        sineBranchWeight W (1 / Real.sqrt (2 * L))
          (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) *
      ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
        A r p i (W.degree i) l else 0
    else 0
  have hsum (r : ℕ) :
      old.ordinaryWickMarkMassAtArity new F (j + 1) r κ b τ (select tag) ≤
        P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (select tag) + ∑' W, Wgt r W := by
    have h := P.ordinaryWickMarkMassAtArity_le_child_add_covariance_of_shell Q j r hκ hτ hb₀
      hP hQ hPQ hζP hζQ hd hc₁ hΓ hM (by norm_num [U]) (by norm_num [L]) (by norm_num [U])
      hUP hUQ hLQ hact F tags tag (fun p i => (hArray r p i).1)
    with_reducible exact h
  dsimp only [x] at hx₁ hsmall
  simp only [hTaylorPrice] at hx₁ hsmall
  have hcs := hcount s c₁ ((B + C₁) * δ) ((B + C₁) * act) activity
    (div_pos D.shell.dStar.property (by positivity)) hc₁ (mul_nonneg hBC hδ)
    hx₁ hsmall (mul_nonneg hBC (by cases tag <;> assumption)) hact₀ A (by
      intro r p i
      refine (hArray r p i).2.trans_eq ?_
      unfold e
      split_ifs <;> rfl)
  have hcov : (∑' r, ∑' W, Wgt r W) ≤ ENNReal.ofReal (C₀ * (B + C₁) * act * activity) := by
    rw [show C₀ * (B + C₁) * act * activity = C₀ * ((B + C₁) * act) * activity by ring]
    exact hcs
  rw [old.ordinaryWickMarkMass_branch_eq_tsum_arity new F (j + 1) κ b τ (select tag)]
  exact (ENNReal.tsum_le_tsum hsum).trans (ENNReal.tsum_add.trans_le (add_le_add le_rfl hcov))

/-- The positive-shell covariance contribution to the ordinary branching
mass costs one primitive difference activity. The common cutoff and the
required endpoint factor are carried by the actual one-sided predecessor. -/
private theorem uniform_ordinaryWickMarkMass_branch_le_child_add_covariance_of_admissible
    {b cΓ B M : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : KernelChart), D.loc = .taylor → 
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs c₁ δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → 0 ≤ c₁ →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
      let s := infraredScale D.shell (j + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ tag : Bool, Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder (j + 1) u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s ≤
        ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, old.ordinaryWickMarkMass new F (j + 1) false κ b τ (keep tag) ≤
        (∑' r, P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (keep tag)) +
          ENNReal.ofReal (C * (if tag then q else 1) * a (j + 1)) := by
  obtain ⟨C₀, hC₀, hcount⟩ :=
    uniform_ordinaryWickMarkMass_branch_le_child_add_covariance_of_predecessor hb hΓ hB hM hdegree
  refine ⟨C₀ * (193 / 96), by positivity, ?_⟩
  intro D hLoc
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs c₁ δ q η aIn a
    hκ hτ hrate hc₁ hδ hδ₁ hq hsmall hzδ x hx hsmallBranch hP hQ hPQ hTags old new s keep hPred tag
  let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
  have hrate₀ : 0 ≤ rate := by unfold rate; positivity
  obtain ⟨hsP, hsQ, hrel, _, _, ha, hratio, hprice⟩ :=
    P.covarianceBirth_ratioPrice_le_of_admissible Q hP hQ hPQ hsmall hj
  obtain ⟨_, hzP, _, _, _⟩ := hP.2.2.2.2.2.2 (j + 1) hj
  obtain ⟨hcQ, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 (j + 1) hj
  have hPlo := (ratio_norm_bounds (hzP.trans hsmall)).1
  have hQlo := (ratio_norm_bounds (hzQ.trans hsmall)).1
  have hTag (h : some (j + 1) ∈ tags) :
      ‖(Q.history (j + 1)).1‖ ≤ q ∧ ‖(Q.history (j + 1)).2‖ ≤ q := by
    have hbnd := hTags.2 (j + 1) hj h
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hbnd,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hbnd⟩
  have hs := hcount D hLoc P Q j F tags tag hκ hτ hc₁ ha hδ hδ₁ hq hx hsmallBranch
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsP)
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsQ) (hrel.lowerRate hrate)
    ((le_max_left ..).trans hratio) hPlo ((le_max_right ..).trans hratio) hQlo
    hcQ (hzQ.trans hzδ) hTag hprice hPred
  refine hs.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hact : (if tag then q else δ) ≤ (if tag then q else 1) := by cases tag <;> simp [hδ₁]
  calc
    C₀ * (if tag then q else δ) * ((193 / 96) * a (j + 1)) ≤
        C₀ * (if tag then q else 1) * ((193 / 96) * a (j + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hact hC₀) (by positivity)
    _ = _ := by ring

/-- The full original positive-shell unary birth is bounded by its
selected-child placements and the relative covariance cost. The latter
keeps the endpoint activity at either tag choice. -/
private theorem uniform_ordinaryWickMarkMass_unary_le_selected_add_covariance_of_admissible
    {b c₁ cΓ B M : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : KernelChart), D.loc = .taylor → 
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ τ κWide bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → κ ≤ κWide → 0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      ∀ tag : Bool, Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder t u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s ≤
        ENNReal.ofReal (B * (if tag then q else δ)) →
      old.ordinaryWickMarkMass new F t true κ b τ (keep tag) ≤
        ordinaryUnarySelectedPlacementMass old new t F κ b τ (keep tag) +
          ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  classical
  let L : ℝ := 95 / 96
  let U : ℝ := 97 / 96
  let G := U / L * cΓ
  let K := 16 * jetKernelOneStepSelfConstant * G / b ^ 2
  let C₀ := 6 * b ^ 2 + 5 * b ^ 4
  have hL : 0 < L := by norm_num [L]
  have hU : 1 ≤ U := by norm_num [U]
  have hG : 0 < G := by unfold G U; positivity
  have hK : 0 ≤ K := by unfold K; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hBC : 0 ≤ B + C₀ := add_nonneg hB hC₀
  refine ⟨(193 / 96) * K * (B + C₀), by positivity, ?_⟩
  intro D hLoc
  intro P Q j J hj F tags κ τ κWide bWide ρ Cend Cz Cs δ q η aIn a
    hκ hκW hδ hδ₁ hq hsmall hP hQ hPQ hTags t old new s keep tag hPred
  have hTaylorPrice : D.item5OrdinaryBranchLocalConstant b M = C₀ := by
    simp only [KernelChart.item5OrdinaryBranchLocalConstant, hLoc, C₀]
  let impact := (193 / 96 : ℝ) * a t
  let act := if tag then q else δ
  let ζ := 1 + (Q.history t).2
  let lam := Real.sqrt (4 * (U * cΓ / ‖ζ‖)) / b
  let H : Hist t := fun i => new.history i.val
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨hSP, hSQ, hrel, hnP, hnQ, ha, hratio, hprice⟩ :=
    P.covarianceBirth_ratioPrice_le_of_admissible Q hP hQ hPQ hsmall hj
  have hlow : L ≤ ‖ζ‖ := (ratio_norm_bounds ((hQ.2.2.2.2.2.2 t hj).2.1.trans hsmall)).1
  have hpos := hL.trans_le hlow
  have hact : 0 ≤ act := by cases tag <;> assumption
  have himpact : 0 ≤ impact := by unfold impact; positivity
  have hG' : U * cΓ / ‖ζ‖ ≤ G := by
    calc
      _ ≤ U * cΓ / L :=
        div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hU) hΓ.le) hL hlow
      _ = G := by unfold G; ring
  have hR : (4 / 3 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) := by
    apply Real.le_sqrt_of_sq_le
    unfold L at hlow
    linarith
  have hα : 1 / Real.sqrt (2 * ‖ζ‖) ≤ (3 / 4 : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hSQRT : Real.sqrt (4 * G) / b ≤ 1 / 20 := by
    have hscale : Real.sqrt (4 * (U / L)) ≤ (20 / 9 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [U, L]⟩
    unfold G
    rw [← mul_assoc, Real.sqrt_mul (by unfold U L; positivity), mul_div_assoc]
    have hR₀ : Real.sqrt (4 * (U / L)) * (Real.sqrt cΓ / b) ≤
        (20 / 9) * (Real.sqrt cΓ / b) :=
      mul_le_mul_of_nonneg_right hscale (div_nonneg (Real.sqrt_nonneg cΓ) hb₀.le)
    linarith
  have hlam : lam ≤ (1 / 20 : ℝ) :=
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hG' (by norm_num)))
      hb₀.le).trans hSQRT
  have hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + lam ≤ 4 / 5 := by linarith
  have hK' : 4 * jetKernelOneStepSelfConstant * lam ^ 2 ≤ K := by
    unfold lam K
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = (16 * jetKernelOneStepSelfConstant * (U * cΓ / ‖ζ‖)) / b ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG' (by positivity [jetKernelOneStepSelfConstant_nonneg]))
        (sq_nonneg b)
  have hnew : new.history t = Q.history t := ite_eq_left (Nat.lt_succ_self _)
  have hNorm : ‖1 + KernelChart.z H‖ ≤ 2 := by
    change ‖1 + (new.history t).2‖ ≤ 2
    rw [hnew]
    exact (le_max_right ..).trans (hratio.trans (by norm_num [U]))
  have hLocal :
      (if keep tag [some t] then wickJoinedNormAt (D.item5OrdinaryUnaryOldLocal H) κ b s else 0) ≤
        ENNReal.ofReal (C₀ * act) := by
    by_cases hk : keep tag [some t]
    · rw [ite_eq_left hk]
      refine (item5OrdinaryUnaryOldLocal_joined_le D H κ b M hNorm).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [hTaylorPrice]
      apply mul_le_mul_of_nonneg_left _ hC₀
      change ‖(new.history t).1‖ ≤ act
      rw [hnew]
      cases htag : tag
      · simpa only [act, htag, Bool.false_eq_true, ite_false] using (hQ.2.2.2.2.2.2 t hj).1
      · obtain ⟨u, hu, hmem⟩ := hk htag
        have hbudget := hTags.2 t hj (List.mem_singleton.mp hu ▸ hmem)
        simpa only [act, htag, ite_true] using (le_add_of_nonneg_right (norm_nonneg _)).trans hbudget
    · rw [ite_eq_right hk]
      exact bot_le
  have hmass : Item5OrdinaryRow.mass
      (fun r => new.ordinaryUnchangedUnaryInput t F τ (keep tag) (r.1 + 1) r.2.1 r.2.2.val) κ b s s ≤
      ENNReal.ofReal ((B + C₀) * act) := by
    let R (r : Item5OrdinaryRow) := (new.addressRemainder t r.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ (keep tag))
    let A (r : Item5OrdinaryRow) := if keep tag [some t] then ‖r.read (D.item5OrdinaryUnaryOldLocal H)‖ₑ else 0
    have hA : Item5OrdinaryRow.mass A κ b s s =
        if keep tag [some t] then wickJoinedNormAt (D.item5OrdinaryUnaryOldLocal H) κ b s else 0 := by
      by_cases hk : keep tag [some t]
      · simpa only [A, hk, ite_true] using Item5OrdinaryRow.mass_read D.p (D.item5OrdinaryUnaryOldLocal H) κ b s
      · simp [A, hk, Item5OrdinaryRow.mass]
    have hrow (r : Item5OrdinaryRow) :
        new.ordinaryUnchangedUnaryInput t F τ (keep tag) (r.1 + 1) r.2.1 r.2.2.val = R r + A r := by
      unfold Item5PrimitivePrefix.ordinaryUnchangedUnaryInput R A Item5OrdinaryRow.read Item5OrdinaryRow.slot
      by_cases hk : keep tag [some t]
      · simp only [H, hk, ite_true]
      · simp only [hk, ite_false]
    simp_rw [hrow]
    rw [Item5OrdinaryRow.mass_add, hA, add_mul, ENNReal.ofReal_add (mul_nonneg hB hact) (mul_nonneg hC₀ hact)]
    exact add_le_add hPred (by simpa only [hTaylorPrice] using hLocal)
  have hCov := P.ordinaryUnaryCovariancePlacementMass_le_of_shell Q t (Nat.succ_ne_zero j)
    hκ hb₀ (D.item5ShellControl_positive_lowerRate j hκ hκW hSP)
    (D.item5ShellControl_positive_lowerRate j hκ hκW hSQ) (hrel.lowerRate hκW) hnP hnQ ha hM hΓ hU
    ((le_max_left ..).trans hratio) ((le_max_right ..).trans hratio) hprice F τ (keep tag) hreserve
  refine (ordinaryWickMarkMass_unary_le_selected_add_covariance old new t F κ b τ hb₀ (keep tag)).trans
    (add_le_add le_rfl (hCov.trans ?_))
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hK')) hmass).trans ?_
  rw [← ENNReal.ofReal_mul himpact, ← ENNReal.ofReal_mul (mul_nonneg himpact hK)]
  apply ENNReal.ofReal_le_ofReal
  have hact' : act ≤ if tag then q else 1 := by cases tag <;> simp [act, hδ₁]
  calc
    impact * K * ((B + C₀) * act) ≤ impact * K * ((B + C₀) * (if tag then q else 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hact' hBC) (mul_nonneg himpact hK)
    _ = _ := by unfold impact; ring

/-- At each positive birth shell, all selected-child placements on the
original ordinary cutoff cost one primitive difference activity. The
tag can be inherited by the selected ratio term or supplied by a
chronological sibling. The constant also applies at zero tagged activity. -/
private theorem uniform_ordinaryBirthSelectedPlacementMass_sum_le_of_admissible
    {b c₁ cΓ B M S : ℝ}
    (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ Cchild : ℝ, 0 ≤ Cchild ∧ ∀ (D : KernelChart), D.loc = .taylor → (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ S → 
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, (∑' r, P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (keep tag)) ≤
        ENNReal.ofReal (Cchild * (if tag then q else 1) * a t) := by
  let lamWide := c₁ / cΓ
  let UWide := B + (6 * b ^ 2 + 5 * b ^ 4)
  let CWide := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + S)
  let LWide := (Item5InputComponent.all.card : ℝ) * CWide + 18 * B
  have hlam : 0 ≤ lamWide := div_nonneg h₁ hΓ.le
  refine ⟨2 * lamWide * LWide * (1 + UWide), by positivity, ?_⟩
  intro D hLoc hJet
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hκ hτ hrate hδ hδ₁ hq hsmall hzδ x hx₁ hsmallBranch hP hQ hPQ hTagsP hTagsQ t X Y s keep hPred tag
  let lam := c₁ / cΓ
  let U := B + D.item5OrdinaryBranchLocalConstant b M
  let C := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
  let L := (Item5InputComponent.all.card : ℝ) * C + 18 * B
  have hlam : 0 ≤ lam := div_nonneg h₁ hΓ.le
  have hU : 0 ≤ U := add_nonneg hB (D.item5OrdinaryBranchLocalConstant_nonneg b M)
  have hL : 0 ≤ L := by unfold L C; positivity
  have hTaylorPrice : D.item5OrdinaryBranchLocalConstant b M =
      6 * b ^ 2 + 5 * b ^ 4 := by simp only [KernelChart.item5OrdinaryBranchLocalConstant, hLoc]
  have hCwide : C ≤ CWide := by
    dsimp [C, CWide]
    gcongr
  have hLwide : L ≤ LWide := by
    dsimp [L, LWide]
    gcongr
  have hPrice : 2 * lam * L * (1 + U) ≤ 2 * lamWide * LWide * (1 + UWide) := by
    have hUeq : U = UWide := by simp only [U, UWide, hTaylorPrice]
    rw [hUeq]
    change _ ≤ 2 * lam * LWide * (1 + UWide)
    gcongr
  have htag₀ : 0 ≤ (if tag then q else 1) := by split <;> positivity
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice htag₀)
      (hPQ.2.2.2 (j + 1) hj).1))

  let u := if tag then q else 1
  let m := L * a t
  let mt := m * u
  let qt := U * u
  have hu : 0 ≤ u := by cases tag <;> simp [u, hq]
  have ha := (hPQ.2.2.2 t hj).1
  have hm : 0 ≤ m := mul_nonneg hL ha
  have hmt : 0 ≤ mt := mul_nonneg hm hu
  have hqt : 0 ≤ qt := mul_nonneg hU hu
  have hx : 0 ≤ x := mul_nonneg hU hδ
  have hb₀ := zero_lt_one.trans_le hb
  let H : Hist t := fun i => X.history i.val
  let K : Hist t := fun i => Y.history i.val
  let ζ : ℂ := 95 / 96
  let ζold := 1 + KernelChart.z H
  have hOld : X.history t = P.history t := ite_eq_right (Nat.lt_irrefl t)
  have hNew : Y.history t = Q.history t := ite_eq_left (Nat.lt_succ_self t)
  obtain ⟨hcP, hzP, _, _, hShellP⟩ := hP.2.2.2.2.2.2 t hj
  obtain ⟨hcQ, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 t hj
  have hH : (95 / 96 : ℝ) ≤ ‖ζold‖ ∧ ‖ζold‖ ≤ 97 / 96 := by
    change _ ≤ ‖1 + (X.history t).2‖ ∧ ‖1 + (X.history t).2‖ ≤ _
    rw [hOld]
    exact ratio_norm_bounds (hzP.trans hsmall)
  have hK : (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z K‖ ∧ ‖1 + KernelChart.z K‖ ≤ 97 / 96 := by
    change _ ≤ ‖1 + (Y.history t).2‖ ∧ ‖1 + (Y.history t).2‖ ≤ _
    rw [hNew]
    exact ratio_norm_bounds (hzQ.trans hsmall)
  have hζ : ζ ≠ 0 := by norm_num [ζ]
  have hζval : ‖ζ‖ = (95 / 96 : ℝ) := by norm_num [ζ, norm_div]
  have hζpos : 0 < ‖ζold‖ := (by norm_num : 0 < (95 / 96 : ℝ)).trans_le hH.1
  let c₁' := ‖ζold‖ * c₁
  let cΓ' := ‖ζold‖ * cΓ
  have hPair : X.paired t = rescalePairing (P.oldPair t) ζold := by
    have he : X.paired t = P.toPrimitive.paired t := ite_eq_right (Nat.lt_irrefl t)
    rw [he]
    change rescalePairing (P.oldPair t) (1 + (P.history t).2) = _
    rw [show 1 + (P.history t).2 = ζold from congrArg (fun h => 1 + h.2) hOld.symm]
  have hShell : D.item5ShellControl t (X.paired t) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hPair]
    exact D.item5ShellControl_rescale _ (D.item5ShellControl_positive_lowerRate j
      (by positivity) hrate hShellP) ζold (norm_pos_iff.mp hζpos)
  have hreserve : (17 / 16 : ℝ) *
      (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b)) ≤ 1 := by
    rw [hζval]
    have hret : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) ≤ 3 / 4 := by
      have hroot : (4 / 3 : ℝ) ≤ Real.sqrt (2 * (95 / 96 : ℝ)) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hroot])
    have hscale : Real.sqrt (‖ζold‖ / (95 / 96 : ℝ)) ≤ 2 := by
      apply (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
      exact (div_le_iff₀ (by norm_num)).mpr (hH.2.trans (by norm_num))
    have hrewrite : cΓ' / (95 / 96 : ℝ) = (‖ζold‖ / (95 / 96 : ℝ)) * cΓ := by
      unfold cΓ'
      ring
    have hcontract : 4 * (Real.sqrt (cΓ' / (95 / 96 : ℝ)) / b) ≤
        2 * (4 * (Real.sqrt cΓ / b)) := by
      rw [hrewrite, Real.sqrt_mul (by positivity), mul_div_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_right hscale (by positivity)
    linarith only [hret, hcontract, hdegree]
  have hRatio : c₁' / cΓ' = lam := mul_div_mul_left _ _ hζpos.ne'
  have hPrev (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (flag : Bool)
      {e : ℝ} (he : (if flag then q else δ) ≤ e) :
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep flag)) κ b s s ≤
        ENNReal.ofReal (B * e) :=
    (hPred Z hZ flag).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he hB))
  have hLocal (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) :
      (‖(Z.history t).1‖ ≤ δ ∧ ‖(Z.history t).2‖ ≤ δ) ∧
      (some t ∈ tags → ‖(Z.history t).1‖ ≤ q ∧ ‖(Z.history t).2‖ ≤ q) ∧
      ‖1 + (Z.history t).2‖ ≤ 2 := by
    rcases hZ with rfl | rfl
    · rw [hOld]
      refine ⟨⟨hcP, hzP.trans hzδ⟩, fun ht => ?_, (ratio_norm_bounds (hzP.trans hsmall)).2.trans (by norm_num)⟩
      have h := hTagsP.2 t hj ht
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h,
        (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩
    · rw [hNew]
      refine ⟨⟨hcQ, hzQ.trans hzδ⟩, fun ht => ?_, (ratio_norm_bounds (hzQ.trans hsmall)).2.trans (by norm_num)⟩
      have h := hTagsQ.2 t hj ht
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h,
        (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩
  let price (r : ℕ) := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
    lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
  have hArity (r : ℕ) :
      P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b (keep tag) ≤
        price r * (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal mt * ENNReal.ofReal x ^ (r + 1)) +
          ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
            (ENNReal.ofReal m * ENNReal.ofReal qt * ENNReal.ofReal x ^ r)) := by
    let I := Fin (r + 2)
    let S := Item5CenteredState.selection D t []
    let flag (p i : I) := if i = p then tag else false
    let select (p i : I) (ts : List (Option ℕ)) := i = p → keep tag ts
    let V (k i : I) := if i < k then Y else X
    let A (k p i : I) (c : Item5InputComponent) :=
      if i = k then emptyBirthSelectedLabelMass X H K F κ τ b (M * s) (select p i) c
      else emptyChildLabelMass (V k i) (V k i) j F κ τ b (M * s) (select p i) (i + 1) i c
    let T (k p i : I) := ∑' n, ∑ l, ∑ c ∈ S, A k p i c n l
    let e (p i : I) := if i = p then u else δ
    let em (p i : I) := if i = p then u else 1
    have hflag (p i : I) : select p i = keep (flag p i) := by
      funext ts
      by_cases hi : i = p <;> simp [select, keep, flag, hi]
    have he (p i : I) : (if flag p i then q else δ) ≤ e p i := by
      by_cases hi : i = p <;> cases tag <;> simp [flag, e, u, hi, hδ₁]
    have hem (p i : I) : (if flag p i then q else δ) ≤ em p i := by
      by_cases hi : i = p <;> cases tag <;> simp [flag, em, u, hi, hδ₁]
    have hMark (p k : I) : Item5OrdinaryRow.mass
        (emptyBirthPredecessorRows X t F τ (select p k)) κ b s s ≤ ENNReal.ofReal (B * em p k) := by
      rw [hflag]
      exact hPrev X (Or.inl rfl) _ (hem p k)
    have hSide (k i : I) : V k i = X ∨ V k i = Y := by
      unfold V
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hZeta (k i : I) : ‖1 + ((V k i).history t).2‖ ≤ 2 := (hLocal _ (hSide k i)).2.2
    have hArray (k p i : I) :
        Item5OrdinaryRow.mass ((V k i).inheritedOrdinaryRegularRows (V k i) t F τ
          (select p i) (i + 1) i) κ b s s < ⊤ ∧
        (∑' n, ∑ l, ∑ c ∈ S,
          emptyChildLabelMass (V k i) (V k i) j F κ τ b (M * s) (select p i) (i + 1) i c n l) ≤
          ENNReal.ofReal (U * e p i) := by
      have he₀ : 0 ≤ e p i := by unfold e; split <;> assumption
      have hp : Item5OrdinaryRow.mass (emptyBirthPredecessorRows (V k i) t F τ (select p i)) κ b s s ≤
          ENNReal.ofReal (B * e p i) := by
        rw [hflag]
        exact hPrev _ (hSide k i) _ (he p i)
      have hl (hk : select p i [some t]) :
          ∃ v : ℝ, v ≤ 1 ∧ v ≤ e p i ∧ ‖((V k i).history t).1‖ ≤ v ∧
            ‖((V k i).history t).2‖ ≤ v := by
        obtain ⟨hδ', htags, _⟩ := hLocal _ (hSide k i)
        rw [hflag] at hk
        by_cases ht : flag p i = true
        · obtain ⟨w, hw, hmem⟩ := hk ht
          have htag := htags (List.mem_singleton.mp hw ▸ hmem)
          have hqe : q ≤ e p i := by simpa only [ht, ite_true] using he p i
          exact ⟨min δ q, (min_le_left ..).trans hδ₁, (min_le_right ..).trans hqe,
            le_min hδ'.1 htag.1, le_min hδ'.2 htag.2⟩
        · have hde : δ ≤ e p i := by simpa only [ht, Bool.false_eq_true, ite_false] using he p i
          exact ⟨δ, hδ₁, hde, hδ'.1, hδ'.2⟩
      have h := (V k i).ordinaryCovarianceArray_le_of_predecessor j r F hb hM he₀
        (mul_nonneg hB he₀) i (select p i) (hZeta k i) hl hp
      simpa only [U, add_mul] using h
    have hTaylor (ht : D.loc = .taylor) (k p i : I) : Item5OrdinaryRow.mass
        (fun v => (V k i).inheritedTaylorChild (V k i) t F τ (select p i) (i + 1) i
          (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
      rw [(V k i).inheritedTaylorChild_mass (V k i) t F κ b τ (select p i) (i + 1) i]
      refine ENNReal.add_lt_top.mpr ⟨(hArray k p i).1, ?_⟩
      split
      · have hζ' : ‖1 + KernelChart.z (fun v : Fin (t + 1) =>
              (if i < i + 1 then V k i else V k i).history v.val)‖ ≤ 2 := by
          simpa only [ite_self, KernelChart.z, Fin.val_last] using hZeta k i
        exact (D.item5TaylorOldLocal_joined_le ht _ κ b hζ').trans_lt ENNReal.ofReal_lt_top
      · exact ENNReal.zero_lt_top
    have hT (k p i : I) : T k p i ≤ if i = p then
        (if i = k then ENNReal.ofReal mt else ENNReal.ofReal qt) else
        (if i = k then ENNReal.ofReal m else ENNReal.ofReal x) := by
      by_cases hi : i = k
      · have he₀ : 0 ≤ em p i := by unfold em; split <;> positivity
        have hempty (hk : select p i []) : 1 ≤ em p i := by
          by_cases hp : i = p
          · cases tag
            · simp [em, hp, u]
            · obtain ⟨w, hw, _⟩ := hk hp rfl
              exact (List.not_mem_nil hw).elim
          · simp [em, hp]
        have h := selectedArray_le_of_predecessor P Q j J hj F hb₀ hM hδ₁ hsmall hB he₀
          hP hQ hPQ (select p i) hempty (hMark p i)
        have hT' : T k p i ≤ ENNReal.ofReal (m * em p i) := by
          simpa only [T, A, hi, ite_true, m, L, C] using h
        simpa only [em, mt, hi, ite_true, mul_one, apply_ite] using hT'
      · have hT' : T k p i ≤ ENNReal.ofReal (U * e p i) := by
          simpa only [T, A, hi, ite_false] using (hArray k p i).2
        simpa only [e, qt, x, U, hi, ite_false, apply_ite] using hT'
    have hFinite (k p i : I) : T k p i < ⊤ := (hT k p i).trans_lt (by
      split_ifs <;> exact ENNReal.ofReal_lt_top)
    have hf := ordinaryBirthSelectedPlacementMass_le_of_labelMass P Q j r hκ hτ hb₀
      (mul_nonneg hζpos.le h₁) (mul_pos hζpos hΓ) hM hShell F tags tag ζ hζ hreserve
      (hζval.symm ▸ hH.1) (hζval.symm ▸ hK.1) hH.1 hK.1 hH.2
      (fun p k => (hMark p k).trans_lt ENNReal.ofReal_lt_top) (fun k p i => (hArray k p i).1)
      hTaylor hFinite
    refine (hf.trans ?_)
    rw [hRatio, one_div, inv_pow]
    exact mul_le_mul_right (selectedProducts_le T _ _ _ _ hT) (price r)
  refine (ENNReal.tsum_le_tsum hArity).trans ?_
  simp only [mul_add, ENNReal.tsum_add]
  have hseries := add_le_add (sineBranch_taggedSeries_le lam x mt hlam hx hmt hsmallBranch)
    (item5_ordinaryBranch_distinctTag_series_le lam x m qt hlam hx hm hqt hsmallBranch)
  refine hseries.trans ?_
  have htwo : 0 ≤ 2 * lam := mul_nonneg (by norm_num) hlam
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg htwo hx) hmt)
    (mul_nonneg (mul_nonneg htwo hm) hqt)]
  apply ENNReal.ofReal_le_ofReal
  calc
    2 * lam * x * mt + 2 * lam * m * qt ≤ 2 * lam * 1 * mt + 2 * lam * m * qt :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₁ htwo) hmt) le_rfl
    _ = _ := by unfold mt m qt u; ring

/-- All selected-child and covariance placements in a positive-shell
ordinary unary birth cost the same primitive activity. The selected
ratio term inherits the predecessor's tag, and the selected local term
has the empty tag list. -/
theorem uniform_ordinaryWickMarkMass_unary_birth_le_of_admissible
    {b c₁ cΓ B M S : ℝ}
    (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : KernelChart), D.loc = .taylor → (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ S → 
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → κ ≤ κWide → 0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, old.ordinaryWickMarkMass new F t true κ b τ (keep tag) ≤
        ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  obtain ⟨Ccov, hCcov, hCov⟩ := uniform_ordinaryWickMarkMass_unary_le_selected_add_covariance_of_admissible
    (c₁ := c₁) hb hΓ hB hM hdegree
  let lamWide := (17 / 16 : ℝ) * (Real.sqrt cΓ / b)
  let UWide := 4 * jetKernelOneStepSelfConstant * lamWide ^ 2
  let C₀Wide := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + S)
  let CchildWide := (Item5InputComponent.all.card : ℝ) * C₀Wide + 18 * B
  have hUWide : 0 ≤ UWide := by unfold UWide; positivity [jetKernelOneStepSelfConstant_nonneg]
  refine ⟨UWide * CchildWide + Ccov, by positivity, ?_⟩
  intro D hLoc hJet
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hκ hκWide hδ hδ₁ hq hsmall hP hQ hPQ hTags t old new s keep hPred tag
  let lam := (17 / 16 : ℝ) * (Real.sqrt cΓ / b)
  let U := 4 * jetKernelOneStepSelfConstant * lam ^ 2
  let C₀ := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
  let Cchild := (Item5InputComponent.all.card : ℝ) * C₀ + 18 * B
  have hU : 0 ≤ U := by unfold U; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hCchild : 0 ≤ Cchild := by unfold Cchild C₀; positivity
  have hBase : C₀ ≤ C₀Wide := by
    dsimp [C₀, C₀Wide]
    gcongr
  have hChild : Cchild ≤ CchildWide := by
    dsimp [Cchild, CchildWide]
    gcongr
  have hPrice : U * Cchild + Ccov ≤ UWide * CchildWide + Ccov := by
    change _ ≤ U * CchildWide + Ccov
    gcongr
  have htag₀ : 0 ≤ (if tag then q else 1) := by split <;> positivity
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice htag₀)
      (hPQ.2.2.2 (j + 1) hj).1))

  let H : Hist t := fun i => old.history i.val
  let K : Hist t := fun i => new.history i.val
  let ζ := 1 + KernelChart.z H
  let ξ := 1 + KernelChart.z K
  let e := if tag then q else 1
  have he : 0 ≤ e := by cases tag <;> simp [e, hq]
  have ha := (hPQ.2.2.2 t hj).1
  have hb₀ := zero_lt_one.trans_le hb
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hOld : old.history t = P.history t := ite_eq_right (Nat.lt_irrefl t)
  have hNew : new.history t = Q.history t := ite_eq_left (Nat.lt_succ_self t)
  obtain ⟨_, hzP, _, _, hShellP⟩ := hP.2.2.2.2.2.2 t hj
  obtain ⟨_, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 t hj
  have hζ : (95 / 96 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 97 / 96 := by
    change _ ≤ ‖1 + (old.history t).2‖ ∧ ‖1 + (old.history t).2‖ ≤ _
    rw [hOld]
    exact ratio_norm_bounds (hzP.trans hsmall)
  have hξ : (95 / 96 : ℝ) ≤ ‖ξ‖ := by
    change _ ≤ ‖1 + (new.history t).2‖
    rw [hNew]
    exact (ratio_norm_bounds (hzQ.trans hsmall)).1
  have hζpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ.1
  have hpair : old.paired t = rescalePairing (P.oldPair t) ζ := by
    have he : old.paired t = P.toPrimitive.paired t := ite_eq_right (Nat.lt_irrefl t)
    rw [he]
    change rescalePairing (P.oldPair t) (1 + (P.history t).2) = _
    rw [show 1 + (P.history t).2 = ζ from congrArg (fun h => 1 + h.2) hOld.symm]
  have hBase : Nonempty (JetKernelTreeShellControl (P.oldPair t) κ s c₁ cΓ) := by
    cases hD : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl (P.oldPair t) κWide s c₁ cΓ) := by
        simpa only [t, KernelChart.item5ShellControl, hD] using hShellP
      exact ⟨S.lowerRate hκ hκWide⟩
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl (P.oldPair t) κWide s c₁ cΓ M) := by
        simpa only [t, KernelChart.item5ShellControl, hD] using hShellP
      have hTwo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hRoot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
        Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hTwo)
      exact ⟨S.shell.lowerRate hκ (hκWide.trans (le_mul_of_one_le_right (hκ.trans hκWide) hRoot))⟩
  obtain ⟨S⟩ := hBase
  have S' : JetKernelTreeShellControl (old.paired t) κ s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) := by
    rw [hpair]
    exact rescalePairing_shellControl S ζ ‖ζ‖ hζpos le_rfl
  have hroot : (25 / 18 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) :=
    Real.le_sqrt_of_sq_le (by linarith [hζ.1])
  have hret : 1 / Real.sqrt (2 * ‖ζ‖) ≤ 18 / 25 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hreserve : (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + lam ≤ 4 / 5 := by
    unfold lam
    linarith only [hret, hdegree]
  have hAct : (if tag then q else δ) ≤ e := by cases tag <;> simp [e, hδ₁]
  have hPredOld := (hPred old (Or.inl rfl) tag).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hAct hB))
  have hLabels := selectedArray_le_of_predecessor P Q j J hj F hb₀ hM hδ₁ hsmall hB he hP hQ hPQ
    (keep tag) (by cases tag <;> simp [keep, e]) hPredOld
  have hSelected := ordinaryUnarySelectedPlacementMass_le_of_shell j P.toPrimitive Q.toPrimitive
    F τ (M * s) (keep tag) hκ hb₀ (mul_nonneg hM hs.le)
    hζ.1 hξ hζ.2 S' (hPredOld.trans_lt ENNReal.ofReal_lt_top) hreserve
  have hSelection : ordinaryUnarySelectedPlacementMass old new t F κ b τ (keep tag) ≤
      ENNReal.ofReal (U * Cchild * e * a t) := by
    refine hSelected.trans ((mul_le_mul' le_rfl hLabels).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hU]
    congr 1
    unfold Cchild C₀
    ring
  have hc := hCov D hLoc P Q j J hj F tags hκ hκWide hδ hδ₁ hq hsmall hP hQ hPQ hTags tag
    (hPred new (Or.inr rfl) tag)
  refine hc.trans ((add_le_add hSelection le_rfl).trans_eq ?_)
  change ENNReal.ofReal (U * Cchild * e * a t) + ENNReal.ofReal (Ccov * e * a t) =
    ENNReal.ofReal ((U * Cchild + Ccov) * e * a t)
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (mul_nonneg hU hCchild) he) ha)
    (mul_nonneg (mul_nonneg hCcov he) ha)]
  exact congrArg ENNReal.ofReal (by ring)

/-- The ordinary branching contribution at a positive birth shell costs
one primitive activity. Its selected-child, tree-line and cofactor
contributions all retain the cutoff tag. -/
theorem uniform_ordinaryWickMarkMass_branch_birth_le_of_admissible
    {b c₁ cΓ B M S : ℝ}
    (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : KernelChart), D.loc = .taylor → (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ S → 
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, old.ordinaryWickMarkMass new F t false κ b τ (keep tag) ≤
        ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  obtain ⟨Cchild, hc, hChild⟩ := uniform_ordinaryBirthSelectedPlacementMass_sum_le_of_admissible
    hb h₁ hΓ hB hM hS hdegree
  obtain ⟨Ccov, hg, hCov⟩ := uniform_ordinaryWickMarkMass_branch_le_child_add_covariance_of_admissible
    hb hΓ hB hM hdegree
  refine ⟨Cchild + Ccov, add_nonneg hc hg, ?_⟩
  intro D hLoc hJet
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hκ hτ hrate hδ hδ₁ hq hsmall hzδ x hx hsmallBranch hP hQ hPQ hTagsP hTagsQ t X Y s keep hPred tag
  have hchild := hChild D hLoc hJet P Q j J hj F tags hκ hτ hrate hδ hδ₁ hq hsmall hzδ hx hsmallBranch
    hP hQ hPQ hTagsP hTagsQ hPred tag
  have hcov := hCov D hLoc P Q j J hj F tags hκ hτ hrate h₁ hδ hδ₁ hq hsmall hzδ hx hsmallBranch
    hP hQ hPQ hTagsQ (hPred Y (Or.inr rfl)) tag
  refine hcov.trans ((add_le_add hchild le_rfl).trans ?_)
  have hact : 0 ≤ (if tag then q else 1) := by cases tag <;> simp [hq]
  have ha := (hPQ.2.2.2 t hj).1
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hc hact) ha) (mul_nonneg (mul_nonneg hg hact) ha)]
  rw [add_mul, add_mul]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
