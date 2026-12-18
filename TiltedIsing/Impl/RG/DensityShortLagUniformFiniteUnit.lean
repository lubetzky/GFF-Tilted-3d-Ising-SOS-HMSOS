-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagUniformUnitMemory
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryUniformPrefactors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitBilinearProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitBilinearInitialSide
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitBilinearPositiveSide
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitBilinearZeroBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitBilinearEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitBilinearInheritedAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileMarkAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import Mathlib.Tactic

public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryChronological
public import TiltedIsing.Impl.RG.RouteBUniformItem5UnitProfile
public import TiltedIsing.Impl.RG.RouteBUniformItem5UnitMarkAssembly

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- A fixed finite unit bound uniform over physical charts with a common unit-jet ceiling. -/
theorem physical_weightedUnitMarkedMass_at_weights_of_admissible_uniform
    {c₁ cΓ M Cz ℓ Sjet : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCz : 0 ≤ Cz)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) (hSjet : 0 ≤ Sjet) :
    let gap := (2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∃ T : ℝ, 0 < T ∧ ∀ b, 2 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      T * item5SourceUnaryCost cΓ b ≤ gap / 8 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Sjet →
      ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
        (J : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κWide τ bWide ρ Cend Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
        0 ≤ δ → δ ≤ ε → 0 ≤ q →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        P.OrdinaryEndpointBudget κWide bWide J tags q →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        ∀ j ≤ J, k ≤ j →
          ∀ (v' w' : Fin 2) (tag : Bool),
          let U := Item5Observation.addressChronological P.toPrimitive Q.toPrimitive j (.unit k e v w v' w')
          ∀ (keep : U.Ix → Prop) (path : U.ConnectingSegments),
          (∀ i, keep i → (tag = true → ∃ l ∈ U.ordinaryEndpoints i, l ∈ tags)) →
          U.markedMass D F τ keep path ≤ C * (if tag then q else 1) *
            memory (1 / 4) j k * activities j (1 / 4) aIn a := by
  intro gap
  obtain ⟨capO, hcapO, ordinary⟩ :=
    uniform_physical_ordinaryChronologicalMemory_at_weights_of_admissible hc₁ hcΓ hCz hM hSjet
  obtain ⟨capS, hcapS, side⟩ := physical_unitSourceRemainder_profileEnv_allDepth_of_ordinaryCutoff hc₁.le hcΓ hM
  obtain ⟨capM, hcapM, marks⟩ := physical_unitSourceRemainder_markedMemory_of_cutoffs_uniform hSjet
  refine ⟨min capO (min capS capM), lt_min hcapO (lt_min hcapS hcapM), fun κ hκ hcap => ?_⟩
  obtain ⟨TO, hTO, ordinary⟩ := ordinary κ hκ (hcap.trans (min_le_left ..))
  obtain ⟨TS, hTS, side⟩ := side κ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨TM, hTM, marks⟩ := marks κ hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
  let T := max TO (max TS TM.toReal)
  have hT : 0 < T := hTO.trans_le (le_max_left ..)
  refine ⟨T, hT, ?_⟩
  intro b hb₂ hdegree hUnary
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 2).trans hb₂
  let Cu := item5SourceUnaryCost cΓ b
  have hCu : 0 ≤ Cu := item5SourceUnaryCost_nonneg hcΓ.le
  have hgap : 0 < gap := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have hOU : TO * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) ≤ gap / 8 :=
    (mul_le_mul_of_nonneg_right (le_max_left TO _) hCu).trans hUnary
  obtain ⟨B₀, εO, hB₀, hεO, hεO₁, CO, CT, hCO, hCT, ordinary⟩ := ordinary b hb hdegree hOU
  have hB₀₀ : 0 ≤ B₀ := zero_le_one.trans hB₀
  let U := max 1 (B₀ + (6 * b ^ 2 + 5 * b ^ 4))
  let U' := max U (max (Item5InputComponent.all.card : ℝ)
    (max 1 ((Item5InputComponent.all.card : ℝ) * (B₀ + (6 * b ^ 2 + 5 * b ^ 4)))))
  let lam := c₁ / cΓ
  have hlam : 0 < lam := div_pos hc₁ hcΓ
  have hU : 1 ≤ U := le_max_left ..
  have hU' : 0 < U' := (zero_lt_one.trans_le hU).trans_le (le_max_left ..)
  let β := min (1 / 96 : ℝ) (1 - (2 : ℝ) ^ (-(2 * ℓ)))
  have hβ : 0 < β := lt_min (by norm_num)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  let ε₁ := min εO (min (1 / U') (min (1 / (lam * U'))
    (min (gap / (8 * (1 + 2 * T * lam * U ^ 2))) (β / (Cz + 1)))))
  have hε₁ : 0 < ε₁ := by unfold ε₁; positivity
  have εOrd : ε₁ ≤ εO := min_le_left ..
  have εU : ε₁ ≤ 1 / U' := (min_le_right ..).trans (min_le_left ..)
  have εLam : ε₁ ≤ 1 / (lam * U') := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have εBranch : ε₁ ≤ gap / (8 * (1 + 2 * T * lam * U ^ 2)) :=
    (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have εRatio : ε₁ ≤ β / (Cz + 1) :=
    (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hDiag : item5SideDiagonal TS cΓ b lam U ε₁ < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hTS' : TS ≤ T := (le_max_left ..).trans (le_max_right ..)
    have hSelf := (mul_le_mul_of_nonneg_right hTS' hCu).trans hUnary
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (1 + 2 * T * lam * U ^ 2))).mp εBranch
    have he : TS * (2 * lam * U ^ 2 * ε₁) ≤ gap / 8 := by
      have hh := mul_le_mul_of_nonneg_right hTS' (by positivity : 0 ≤ 2 * lam * U ^ 2 * ε₁)
      nlinarith only [hh, h, hε₁.le]
    have hdecay : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    unfold item5SideDiagonal
    rw [mul_add]
    change (2 : ℝ) ^ (-(15 / 16 : ℝ)) + (TS * Cu + TS * (2 * lam * U ^ 2 * ε₁)) < _
    unfold gap at hSelf he hgap
    linarith only [hSelf, he, hgap, hdecay]
  obtain ⟨B, BT, hB, hBT, side⟩ := side hb hB₀₀ hdegree hDiag
  have hTM' : TM.toReal ≤ T := (le_max_right ..).trans (le_max_right ..)
  have hMU : TM.toReal * ((2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b) ≤ gap / 4 := by
    have h := (mul_le_mul_of_nonneg_right hTM' hCu).trans hUnary
    change TM.toReal * ((2 : ℝ)⁻¹ * Cu) ≤ _
    nlinarith only [h, hgap]
  let εM := gap / (4 * (1 + TM.toReal * (2 * lam * U)))
  have hεM : 0 < εM := by unfold εM; positivity
  let ε := min ε₁ εM

  obtain ⟨_, hMarks⟩ := marks hb hc₁.le hcΓ hM hB₀₀ hCO.le hCT.le hB hBT hdegree hMU
  obtain ⟨E, ET, hE, hET, marks⟩ := hMarks
  obtain ⟨CE, hCE, endpoint⟩ := unitSourceFieldMarksAtPin_endpoint_le_of_admissible_uniform hb hc₁.le hcΓ hM hdegree
  obtain ⟨CZ, hCZ, zeroBirth⟩ := unitSourceFieldMarksAtPin_zeroBirth_le_of_admissible_uniform hb hc₁.le hcΓ hM hdegree
  obtain ⟨CS₀, hCS₀, zeroSide⟩ := unitSourceFieldRowsAtPin_zero_le_of_admissible_uniform hc₁.le hcΓ hM b hb hdegree
  let Bmax := max B BT
  have hBmax : 0 ≤ Bmax := hB.trans (le_max_left ..)
  obtain ⟨CS, hCS, positiveSide⟩ :=
    unitSourceFieldRowsAtPin_positive_le_of_predecessors_uniform hb hc₁.le hcΓ hM hB₀₀ hBmax hdegree 0
  obtain ⟨CA, hCA, positiveBirth⟩ := unitSourceWick_positiveBirth_env_of_admissible_uniform
    hb hc₁.le hcΓ hM hB₀₀ hdegree 0 Bmax hBmax hSjet
  let S := Item5BranchPlacementLabel.inheritedSingletonConstant b 1
  have hS : 0 ≤ S := by unfold S Item5BranchPlacementLabel.inheritedSingletonConstant; positivity
  let K₀ := max 1 (max (2 * max CO CT) (Bmax + S))
  have hK₀ : 1 ≤ K₀ := le_max_left ..
  let K := ENNReal.ofReal K₀
  let alloc := K ^ 3 * item5SourceAllocationCount lam 0
  have hAlloc : alloc < ⊤ := ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (item5SourceAllocationCount_lt_top lam 0)
  let I := (Cu + 4 * lam) * max E ET + alloc.toReal
  have hI : 0 ≤ I := by unfold I; positivity [hCu]
  let A := max CE.toReal (max CZ.toReal (max (2 * CA) (U * I)))
  let L := max CS₀.toReal CS
  have hA : 0 ≤ A := ENNReal.toReal_nonneg.trans (le_max_left ..)
  have hL : 0 ≤ L := ENNReal.toReal_nonneg.trans (le_max_left ..)
  refine ⟨ε, lt_min hε₁ hεM, 2 * A + 4 * L, by positivity, ?_⟩
  intro AD D hJet
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  have ordinary := ordinary AD hJet
  have marks := marks AD hJet
  have endpoint := endpoint D
  have zeroBirth := zeroBirth D
  have zeroSide := zeroSide D
  have positiveSide := positiveSide AD
  have positiveBirth := positiveBirth AD hJet
  intro P Q k e v w J F tags κWide τ bWide ρ Cend Cs δ q η aIn a
    hτ hwide hrate hbb hδ hδε hq hP hQ hDiff hPT hQT j hj hk v' w' tag Uobs subset path hsubset
  let keep (z : Bool) (ts : List (Option ℕ)) := z = true → ∃ l ∈ ts, l ∈ tags
  let activity (z : Bool) : ℝ := if z then q else 1
  have hact z : 0 ≤ activity z := by cases z <;> simp [activity, hq]
  have hδε₁ : δ ≤ ε₁ := hδε.trans (min_le_left ..)
  have hδO := hδε₁.trans εOrd
  have hδ₁ := hδO.trans hεO₁
  have hδz := (le_div_iff₀ (by positivity : 0 < Cz + 1)).mp (hδε₁.trans εRatio)
  have hδz' : Cz * δ ≤ β := by nlinarith only [hδz, hδ]
  have hz : Cz * δ ^ 2 ≤ β := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul hδz' hδ₁ hδ hβ.le).trans_eq (mul_one _)
  have hz₁ := hz.trans (min_le_left .. : β ≤ 1 / 96)
  have hzℓ := hz.trans (min_le_right .. : β ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
  have hzδ : Cz * δ ^ 2 ≤ δ := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (hδz'.trans ((min_le_left .. : β ≤ 1 / 96).trans (by norm_num))) hδ).trans_eq (one_mul _)
  have hU'δ : U' * δ ≤ 1 :=
    (mul_comm δ U') ▸ (le_div_iff₀ hU').mp (hδε₁.trans εU)
  have hU'Lam : lam * (U' * δ) ≤ 1 := calc
    _ = δ * (lam * U') := by ring
    _ ≤ 1 := (le_div_iff₀ (mul_pos hlam hU')).mp (hδε₁.trans εLam)
  have hUδ' := mul_le_mul_of_nonneg_right (show U ≤ U' from le_max_left ..) hδ
  obtain ⟨hOld, hCursors, hMark⟩ := ordinary P Q J F tags hτ hwide hrate hbb hδ hδO hq
    hP hQ hDiff hPT hQT
  let weight z := Item5AddressFamily.allSegmentsWeight D τ (keep z)
  let Mass (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ) (z : Bool) :=
    let s := infraredScale D.shell n
    Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (weight z)) κ b s s
  have sideFor (R : Item5PrescribedExpansion D) (hR : R.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
      (hRTag : R.OrdinaryEndpointBudget κWide bWide J tags q)
      (hR₀ : ∀ n ≤ J, ∀ z, Mass (R.toPrimitive.addressRemainder n) n z ≤
        ENNReal.ofReal (B₀ * (if z then q else δ))) (n : ℕ) (hn : n ≤ J) (z : Bool) :
      let Z := R.toPrimitive.withUnitSource k e v w
      let s := infraredScale D.shell n
      Env (item5RelativeOccurrenceRow (Z.addressRemainder n) (D.item5PositiveAddressTransport.remainder Z n 0)
        F (weight z) κ b s s) (ENNReal.ofReal ((if z then q else 1) * item5UnitProfile k n * (if z then BT else B))) := by
    intro Z s
    have h := side AD R k e v w hR tags hRTag hτ hwide hrate hbb hδ hδε₁ hq hz₁ hzδ hℓ₀ hℓ hzℓ
      (hUδ'.trans hU'δ) ((mul_le_mul_of_nonneg_left hUδ' hlam.le).trans hU'Lam) F
      (fun i hi z => by
        have hh := hR₀ i hi z
        cases z <;> simpa only [Mass, weight, keep, Bool.false_eq_true, false_implies,
          true_implies, ite_false, ite_true] using hh) n (Nat.le_succ_of_le hn) z
    cases z <;> simpa only [Z, weight, keep, Bool.false_eq_true, false_implies,
      true_implies, ite_false, ite_true] using h
  have cursorSide u n (hn : n ≤ J) z :
      let Z := (P.toPrimitive.replaceBefore Q.toPrimitive u).withUnitSource k e v w
      let s := infraredScale D.shell n
      Env (item5RelativeOccurrenceRow (Z.addressRemainder n) (D.item5PositiveAddressTransport.remainder Z n 0)
        F (weight z) κ b s s) (ENNReal.ofReal ((if z then q else 1) * item5UnitProfile k n * (if z then BT else B))) := by
    let R := P.replaceBefore Q u
    have he : R.toPrimitive = P.toPrimitive.replaceBefore Q.toPrimitive u := toPrimitive_replaceBefore P Q u
    have hh := sideFor R (admissible_replaceBefore hP hQ u) (ordinaryEndpointBudget_replaceBefore hPT hQT u)
      (fun i hi a => he.symm ▸ hCursors u i (Nat.le_succ_of_le hi) a) n hn z
    rwa [he] at hh
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  let g := item5UnitProfile k j
  have hg : 0 ≤ g := by unfold g item5UnitProfile memory; split <;> positivity
  let Old (birth : Option ℕ) := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
  let New (birth : Option ℕ) := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
  let Mark (X Y : Item5PrimitivePrefix D) :=
    item5SourceAddressMassAtPin (fun p => (X.addressFieldMarks Y j p (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F (weight tag)) κ b s t 0 (anchor e)
  let Side (X : Item5PrimitivePrefix D) :=
    item5SourceAddressMassAtPin (fun p =>
      (X.addressFieldRows j p (X.addressRemainder j)).cutoffMass F (weight tag)) κ b s t 0 (anchor e)
  have hGuard {R : ℝ} (hR : R ≤ U') : R * δ ≤ 1 ∧ lam * (R * δ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hR hδ
    exact ⟨h.trans hU'δ, (mul_le_mul_of_nonneg_left h hlam.le).trans hU'Lam⟩
  obtain ⟨hUδ, hUlam⟩ := hGuard (show U ≤ U' from le_max_left ..)
  obtain ⟨hCardδ, hCardlam⟩ := hGuard ((le_max_left ..).trans (le_max_right ..) :
    (Item5InputComponent.all.card : ℝ) ≤ U')
  obtain ⟨hCompδ, hComplam⟩ := hGuard ((le_max_right ..).trans (le_max_right ..) :
    max 1 ((Item5InputComponent.all.card : ℝ) * (B₀ + (6 * b ^ 2 + 5 * b ^ 4))) ≤ U')
  have hδlam : lam * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hU) hlam.le).trans hUlam
  have hSideCap : Side ((P.toPrimitive.replaceBefore Q.toPrimitive j).withUnitSource k e v w) ≤
      ENNReal.ofReal (L * activity tag * g) := by
    let R := P.replaceBefore Q j
    have hR : R.toPrimitive = P.toPrimitive.replaceBefore Q.toPrimitive j := toPrimitive_replaceBefore P Q j
    have hRa := admissible_replaceBefore hP hQ j
    have hRt := ordinaryEndpointBudget_replaceBefore hPT hQT j
    rw [← hR]
    cases j with
    | zero =>
      have h := zeroSide R k e v w F tags hκ.le hτ hwide hrate hbb hδ hδ₁ hq hδlam hRa hRt tag (anchor e)
      have he : (if tag then fun ts : List (Option ℕ) => ∃ l ∈ ts, l ∈ tags else fun _ => True) =
          keep tag := by cases tag <;> simp [keep]
      simp only [he] at h
      refine h.trans ?_
      have hAct : (if tag then ENNReal.ofReal q else 1) = ENNReal.ofReal (activity tag) := by cases tag <;> simp [activity]
      rw [hAct, ← ENNReal.ofReal_toReal hCS₀.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity [hact tag])]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (hact tag)) hg)
    | succ n =>
      have h := positiveSide R k e v w n J F tags hj hκ.le hτ hrate hδ hq hz₁ hzδ hRa hRt hUδ hUlam
        (fun z => by
          have he : (fun r : Item5OrdinaryRow => ((R.toPrimitive.withUnitSource k e v w).addressRemainder
              (n + 1) r.slot).cutoffMass F (weight z)) =
              fun r => (R.toPrimitive.addressRemainder (n + 1) r.slot).cutoffMass F (weight z) := by
            funext r
            rw [R.toPrimitive.withUnitSource_addressRemainder_nil (n + 1) k e v w r.slot rfl]
          rw [he, hR]
          exact hCursors (n + 1) (n + 1) (Nat.le_succ_of_le hj) z)
        (fun o ho z => by
          obtain rfl := Nat.eq_zero_of_le_zero ho
          rw [show R.toPrimitive.withUnitSource k e v w =
            (P.toPrimitive.replaceBefore Q.toPrimitive (n + 1)).withUnitSource k e v w by rw [hR]]
          refine (cursorSide (n + 1) (n + 1) hj z).of_le (fun _ _ => le_rfl) ?_
          simp only [zero_add, pow_one]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (by cases z; exact le_max_left ..; exact le_max_right ..) (by positivity [hact z]))) tag (anchor e)
      refine h.trans ?_
      simp only [zero_add, pow_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (hact tag)) hg)
  have hMarkCap (birth : Option ℕ) (hbirth : birth.getD 0 ≤ j) :
      Mark ((Old birth).withUnitSource k e v w) ((New birth).withUnitSource k e v w) ≤
        ENNReal.ofReal (A * activity tag * g *
          (birth.elim aIn a * memory (1 / 2) j (birth.getD 0))) := by
    let old := Old birth
    let new := New birth
    let X := old.withUnitSource k e v w
    let Y := new.withUnitSource k e v w
    let d := birth.elim aIn a * memory (1 / 2) j (birth.getD 0)
    have hd₀ : 0 ≤ birth.elim aIn a := by
      cases birth with
      | none => exact hDiff.1
      | some l => exact (hDiff.2.2.2 l (hbirth.trans hj)).1
    have hd : 0 ≤ d := by unfold d memory; positivity
    have hPrice (C : ENNReal) (hC : C < ⊤) (hCA : C.toReal ≤ A) :
        C * ENNReal.ofReal (activity tag) * ENNReal.ofReal (d * g) ≤
          ENNReal.ofReal (A * activity tag * g * d) := by
      rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity [hact tag])]
      exact ENNReal.ofReal_le_ofReal (calc
        _ ≤ A * activity tag * (d * g) := by gcongr
        _ = _ := by ring)
    have hflag : (if tag then ENNReal.ofReal q else 1) = ENNReal.ofReal (activity tag) := by
      cases tag <;> simp [activity]
    change Mark X Y ≤ ENNReal.ofReal (A * activity tag * g * d)
    cases j with
    | zero =>
      cases birth with
      | none =>
        have h := endpoint P Q k e v w J F tags hκ.le hτ hwide hrate hbb hδ hδ₁ hq hδlam
          hP hQ hDiff hPT hQT tag (anchor e)
        rw [← Item5PrimitivePrefix.withUnitSource_replaceBefore] at h
        rw [hflag] at h
        exact h.trans (by simpa [d, memory] using hPrice CE hCE (le_max_left ..))
      | some l =>
        have hl : l = 0 := Nat.eq_zero_of_le_zero hbirth
        subst l
        have h := zeroBirth P Q k e v w J F tags hκ.le hτ hwide hrate hbb hδ hq hz₁
          hCardδ hCardlam hP hQ hDiff hQT tag (anchor e)
        rw [← Item5PrimitivePrefix.withUnitSource_replaceBefore, ← Item5PrimitivePrefix.withUnitSource_replaceBefore, hflag] at h
        exact h.trans (by simpa [d, memory] using hPrice CZ hCZ ((le_max_left ..).trans (le_max_right ..)))
    | succ n =>
      have hOrdBoth (Z : Item5PrimitivePrefix D) (hZ : Z = old ∨ Z = new) (z : Bool) :
          Mass (Z.addressRemainder (n + 1)) (n + 1) z ≤ ENNReal.ofReal (B₀ * (if z then q else δ)) := by
        rcases hZ with rfl | rfl
        · cases birth with
          | none => exact hOld _ (Nat.le_succ_of_le hj) z
          | some a => exact hCursors a _ (Nat.le_succ_of_le hj) z
        · exact hCursors (birth.elim 0 Nat.succ) _ (Nat.le_succ_of_le hj) z
      have hSideBoth (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (z : Bool) :
          Env (item5RelativeOccurrenceRow (Z.addressRemainder (n + 1))
            (D.item5PositiveAddressTransport.remainder Z (n + 1) 0) F (weight z) κ b s s)
            (ENNReal.ofReal (activity z * g * (if z then BT else B))) := by
        rcases hZ with rfl | rfl
        · cases birth with
          | none =>
            exact sideFor P hP hPT (fun i hi a => hOld i (Nat.le_succ_of_le hi) a) _ hj z
          | some l => exact cursorSide l _ hj z
        · exact cursorSide (birth.elim 0 Nat.succ) _ hj z
      have hActEq (z : Bool) :
          (if z then ENNReal.ofReal (U * q) else 1) =
            ENNReal.ofReal ((if z then U else 1) * activity z) := by
        cases z <;> simp [activity]
      by_cases hprev : birth.getD 0 < n + 1
      · have hn : birth.getD 0 ≤ n := Nat.lt_succ_iff.mp hprev
        let OM (z : Bool) := ENNReal.ofReal (2 * (if z then CT else CO))
        let SP (z : Bool) := ENNReal.ofReal (if z then BT else B)
        have hOrdMark (z : Bool) :
            Mass (old.addressRemainderChange new (n + 1)) (n + 1) z ≤
              ENNReal.ofReal d * (if z then ENNReal.ofReal (U * q) else 1) * OM z := by
          refine (hMark birth n hn (Nat.le_of_succ_le hj) z).trans ?_
          have hc : 0 ≤ (if z then CT else CO) := by cases z <;> simp [hCT.le, hCO.le]
          rw [hActEq, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (by positivity [hd, hact z])]
          apply ENNReal.ofReal_le_ofReal
          have hM := item5_memory_pred_threeQuarters_le_half n (birth.getD 0)
          unfold d
          cases z
          · simp only [Bool.false_eq_true, ite_false, activity, mul_one]
            calc
              _ ≤ (CO * birth.elim aIn a) * (2 * memory (1 / 2) (n + 1) (birth.getD 0)) :=
                mul_le_mul_of_nonneg_left hM (mul_nonneg hCO.le hd₀)
              _ = _ := by ring
          · simp only [ite_true, activity]
            calc
              _ ≤ ((CT * q) * birth.elim aIn a) * (2 * memory (1 / 2) (n + 1) (birth.getD 0)) :=
                mul_le_mul_of_nonneg_left hM (by positivity)
              _ ≤ _ := by
                have hh := mul_le_mul_of_nonneg_right hU
                  (show 0 ≤ 2 * CT * q * (birth.elim aIn a * memory (1 / 2) (n + 1) (birth.getD 0)) from by
                    unfold memory; positivity)
                nlinarith only [hh]
        have hOrdK z : OM z ≤ K := ENNReal.ofReal_le_ofReal (by
          unfold K₀
          apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
          gcongr
          cases z
          · exact le_max_left ..
          · exact le_max_right ..)
        have hSideK z : SP z + (if z then 0 else ENNReal.ofReal S) ≤ K := by
          cases z
          · simp only [SP, Bool.false_eq_true, ite_false, ← ENNReal.ofReal_add hB hS]
            exact ENNReal.ofReal_le_ofReal ((add_le_add (le_max_left B BT) (le_refl S)).trans
              ((le_max_right ..).trans (le_max_right ..)))
          · simp only [SP, ite_true, add_zero]
            exact ENNReal.ofReal_le_ofReal ((le_max_right B BT).trans
              ((le_add_of_nonneg_right hS).trans ((le_max_right ..).trans (le_max_right ..))))
        have hUnitMark (z : Bool) :
            Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (n + 1))
              (D.item5PositiveAddressTransport.marked X Y (n + 1) 0) F (weight z) κ b s s)
              (ENNReal.ofReal d * (if z then ENNReal.ofReal (U * q) else 1) * ENNReal.ofReal g *
                ENNReal.ofReal (if z then ET else E)) := by
          have h := marks P Q k e v w J F tags hValid hτ hwide hrate hbb hδ
            (hδε.trans (min_le_right ..)) hq hℓ₀ hℓ hz₁ hzδ hzℓ hP hQ hDiff hPT hQT
            hU'δ hU'Lam birth (hbirth.trans hj) (fun Z hZ i hi z => ?_)
            (hMark birth) (fun Z hZ i hi z => ?_) n hn (Nat.le_of_succ_le hj) z
          · refine h.of_le (fun _ _ => le_rfl) (le_of_eq ?_)
            have ha : 0 ≤ (if z then U * q else 1 : ℝ) := by cases z <;> simp [mul_nonneg (zero_le_one.trans hU) hq]
            have he : (if z then ENNReal.ofReal (U * q) else 1) = ENNReal.ofReal (if z then U * q else 1) := by
              cases z <;> simp
            rw [he, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (mul_nonneg hd ha),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hd ha) hg)]
            exact congrArg ENNReal.ofReal (by ring)
          · rcases hZ with rfl | rfl
            · cases birth with
              | none => exact hOld i (Nat.le_succ_of_le hi) z
              | some l => exact hCursors l i (Nat.le_succ_of_le hi) z
            · exact hCursors (birth.elim 0 Nat.succ) i (Nat.le_succ_of_le hi) z
          · rcases hZ with rfl | rfl
            · cases birth with
              | none => exact sideFor P hP hPT (fun x hx a => hOld x (Nat.le_succ_of_le hx) a) i hi z
              | some l => exact cursorSide l i hi z
            · exact cursorSide (birth.elim 0 Nat.succ) i hi z
        have hSib (z p : Bool) : Env (item5RelativeOccurrenceRow
            (Item5ChildRequest.siblingSide (X.addressRemainder (n + 1)) (Y.addressRemainder (n + 1)) p)
            (Item5BranchPlacementLabel.siblingRelativeTransport X Y (n + 1) p 0) F (weight z) κ b s s)
            ((if z then ENNReal.ofReal (U * q) else 1) * ENNReal.ofReal g * SP z) := by
          have hz : activity z ≤ (if z then U else 1) * activity z := by
            cases z
            · simp [activity]
            · exact le_mul_of_one_le_left hq hU
          have he : (if z then ENNReal.ofReal (U * q) else 1) * ENNReal.ofReal g * SP z =
              ENNReal.ofReal (((if z then U else 1) * activity z) * g * (if z then BT else B)) := by
            rw [hActEq, ← ENNReal.ofReal_mul (by positivity [hact z]),
              ← ENNReal.ofReal_mul (by positivity [hact z])]
          rw [he]
          have hc : 0 ≤ (if z then BT else B) := by cases z <;> simp [hB, hBT]
          have hm := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hz hg) hc)
          cases p
          · exact (hSideBoth X (.inl rfl) z).of_le (fun _ _ => le_rfl) hm
          · exact (hSideBoth Y (.inr rfl) z).of_le (fun _ _ => le_rfl) hm
        let P₀ := P.toPrimitive.withUnitSource k e v w
        let Q₀ := Q.toPrimitive.withUnitSource k e v w
        let X' := birth.elim P₀ (P₀.replaceBefore Q₀)
        let Y' := P₀.replaceBefore Q₀ (birth.elim 0 Nat.succ)
        have hX : X' = X := by
          cases birth with
          | none => rfl
          | some l => exact (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w l).symm
        have hY : Y' = Y :=
          (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w (birth.elim 0 Nat.succ)).symm
        have hK₁ : 1 ≤ K := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hK₀
        have hUnitMark' (z : Bool) :
            Env (item5RelativeOccurrenceRow (X'.addressRemainderChange Y' (n + 1))
              (D.item5PositiveAddressTransport.marked X' Y' (n + 1) 0) F (weight z) κ b s s)
              (ENNReal.ofReal d * (if z then ENNReal.ofReal (U * q) else 1) * ENNReal.ofReal g *
                ENNReal.ofReal (if z then ET else E)) := by
          rw [hX, hY]
          exact hUnitMark z
        have hSib' (z p : Bool) :
            Env (item5RelativeOccurrenceRow
              (Item5ChildRequest.siblingSide (X'.addressRemainder (n + 1)) (Y'.addressRemainder (n + 1)) p)
              (Item5BranchPlacementLabel.siblingRelativeTransport X' Y' (n + 1) p 0) F (weight z) κ b s s)
              ((if z then ENNReal.ofReal (U * q) else 1) * ENNReal.ofReal g * SP z) := by
          rw [hX, hY]
          exact hSib z p
        have h := unitSourceFieldMarksAtPin_inherited_le_of_admissible D P Q k e v w n J hj birth
          (fun l hl => by simpa only [hl, Option.getD_some] using hprev) F tags
          hP hPT hκ.le hτ hrate hb hc₁.le hcΓ hM hδ hq hB₀₀ hE hET hz₁ hzδ hdegree
          hK₁ ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top OM SP hOrdK hSideK hUδ hUlam hOrdBoth hOrdMark
          hUnitMark' hSib' tag (anchor e)
        change Mark X' Y' ≤ _ at h
        rw [hX, hY] at h
        refine h.trans ?_
        have hV : 0 ≤ (if tag then ET else E) := by cases tag <;> simp [hE, hET]
        let branch := if tag then 2 * lam * (U * δ * ET + E) else 2 * lam * (U * δ) * E
        have hBranch : 0 ≤ branch := by unfold branch; split <;> positivity
        have hbr : (if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
            else ENNReal.ofReal (2 * lam * (U * δ) * E)) = ENNReal.ofReal branch := by cases tag <;> rfl
        have hCoeff : (2 : ℝ)⁻¹ * Cu * (if tag then ET else E) + (branch + alloc.toReal) ≤ I := by
          have hEmax : E ≤ max E ET := le_max_left ..
          have hETmax : ET ≤ max E ET := le_max_right ..
          have hbranch : branch ≤ 4 * lam * max E ET := by
            unfold branch
            split
            · have hprod := mul_le_of_le_one_left hET hUδ
              exact (mul_le_mul_of_nonneg_left (add_le_add (hprod.trans hETmax) hEmax)
                (show 0 ≤ 2 * lam by positivity)).trans_eq (by ring)
            · have hprod := mul_le_of_le_one_left hE hUδ
              calc
                _ ≤ 2 * lam * max E ET := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (hprod.trans hEmax) (by positivity)
                _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hlam.le]) (le_trans hE hEmax)
          have hu : (2 : ℝ)⁻¹ * Cu * (if tag then ET else E) ≤ Cu * max E ET :=
            mul_le_mul (by linarith) (by cases tag <;> simp [hEmax, hETmax]) hV hCu
          unfold I
          rw [add_mul]
          linarith
        let act := (if tag then U else 1) * activity tag
        have hAct : 0 ≤ act := by unfold act; split <;> positivity [hact tag]
        change (if tag then ENNReal.ofReal (U * q) else 1) * (ENNReal.ofReal d * ENNReal.ofReal g) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹ * Cu) * ENNReal.ofReal (if tag then ET else E) +
           ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
             else ENNReal.ofReal (2 * lam * (U * δ) * E)) + alloc)) ≤ _
        rw [hActEq, hbr, ← ENNReal.ofReal_toReal hAlloc.ne,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)⁻¹ * Cu),
          ← ENNReal.ofReal_add hBranch ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_add (by positivity) (add_nonneg hBranch ENNReal.toReal_nonneg),
          ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul hAct, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hActU : act ≤ U * activity tag := by
          unfold act
          apply mul_le_mul_of_nonneg_right _ (hact tag)
          split
          · exact le_rfl
          · exact hU
        calc
          _ ≤ (U * activity tag * (d * g)) * I :=
            mul_le_mul (mul_le_mul_of_nonneg_right hActU (mul_nonneg hd hg)) hCoeff
              (by positivity [hV]) (by positivity [hact tag])
          _ = (U * I) * (activity tag * g * d) := by ring
          _ ≤ _ := by
            rw [mul_assoc (A * activity tag) g d, mul_assoc A, mul_assoc (activity tag) g d]
            have hIA : U * I ≤ A := (le_max_right (2 * CA) _).trans
              ((le_max_right CZ.toReal _).trans (le_max_right CE.toReal _))
            exact mul_le_mul_of_nonneg_right hIA (mul_nonneg (hact tag) (mul_nonneg hg hd))
      · have hEq : birth = some (n + 1) := by
          cases birth with
          | none => exact (hprev (Nat.succ_pos n)).elim
          | some l => congr 1; exact le_antisymm hbirth (Nat.le_of_not_gt hprev)
        subst birth
        let X' := (P.toPrimitive.withUnitSource k e v w).replaceBefore (Q.toPrimitive.withUnitSource k e v w) (n + 1)
        let Y' := (P.toPrimitive.withUnitSource k e v w).replaceBefore (Q.toPrimitive.withUnitSource k e v w) (n + 2)
        have hX : X' = X := (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w (n + 1)).symm
        have hY : Y' = Y := (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w (n + 2)).symm
        have hOrd' Z (hZ : Z = X' ∨ Z = Y') z :
            Item5OrdinaryRow.mass (Item5BranchPlacementLabel.emptyBirthPredecessorRows Z (n + 1) F τ (keep z))
              κ b s s ≤ ENNReal.ofReal (B₀ * (if z then q else δ)) := by
          rcases hZ with rfl | rfl
          · rw [hX]
            have he : Item5BranchPlacementLabel.emptyBirthPredecessorRows X (n + 1) F τ (keep z) =
                Item5BranchPlacementLabel.emptyBirthPredecessorRows old (n + 1) F τ (keep z) := by
              funext r
              unfold Item5BranchPlacementLabel.emptyBirthPredecessorRows X
              rw [old.withUnitSource_addressRemainder_nil (n + 1) k e v w r.slot rfl]
            rw [he]
            exact hOrdBoth old (.inl rfl) z
          · rw [hY]
            have he : Item5BranchPlacementLabel.emptyBirthPredecessorRows Y (n + 1) F τ (keep z) =
                Item5BranchPlacementLabel.emptyBirthPredecessorRows new (n + 1) F τ (keep z) := by
              funext r
              unfold Item5BranchPlacementLabel.emptyBirthPredecessorRows Y
              rw [new.withUnitSource_addressRemainder_nil (n + 1) k e v w r.slot rfl]
            rw [he]
            exact hOrdBoth new (.inr rfl) z
        have hPred Z (hZ : Z = X' ∨ Z = Y') z o (ho : o ≤ 0) :
            Env (item5RelativeOccurrenceRow (Z.addressRemainder (n + 1))
              (D.item5PositiveAddressTransport.remainder Z (n + 1) o) F (weight z) κ b s s)
              (ENNReal.ofReal (activity z * g ^ (o + 1) * Bmax)) := by
          obtain rfl := Nat.eq_zero_of_le_zero ho
          refine (hSideBoth Z (by simpa only [hX, hY] using hZ) z).of_le (fun _ _ => le_rfl) ?_
          simp only [zero_add, pow_one]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (by cases z; exact le_max_left ..; exact le_max_right ..) (mul_nonneg (hact z) hg))
        have hW := positiveBirth P Q k e v w n J F tags hj hκ.le hτ hrate hδ hq hz₁ hzδ
          hCompδ hComplam hP hQ hDiff hPT hQT hOrd' hPred
        let cap (_ : Bool) := ENNReal.ofReal (CA * activity tag * g * a (n + 1))
        have hMass := X'.sourceFieldMarksAtPin_le_of_wickEnvelopes Y' (n + 1) 0 F κ b τ (keep tag)
          cap (fun flag => by simpa only [cap, zero_add, pow_one] using hW flag tag) (anchor e)
        rw [hX, hY] at hMass
        refine hMass.trans ?_
        unfold cap
        rw [← ENNReal.ofReal_add (by positivity [(hDiff.2.2.2 (n + 1) hj).1, hact tag])
          (by positivity [(hDiff.2.2.2 (n + 1) hj).1, hact tag])]
        apply ENNReal.ofReal_le_ofReal
        have hd' : d = a (n + 1) := by simp [d, memory]
        rw [hd']
        calc
          _ = (2 * CA) * (activity tag * g * a (n + 1)) := by ring
          _ ≤ _ := by
            rw [mul_assoc (A * activity tag) g (a (n + 1)), mul_assoc A,
              mul_assoc (activity tag) g (a (n + 1))]
            have hCA' : 2 * CA ≤ A := (le_max_left _ (U * I)).trans
              ((le_max_right CZ.toReal _).trans (le_max_right CE.toReal _))
            exact mul_le_mul_of_nonneg_right hCA'
              (mul_nonneg (hact tag) (mul_nonneg hg (hDiff.2.2.2 (n + 1) hj).1))
  let oldI (i : Option (Fin (j + 1))) :=
    (i.elim P.toPrimitive (fun l => P.toPrimitive.replaceBefore Q.toPrimitive l.val)).withUnitSource k e v w
  let newI (i : Option (Fin (j + 1))) :=
    (P.toPrimitive.replaceBefore Q.toPrimitive (i.elim 0 (fun l => l.val + 1))).withUnitSource k e v w
  have hMarked (i : Option (Fin (j + 1))) :
      let birth := i.map Fin.val
      Mark (oldI i) (newI i) ≤
        ENNReal.ofReal (A * activity tag * g * (birth.elim aIn a * memory (1 / 2) j (birth.getD 0))) := by
    cases i with
    | none => exact hMarkCap none (Nat.zero_le j)
    | some l => exact hMarkCap (some l.val) (Nat.le_of_lt_succ l.isLt)
  have hSide' (i : Fin (j + 1)) (hi : i.val = j) :
      Side (oldI (some i)) ≤ ENNReal.ofReal (L * activity tag * g) := by
    unfold oldI
    simp only [Option.elim, hi]
    exact hSideCap
  have h := P.unitMarkedMass_le_of_pinnedFieldBounds Q hP hQ hDiff hz₁ hκ.le hb₂ hτ
    (A := A * activity tag) (B := L * activity tag)
    (mul_nonneg hA (hact tag)) (mul_nonneg hL (hact tag)) j k hj hk F e v w v' w' (keep tag)
    hMarked hSide' subset path hsubset
  refine h.trans_eq ?_
  change (2 * (A * activity tag) + 4 * (L * activity tag)) *
    memory (1 / 4) j k * activities j (1 / 4) aIn a =
    (2 * A + 4 * L) * activity tag * memory (1 / 4) j k * activities j (1 / 4) aIn a
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
