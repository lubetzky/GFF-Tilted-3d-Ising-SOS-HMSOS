-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthBranchSummed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointFirstTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedAtWeights
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPrimitiveMemory
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthCarry
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthInitial
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthPositive
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthPrices
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryEndpoint
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryMass
public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryPrimitive
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # Ordinary chronological memory with common marked prefactors -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

private theorem self_differenceBudget {D : KernelChart} (P : Item5PrescribedExpansion D)
    (κ b ρ c₁ cΓ M η : ℝ) (J : ℕ) :
    P.DifferenceBudget P κ b ρ c₁ cΓ M η 0 (fun _ => 0) J := by
  refine ⟨le_rfl, ?_, ?_, fun t _ => ⟨le_rfl, by simp, by simp, ?_⟩⟩
  · simp [wickJoinedNormAt, JetKernel.add, JetKernel.smul]
  · simp [item5EndpointMass, item5Difference, jointSectorMass]
  · intro α β _
    simp

/-- The chronological ordinary birth at every positive shell, including
the local and ratio carry and all unary and branching placements. The
sampler is applied on the same common cutoff with the original tag. -/
private theorem uniform_physical_addressRemainderChange_ordinary_positiveBirth_le_of_admissible :
    ∃ κcap : ℝ, 0 < κcap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κcap →
      ∀ {b c₁ cΓ B M S : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ B → 0 ≤ M → 0 ≤ S →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ℝ, 0 < C ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ S → ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
        j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
        0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
        let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
        x ≤ 1 → c₁ / cΓ * x ≤ 1 →
        D.sampler.Valid D.shell (j + 2) →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        P.OrdinaryEndpointBudget κWide bWide J tags q →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        let t := j + 1
        let old := P.toPrimitive.replaceBefore Q.toPrimitive t
        let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
        let s := infraredScale D.shell t
        let s' := infraredScale D.shell (t + 1)
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
        (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
          Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
            ENNReal.ofReal (B * (if tag then q else δ))) →
        ∀ tag : Bool, Item5OrdinaryRow.mass
          (fun r => (old.addressRemainderChange new (t + 1) r.slot).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s' s' ≤
          ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  obtain ⟨κcap, hcap, hctor⟩ := physical_addressRemainderChange_ordinary_birth_le_of_predecessor
  refine ⟨κcap, hcap, ?_⟩
  intro κ hκ hκcap b c₁ cΓ B M S hb h₁ hΓ hB hM hS hdegree
  obtain ⟨Ctrim, hCtrim, hctor⟩ := hctor κ hκ hκcap
  obtain ⟨Cunary, hCunary, hunary⟩ :=
    uniform_ordinaryWickMarkMass_unary_birth_le_of_admissible (c₁ := c₁) hb hΓ hB hM hS hdegree
  obtain ⟨Cbranch, hCbranch, hbranch⟩ :=
    uniform_ordinaryWickMarkMass_branch_birth_le_of_admissible hb h₁ hΓ hB hM hS hdegree
  let Ccarry := 6 * Ctrim * B + 1
  have hCcarry : 0 < Ccarry :=
    add_pos_of_nonneg_of_pos (by positivity : 0 ≤ 6 * Ctrim * B) zero_lt_one
  refine ⟨Ccarry + Ctrim * (Cunary + Cbranch), by positivity, ?_⟩
  intro A D hJet
  intro P Q j J hj F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hτ hrate hδ hδ₁ hq hsmall hzδ x hx hx' hv hP hQ hPQ hTagsP hTagsQ t old new s s' keep hPred tag
  have hTwo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hRoot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hTwo)
  have hκWide : κ ≤ κWide := (le_add_of_nonneg_right hτ).trans
    ((le_mul_of_one_le_right (add_nonneg hκ.le hτ) hRoot).trans hrate)
  let e := if tag then q else 1
  have he : 0 ≤ e := by cases tag <;> simp [e, hq]
  have ha := (hPQ.2.2.2 t hj).1
  have hu := hunary D rfl hJet P Q j J hj F tags hκ.le hκWide hδ hδ₁ hq hsmall
    hP hQ hPQ hTagsQ hPred tag
  have hbr := hbranch D rfl hJet P Q j J hj F tags hκ.le hτ hrate hδ hδ₁ hq hsmall hzδ hx hx'
    hP hQ hPQ hTagsP hTagsQ hPred tag
  have hh := hctor b hb A P Q t J hj hv F τ tags hδ hδ₁ hq hB hsmall hP hQ hPQ tag
    (hPred old (Or.inl rfl) tag)
  refine hh.trans ((add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hu hbr))).trans ?_)
  change ENNReal.ofReal (Ccarry * e * a t) +
      ENNReal.ofReal Ctrim *
        (ENNReal.ofReal (Cunary * e * a t) + ENNReal.ofReal (Cbranch * e * a t)) ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hCtrim.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Uniform ordinary mass and inherited memory for every primitive
chronological switch. At the birth the estimate uses the ordinary
mixed-cursor induction on the same weights. The later tagged bound
also accounts for a distinct tagged sibling. -/
private theorem uniform_physical_ordinaryPrimitiveMemory_at_weights_of_admissible
    {c₁ cΓ Cz M S : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∃ T : ℝ, 0 < T ∧ ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        T * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) ≤
          ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 8 →
        ∃ B ε : ℝ, 1 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧
        ∃ C Ctag : ℝ, 0 < C ∧ 0 < Ctag ∧
        ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
        (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ S →
        ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ) (F : Item5Cutoff)
          (tags : Set (Option ℕ)) {κWide τ bWide ρ Cend Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
          0 ≤ τ → κ + 12 * τ ≤ κWide →
          (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
          0 ≤ δ → δ ≤ ε → 0 ≤ q →
          P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
          P.OrdinaryEndpointBudget κWide bWide J tags q →
          Q.OrdinaryEndpointBudget κWide bWide J tags q →
          let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
          let Mass (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ) (tag : Bool) :=
            let s := infraredScale D.shell n
            Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s
          (∀ cursor n, n ≤ J + 1 → ∀ tag : Bool,
            Mass ((P.toPrimitive.replaceBefore Q.toPrimitive cursor).addressRemainder n) n tag ≤
              ENNReal.ofReal (B * (if tag then q else δ))) ∧
          ∀ k j, k ≤ j → j ≤ J → ∀ tag : Bool,
            let old := P.toPrimitive.replaceBefore Q.toPrimitive k
            let new := P.toPrimitive.replaceBefore Q.toPrimitive (k + 1)
            Mass (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
              ENNReal.ofReal ((if tag then Ctag * q else C) * a k * memory (3 / 4) j k) := by
  obtain ⟨capO, hcapO, hOrd⟩ := physical_ordinaryMixedRemainder_at_weights_of_admissible h₁ hΓ hCz M
  obtain ⟨capT, hcapT, hTrim⟩ := Item5OrdinaryTrimAddress.physical_summedProbeMass_bound
  obtain ⟨capI, hcapI, hInit⟩ := physical_addressRemainderChange_ordinary_initialBirth_le_of_admissible
  obtain ⟨capP, hcapP, hPos⟩ := uniform_physical_addressRemainderChange_ordinary_positiveBirth_le_of_admissible
  refine ⟨min (min capO capT) (min capI capP), lt_min (lt_min hcapO hcapT) (lt_min hcapI hcapP), ?_⟩
  intro κ hκ hcap
  obtain ⟨TO, hTO, hOrd⟩ := hOrd κ hκ (hcap.trans ((min_le_left ..).trans (min_le_left ..)))
  obtain ⟨TT, hTT, hTrim⟩ := hTrim κ hκ (hcap.trans ((min_le_left ..).trans (min_le_right ..)))
  let T := max TO TT
  refine ⟨T, hTO.trans_le (le_max_left ..), ?_⟩
  intro b hb hdegree hUnary
  let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let carry := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let g := decay - carry
  have hg : 0 < g := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have hg₁ : g ≤ 1 - carry :=
    sub_le_sub_right (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) _
  have hU : 0 ≤ U := by unfold U; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hUO : TO * U ≤ (1 - carry) / 8 :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) hU).trans
      (hUnary.trans (div_le_div_of_nonneg_right hg₁ (by norm_num)))
  have hUT : TT * U ≤ g / 8 :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) hU).trans hUnary
  obtain ⟨B, ε₀, hB, hε₀, hε₁, hOrd⟩ := hOrd b hb hdegree hUO
  let L := B + (6 * b ^ 2 + 5 * b ^ 4)
  let lam := c₁ / cΓ
  let Cb := 8 * lam * L
  have hL : 1 ≤ L := hB.trans (le_add_of_nonneg_right (by positivity))
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hCb : 0 < Cb := by unfold Cb; positivity [zero_lt_one.trans_le hL]
  let ε := min ε₀ (min (1 / (96 * (Cz + 1))) (min (1 / L) (min (1 / Cb) (g / (4 * TT * Cb)))))
  have hε : 0 < ε := by unfold ε; positivity [zero_lt_one.trans_le hL]
  have hεO : ε ≤ ε₀ := min_le_left ..
  refine ⟨B, ε, hB, hε, hεO.trans hε₁, ?_⟩
  obtain ⟨CI, hCI, hInit⟩ := hInit κ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..)))
    hb h₁.le hΓ hM hdegree
  obtain ⟨CP, hCP, hPos⟩ := hPos κ hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
    hb h₁.le hΓ (zero_le_one.trans hB) hM hS hdegree
  let C := max CI CP
  let Ctag := max C (4 * C * TT * Cb / g)
  have hC : 0 < C := hCI.trans_le (le_max_left ..)
  have hCtag : 0 < Ctag := hC.trans_le (le_max_left ..)
  refine ⟨C, Ctag, hC, hCtag, ?_⟩
  intro AD D hJet
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
  intro P Q J F tags κWide τ bWide ρ Cend Cs δ q η aIn a
    hτ hWide hRate hbb hδ hδε hq hP hQ hPQ hTagsP hTagsQ keep Mass
  have hδ₁ := hδε.trans (hεO.trans hε₁)
  let v := L * δ
  have hδz : Cz * δ ≤ 1 / 96 := by
    have h := hδε.trans ((min_le_right ..).trans (min_le_left ..) :
      ε ≤ 1 / (96 * (Cz + 1)))
    have hp := (le_div_iff₀ (by positivity : 0 < 96 * (Cz + 1))).mp h
    nlinarith only [hp, hδ]
  have hsmall : Cz * δ ^ 2 ≤ 1 / 96 := by
    calc
      _ = (Cz * δ) * δ := by ring
      _ ≤ (1 / 96 : ℝ) * 1 := mul_le_mul hδz hδ₁ hδ (by norm_num)
      _ = _ := mul_one _
  have hzδ : Cz * δ ^ 2 ≤ δ := by
    calc
      _ = (Cz * δ) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (hδz.trans (by norm_num)) hδ
      _ = _ := one_mul _
  have hv : v ≤ 1 := by
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) :
      ε ≤ 1 / L)
    change L * δ ≤ 1
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le hL)).mp h
  have hSmall : Cb * δ ≤ 1 := by
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))) : ε ≤ 1 / Cb)
    exact (mul_comm δ Cb) ▸ (le_div_iff₀ hCb).mp h
  have hv' : lam * v ≤ 1 := by
    have hp : 8 * (lam * v) ≤ 1 := by
      calc
        _ = Cb * δ := by unfold v Cb; ring
        _ ≤ 1 := hSmall
    linarith only [hp]
  have hSmall₀ : lam * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hL) hlam.le).trans hv'
  have hBranch : TT * (Cb * δ) ≤ g / 4 := by
    have hx := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..))) : ε ≤ g / (4 * TT * Cb))
    have hp := (le_div_iff₀ (by positivity : 0 < 4 * TT * Cb)).mp hx
    linarith only [hp]
  have hgap : TT * (U + Cb * δ) ≤ g / 2 := by
    rw [mul_add]
    linarith only [hUT, hBranch, hg]
  have htag : TT * ((U + Cb * δ) * Ctag + Cb * C) ≤ g * Ctag := by
    have hquot := (div_le_iff₀ hg).mp (show 4 * C * TT * Cb / g ≤ Ctag from le_max_right ..)
    have hdiag := mul_le_mul_of_nonneg_right hgap hCtag.le
    nlinarith only [hquot, hdiag, mul_nonneg hg.le hCtag.le]
  have hBorn (cursor n : ℕ) (hn : n ≤ J + 1) (tag : Bool) :
      Mass ((P.toPrimitive.replaceBefore Q.toPrimitive cursor).addressRemainder n) n tag ≤
        ENNReal.ofReal (B * (if tag then q else δ)) := by
    have h := hOrd AD hP hQ tags hTagsP hTagsQ hτ hWide hRate hbb hδ (hδε.trans hεO) hq cursor F n hn tag
    cases tag <;> simpa [Mass, keep] using h
  refine ⟨hBorn, ?_⟩
  intro k j hkj hj tag old new
  have hk := hkj.trans hj
  have ha := (hPQ.2.2.2 k hk).1
  have hseed (tag : Bool) :
      Mass (old.addressRemainderChange new (k + 1)) (k + 1) tag ≤
        ENNReal.ofReal (C * (if tag then q else 1) * a k) := by
    have hprice (A : ℝ) (hA : A ≤ C) :
        ENNReal.ofReal (A * (if tag then q else 1) * a k) ≤
          ENNReal.ofReal (C * (if tag then q else 1) * a k) := by
      have hact : 0 ≤ (if tag then q else 1) := by cases tag <;> simp [hq]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hact) ha)
    cases k with
    | zero =>
      exact (hInit AD P Q J F tags hτ hWide hRate hbb hδ hδ₁ hSmall₀ hq hsmall (hValid 0)
        hP hQ hPQ hTagsQ tag).trans (hprice CI (le_max_left ..))
    | succ k =>
      have hpred (Z : Item5PrimitivePrefix D) (hZ : Z = old ∨ Z = new) (tag : Bool) :
          Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z (k + 1) F τ (keep tag)) κ b
            (infraredScale D.shell (k + 1)) (infraredScale D.shell (k + 1)) ≤
              ENNReal.ofReal (B * (if tag then q else δ)) := by
        rcases hZ with rfl | rfl
        · exact hBorn (k + 1) (k + 1) (hk.trans (Nat.le_succ _)) tag
        · exact hBorn (k + 2) (k + 1) (hk.trans (Nat.le_succ _)) tag
      exact (hPos AD hJet P Q k J hk F tags hτ hRate hδ hδ₁ hq hsmall hzδ hv hv' (hValid (k + 1))
        hP hQ hPQ hTagsP hTagsQ hpred tag).trans (hprice CP (le_max_right ..))
  have hh := P.addressRemainderChange_ordinary_memory_of_birth Q hP hQ hPQ tags hTagsP
    hκ.le hτ hRate hb h₁ hΓ hδ hδ₁ hq (zero_le_one.trans hB) hC.le hCtag.le hTT.le
    hsmall hzδ hdegree hValid (fun F j A => hTrim AD b hb j F A) F k hk hSmall
    (hgap.trans (by linarith only [hg])) htag
    (by
      intro n hn Z hZ
      rcases hZ with rfl | rfl
      · exact ⟨by simpa [Mass, keep] using hBorn k n (hn.trans (Nat.le_succ _)) false,
          by simpa [Mass, keep] using hBorn k n (hn.trans (Nat.le_succ _)) true⟩
      · exact ⟨by simpa [Mass, keep] using hBorn (k + 1) n (hn.trans (Nat.le_succ _)) false,
          by simpa [Mass, keep] using hBorn (k + 1) n (hn.trans (Nat.le_succ _)) true⟩)
    (by simpa [Mass, keep] using hseed false)
    (by
      have hle := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show C ≤ Ctag from le_max_left ..) hq) ha)
      simpa [Mass, keep] using (hseed true).trans hle)
    j hkj hj
  cases tag
  · simpa [Mass, keep] using hh.1
  · simpa [Mass, keep] using hh.2

/-- The ordinary predecessor and chronological marked masses on the same
weights. An empty birth index selects the initial endpoint switch. A shell
index selects its primitive switch. Both estimates retain the activity of a
required ordinary endpoint, including at zero activity. -/
theorem uniform_physical_ordinaryChronologicalMemory_at_weights_of_admissible
    {c₁ cΓ Cz M S : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∃ T : ℝ, 0 < T ∧ ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        T * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) ≤
          ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 8 →
        ∃ B ε : ℝ, 1 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧
        ∃ C Ctag : ℝ, 0 < C ∧ 0 < Ctag ∧
        ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
        (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ S →
        ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ) (F : Item5Cutoff)
          (tags : Set (Option ℕ)) {κWide τ bWide ρ Cend Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
          0 ≤ τ → κ + 12 * τ ≤ κWide →
          (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
          0 ≤ δ → δ ≤ ε → 0 ≤ q →
          P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
          P.OrdinaryEndpointBudget κWide bWide J tags q →
          Q.OrdinaryEndpointBudget κWide bWide J tags q →
          let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
          let Mass (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ) (tag : Bool) :=
            let s := infraredScale D.shell n
            Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s
          (∀ n, n ≤ J + 1 → ∀ tag : Bool,
            Mass (P.toPrimitive.addressRemainder n) n tag ≤
              ENNReal.ofReal (B * (if tag then q else δ))) ∧
          (∀ cursor n, n ≤ J + 1 → ∀ tag : Bool,
            Mass ((P.toPrimitive.replaceBefore Q.toPrimitive cursor).addressRemainder n) n tag ≤
              ENNReal.ofReal (B * (if tag then q else δ))) ∧
          ∀ (birth : Option ℕ) j, birth.getD 0 ≤ j → j ≤ J → ∀ tag : Bool,
            let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
            let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
            Mass (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
              ENNReal.ofReal ((if tag then Ctag * q else C) *
                birth.elim aIn a * memory (3 / 4) j (birth.getD 0)) := by
  obtain ⟨capP, hcapP, hPrimitive⟩ := uniform_physical_ordinaryPrimitiveMemory_at_weights_of_admissible
    h₁ hΓ hCz hM hS
  obtain ⟨capE, hcapE, hEndpoint⟩ := physical_addressRemainderChange_ordinary_initialEndpoint_le_of_admissible
  obtain ⟨capT, hcapT, hTrim⟩ := Item5OrdinaryTrimAddress.physical_summedProbeMass_bound
  refine ⟨min capP (min capE capT), lt_min hcapP (lt_min hcapE hcapT), ?_⟩
  intro κ hκ hcap
  obtain ⟨TP, hTP, hPrimitive⟩ := hPrimitive κ hκ (hcap.trans (min_le_left ..))
  obtain ⟨TT, hTT, hTrim⟩ := hTrim κ hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
  let T := max TP TT
  refine ⟨T, hTP.trans_le (le_max_left ..), ?_⟩
  intro b hb hdegree hUnary
  let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let gap := decay - (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hgap : 0 < gap := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have hU : 0 ≤ U := by unfold U; positivity [jetKernelOneStepSelfConstant_nonneg]
  obtain ⟨B, εP, hB, hεP, hεP₁, CP, CPtag, hCP, hCPtag, hPrimitive⟩ :=
    hPrimitive b hb hdegree ((mul_le_mul_of_nonneg_right (le_max_left ..) hU).trans hUnary)
  obtain ⟨CE, hCE, hEndpoint⟩ := hEndpoint κ hκ
    (hcap.trans ((min_le_right ..).trans (min_le_left ..))) hb h₁.le hΓ hM hdegree
  let lam := c₁ / cΓ
  let L := 6 * b ^ 2 + 5 * b ^ 4
  have hL : 0 ≤ L := by unfold L; positivity
  let Cb := 8 * lam * (B + L)
  have hCb : 0 < Cb := by unfold Cb lam; positivity [zero_lt_one.trans_le hB]
  have hLam : lam ≤ Cb := by
    have hBL := hB.trans (le_add_of_nonneg_right hL)
    have hn : 0 ≤ lam := (div_pos h₁ hΓ).le
    have h := mul_le_mul_of_nonneg_left hBL hn
    unfold Cb
    nlinarith only [h, hn]
  let ε := min εP (min (1 / (96 * (Cz + 1))) (min (1 / Cb) (gap / (4 * TT * Cb))))
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1 := (min_le_left ..).trans hεP₁
  refine ⟨B, ε, hB, hε, hε₁, ?_⟩
  let C := max CP CE
  let Ctag := max (max CPtag C) (2 * TT * Cb * C / gap)
  have hC : 0 < C := hCP.trans_le (le_max_left ..)
  have hCtag : 0 < Ctag := hCPtag.trans_le ((le_max_left ..).trans (le_max_left ..))
  refine ⟨C, Ctag, hC, hCtag, ?_⟩
  intro A D hJet
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart A) (j + 1)
  intro P Q J F tags κWide τ bWide ρ Cend Cs δ q η aIn a
    hτ hWide hRate hbb hδ hδε hq hP hQ hPQ hPT hQT keep Mass
  have hδ₁ := hδε.trans hε₁
  have hδP := hδε.trans (min_le_left .. : ε ≤ εP)
  obtain ⟨hSide, hShell⟩ := hPrimitive A hJet P Q J F tags hτ hWide hRate hbb hδ hδP hq hP hQ hPQ hPT hQT
  let old := P.toPrimitive
  let new := old.replaceBefore Q.toPrimitive 0
  have hOld : old.replaceBefore old 0 = old := by
    cases old with
    | mk E g z =>
      cases E
      simp only [Item5PrimitivePrefix.replaceBefore, Nat.not_lt_zero, ite_false]
  have hLeft (n : ℕ) (hn : n ≤ J + 1) (tag : Bool) :
      Mass (old.addressRemainder n) n tag ≤ ENNReal.ofReal (B * (if tag then q else δ)) := by
    have hh := (hPrimitive A hJet P P J F tags hτ hWide hRate hbb hδ hδP hq hP hP
      (self_differenceBudget P κWide bWide ρ c₁ cΓ M η J)
      hPT hPT).1 0 n hn tag
    change Mass ((old.replaceBefore old 0).addressRemainder n) n tag ≤ _ at hh
    rwa [hOld] at hh
  refine ⟨hLeft, hSide, ?_⟩
  have hCtagC : C ≤ Ctag := (le_max_right ..).trans (le_max_left ..)
  have hCtagP : CPtag ≤ Ctag := (le_max_left ..).trans (le_max_left ..)
  have hbase := hPQ.1
  have hδz : Cz * δ ≤ 1 / 96 := by
    have h := hδε.trans ((min_le_right ..).trans (min_le_left ..) :
      ε ≤ 1 / (96 * (Cz + 1)))
    have hh := (le_div_iff₀ (by positivity : 0 < 96 * (Cz + 1))).mp h
    nlinarith only [hh, hδ]
  have hsmall : Cz * δ ^ 2 ≤ 1 / 96 := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hδz hδ).trans
      ((mul_le_mul_of_nonneg_left hδ₁ (by norm_num)).trans_eq (mul_one _))
  have hzδ : Cz * δ ^ 2 ≤ δ := by
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hδz.trans (by norm_num : (1 / 96 : ℝ) ≤ 1)) hδ).trans_eq
      (one_mul _)
  have hCbδ : Cb * δ ≤ 1 := by
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) :
      ε ≤ 1 / Cb)
    exact (mul_comm δ Cb) ▸ (le_div_iff₀ hCb).mp h
  have hLamδ : lam * δ ≤ 1 := (mul_le_mul_of_nonneg_right hLam hδ).trans hCbδ
  have hdiag : TT * (U + Cb * δ) ≤ gap / 2 := by
    have hu := (mul_le_mul_of_nonneg_right (le_max_right TP TT) hU).trans hUnary
    have h := hδε.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)) :
      ε ≤ gap / (4 * TT * Cb))
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * TT * Cb)).mp h
    rw [mul_add]
    nlinarith only [hu, hb, hgap.le]
  have hcoupled : TT * ((U + Cb * δ) * Ctag + Cb * C) ≤ gap * Ctag := by
    have hu := mul_le_mul_of_nonneg_right hdiag hCtag.le
    have hb := (div_le_iff₀ hgap).mp
      (show 2 * TT * Cb * C / gap ≤ Ctag from le_max_right ..)
    linarith only [show TT * ((U + Cb * δ) * Ctag + Cb * C) =
        (TT * (U + Cb * δ)) * Ctag + TT * Cb * C by ring, hu, hb]
  have hEndpointMemory : ∀ j ≤ J,
      Mass (P.toPrimitive.addressRemainderChange (P.toPrimitive.replaceBefore Q.toPrimitive 0)
        (j + 1)) (j + 1) false ≤ ENNReal.ofReal (C * aIn * memory (3 / 4) j 0) ∧
      Mass (P.toPrimitive.addressRemainderChange (P.toPrimitive.replaceBefore Q.toPrimitive 0)
        (j + 1)) (j + 1) true ≤ ENNReal.ofReal (Ctag * q * aIn * memory (3 / 4) j 0) := by
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    intro j
    induction j with
    | zero =>
      intro _
      have hseed := hEndpoint A P Q J F tags hτ hWide hRate hbb hδ hδ₁ hLamδ hq
        (hValid 0) hP hQ hPQ hPT hQT
      have hCe : CE ≤ C := le_max_right ..
      have hCet : CE ≤ Ctag := hCe.trans hCtagC
      refine ⟨(hseed false).trans ?_, (hseed true).trans ?_⟩
      · simpa [memory] using ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCe hbase)
      · simpa [memory] using ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCet hq) hbase)
    | succ j ih =>
      intro hj
      obtain ⟨ih₀, ih₁⟩ := ih (Nat.le_of_succ_le hj)
      let mem := memory (3 / 4) j 0
      let E := C * aIn * mem
      let ET := Ctag * q * aIn * mem
      have hm : 0 ≤ mem := by unfold mem memory; positivity
      have hE : 0 ≤ E := by unfold E; positivity
      have hET : 0 ≤ ET := by unfold ET; positivity
      have hj' := hj.trans (Nat.le_succ J)
      have hBirth (k : ℕ) (h : (none : Option ℕ) = some k) : k < j + 1 := by cases h
      let N (A : Item5RemainderSlot → Item5AddressFamily)
          (keep : List (Option ℕ) → Prop) :=
        let s := infraredScale D.shell (j + 1)
        Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
      have hp₀ : N (old.addressRemainderChange new (j + 1)) all ≤ ENNReal.ofReal E := by
        simpa only [Mass, keep, Bool.false_eq_true, false_implies] using ih₀
      have hp₁ : N (old.addressRemainderChange new (j + 1)) tagged ≤ ENNReal.ofReal ET := by
        simpa only [Mass, keep, true_implies] using ih₁
      obtain ⟨hu, hb', hut, hbt⟩ := P.ordinaryWickMarkMass_inherited_le_of_admissible Q hP hQ
        tags hPT hκ.le hτ hRate hb h₁ hΓ hδ hδ₁ hq (zero_le_one.trans hB) hE hET hsmall hzδ hdegree
        F (j + 1) (Nat.succ_pos j) hj none hBirth hCbδ
        ⟨by simpa only [Option.elim, old, Mass, keep, Bool.false_eq_true, false_implies, ite_false]
            using hLeft _ hj' false,
          by simpa only [Option.elim, Mass, keep, Bool.false_eq_true, false_implies, ite_false]
            using hSide 0 _ hj' false⟩
        ⟨by simpa only [Option.elim, old, Mass, keep, true_implies, ite_true] using hLeft _ hj' true,
          by simpa only [Option.elim, Mass, keep, true_implies, ite_true] using hSide 0 _ hj' true⟩ hp₀ hp₁
      have hh : old.history (j + 1) = new.history (j + 1) :=
        (old.inheritedCursors_current Q.toPrimitive (j + 1) none hBirth).1
      have hz : ‖(new.history (j + 1)).2‖ ≤ 1 / 96 := by
        rw [← hh]
        exact (hP.2.2.2.2.2.2 (j + 1) hj).2.1.trans hsmall
      have wickBound (keep : List (Option ℕ) → Prop) {A L R : ℝ}
          (hL : 0 ≤ L) (hR : 0 ≤ R) (hLR : TT * (L + R) ≤ gap * A)
          (hu : old.ordinaryWickMarkMass new F (j + 1) true κ b τ keep ≤ ENNReal.ofReal L)
          (hb : old.ordinaryWickMarkMass new F (j + 1) false κ b τ keep ≤ ENNReal.ofReal R) :
          ENNReal.ofReal TT *
            (old.ordinaryWickMarkMass new F (j + 1) true κ b τ keep +
              old.ordinaryWickMarkMass new F (j + 1) false κ b τ keep) ≤
            ENNReal.ofReal (gap * A) := by
        refine (mul_le_mul' le_rfl (add_le_add hu hb)).trans ?_
        rw [← ENNReal.ofReal_add hL hR, ← ENNReal.ofReal_mul hTT.le]
        exact ENNReal.ofReal_le_ofReal hLR
      have hW₀ := wickBound all (A := E) (L := U * E) (R := Cb * δ * E)
        (mul_nonneg hU hE) (by positivity)
        (by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hdiag.trans (by linarith only [hgap.le])) hE)
        hu hb'
      have hW₁ := wickBound tagged (A := ET) (L := U * ET) (R := Cb * δ * ET + Cb * q * E)
        (mul_nonneg hU hET) (by positivity)
        (by
          calc
            _ = (TT * ((U + Cb * δ) * Ctag + Cb * C)) * (q * aIn * mem) := by
              unfold E ET
              ring
            _ ≤ (gap * Ctag) * (q * aIn * mem) :=
              mul_le_mul_of_nonneg_right hcoupled (by positivity)
            _ = gap * ET := by unfold ET; ring)
        hut hbt
      have hStep := old.addressRemainderChange_ordinary_induction_of_wickMass new j F τ
      have h₀ := hStep all (hValid (j + 1)) κ b TT E hκ.le (zero_le_one.trans hb) hE hz hh
        (hTrim A b hb (j + 1) F.1) hp₀ hW₀
      have h₁ := hStep tagged (hValid (j + 1)) κ b TT ET hκ.le (zero_le_one.trans hb) hET hz hh
        (hTrim A b hb (j + 1) F.1) hp₁ hW₁
      have hmem : memory (3 / 4) (j + 1) 0 = decay * mem := by
        unfold decay mem memory
        rw [Nat.sub_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          Real.rpow_add (by norm_num), mul_comm]
      rw [hmem]
      refine ⟨?_, ?_⟩
      · simpa only [Mass, keep, Bool.false_eq_true, false_implies] using
          h₀.trans_eq (congrArg ENNReal.ofReal
            (show _ = C * aIn * (decay * mem) by unfold decay E; ring))
      · simpa only [Mass, keep, true_implies] using
          h₁.trans_eq (congrArg ENNReal.ofReal
            (show _ = Ctag * q * aIn * (decay * mem) by unfold decay ET; ring))
  intro birth j hbj hj tag
  cases birth with
  | none =>
    cases tag
    · exact (hEndpointMemory j hj).1
    · exact (hEndpointMemory j hj).2
  | some k =>
    refine (hShell k j hbj hj tag).trans (ENNReal.ofReal_le_ofReal ?_)
    have ha := (hPQ.2.2.2 k (hbj.trans hj)).1
    have hm : 0 ≤ memory (3 / 4) j k := by unfold memory; positivity
    have hcap : (if tag then CPtag * q else CP) ≤ (if tag then Ctag * q else C) := by
      cases tag
      · exact le_max_left ..
      · exact mul_le_mul_of_nonneg_right hCtagP hq
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap ha) hm

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
