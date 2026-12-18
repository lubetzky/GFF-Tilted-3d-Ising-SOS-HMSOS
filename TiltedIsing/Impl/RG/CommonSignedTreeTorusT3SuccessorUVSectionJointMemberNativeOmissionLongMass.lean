-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberNativeOmissionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionLongReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeExceptionalBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeBudgetInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionAllOrderChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortCarrier
import Mathlib.Tactic

/-! # Aggregate long omission mass on the selected joint member -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer
open scoped ENNReal
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "𝓕" => (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))

private theorem uvSectionNativeOmission_longBudgetFiber
    {n : ℕ} (reserve : ℕ → Fin (n+2) → ℝ≥0∞) (B : ℝ) (hB : 0 ≤ B)
    (hFiber : ∀ i, (∑' k, reserve k i) ≤ ENNReal.ofReal B) :
    ∃ budget : ℕ → ℝ,
      (∀ k, 0 ≤ budget k) ∧
      (∀ k i, reserve k i ≤ ENNReal.ofReal (budget k)) ∧
      (∑' k, ENNReal.ofReal (budget k)) ≤ ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B) := by
  classical
  let budget (k : ℕ) : ℝ := (∑ i : Fin (n+2), reserve k i).toReal
  have hTotal (k : ℕ) :
      (∑ i : Fin (n+2), reserve k i) ≤ ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B) := by
    calc
      _ ≤ ∑ i : Fin (n+2), ENNReal.ofReal B :=
        Finset.sum_le_sum fun i _ => (ENNReal.le_tsum k).trans (hFiber i)
      _ = ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB)]
        simp [Finset.sum_const, nsmul_eq_mul]
  have hfinite (k : ℕ) : (∑ i : Fin (n+2), reserve k i) ≠ ⊤ :=
    (lt_of_le_of_lt (hTotal k) ENNReal.ofReal_lt_top).ne
  have hone (k : ℕ) (i : Fin (n+2)) : reserve k i ≤ ENNReal.ofReal (budget k) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => reserve k i) (fun j _ => by simp) (Finset.mem_univ i)
    rw [← ENNReal.ofReal_toReal (hfinite k)] at hle
    exact hle
  have hsum : (∑' k, ENNReal.ofReal (budget k)) ≤
      ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B) := by
    calc
      _ = ∑' k, ∑ i : Fin (n+2), reserve k i := by
        apply tsum_congr
        intro k
        rw [ENNReal.ofReal_toReal (hfinite k)]
      _ = ∑ i : Fin (n+2), ∑' k, reserve k i := by
        calc
          _ = ∑' k : ℕ, ∑' i : Fin (n+2), reserve k i := by
            apply tsum_congr
            intro k
            exact (tsum_fintype (f := fun i : Fin (n+2) => reserve k i)).symm
          _ = ∑' i : Fin (n+2), ∑' k : ℕ, reserve k i :=
            ENNReal.tsum_comm (f := fun k i => reserve k i)
          _ = ∑ i : Fin (n+2), ∑' k : ℕ, reserve k i := by
            rw [tsum_fintype]
      _ ≤ ∑ i : Fin (n+2), ENNReal.ofReal B :=
        Finset.sum_le_sum fun i _ => hFiber i
      _ = ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB)]
        simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨budget, fun k => ENNReal.toReal_nonneg, hone, hsum⟩

private theorem uvSectionJointMemberLongWords_eq_longRow
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window)
    (hpatch : uvSectionBall d.T 0 ⊆ uvSectionS8WindowPatch t)
    (k n : ℕ) (i : Fin (n+2)) (z : Fin (n+2) → JetLeg × Q[d.T]) :
    uvSectionS8JointMemberNativeOmissionLongWords d t (k+1) (n+2)
        (fun j => (z j).1) (fun j => (z j).2) =
      uvSectionNativeOmissionLongRow F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius 0 k n
        (uvNativeFieldEndpointWindow d.T t.1)
        (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) i z := by
  classical
  let U := uvNativeFieldEndpointWindow d.T t.1
  let V := uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let selected (h : UVNativeFieldHistory d.T k) := uvSectionNativeOmissionSelectedRow U V h
  let longRefl (h : UVNativeFieldHistory d.T k) :=
    (if n+2 = physicalT3OuterEmittedDegree h.val then
      uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin (n+2))) h else none).any
        (fun L => decide (vacuumTreeSystole d.T / 4 ≤ L)) = true
  let longPin (h : UVNativeFieldHistory d.T k) :=
    (uvSectionNativeOmissionLength F d.hT 0 i h).any
      (fun L => decide (vacuumTreeSystole d.T / 4 ≤ L)) = true
  let row (h : UVNativeFieldHistory d.T k) :=
    uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y)
      d.nativeIx (P.cut d.i) d.receivingRadius h (fun j => (z j).1) (fun j => (z j).2)
  have hLongEq (h : UVNativeFieldHistory d.T k) (hs : selected h)
      (he : n+2 = physicalT3OuterEmittedDegree h.val) : longRefl h ↔ longPin h := by
    obtain ⟨_, v, hout⟩ := hs
    let lenRefl := uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin (n+2))) h
    let lenPin := uvSectionFieldLength F d.hT 0 (Equiv.swap i 0) h
    have hnone : lenRefl = none ↔ lenPin = none := by
      exact (uvSectionFieldLength_eq_none_iff_exists_largeOwner F d.hT 0
        (Equiv.refl (Fin (n+2))) h).trans
        (uvSectionFieldLength_eq_none_iff_exists_largeOwner F d.hT 0
          (Equiv.swap i 0) h).symm
    have hclassRefl := uvSectionOmittedHistory_long_or_exceptional F d.hT 0
      (uvSectionS8WindowPatch t) hpatch (Equiv.refl (Fin (n+2))) h he (by omega) v hout
    have hclassPin := uvSectionOmittedHistory_long_or_exceptional F d.hT 0
      (uvSectionS8WindowPatch t) hpatch (Equiv.swap i 0) h he (by omega) v hout
    by_cases hn : lenRefl = none
    · have hp : lenPin = none := hnone.mp hn
      simp [longRefl, longPin, lenRefl, lenPin, uvSectionNativeOmissionLength,
        he, hn, hp]
    · have hr : longRefl h := by
        rcases hclassRefl with hnil | hlong
        · exact (hn (Option.isNone_iff_eq_none.mp (by simpa [lenRefl] using hnil))).elim
        · simpa [longRefl, lenRefl, he] using hlong
      have hpne : lenPin ≠ none := by
        intro hp
        exact hn (hnone.mpr (by simpa [lenPin] using hp))
      have hp : longPin h := by
        rcases hclassPin with hnil | hlong
        · exact (hpne (Option.isNone_iff_eq_none.mp (by simpa [lenPin] using hnil))).elim
        · simpa [longPin, uvSectionNativeOmissionLength, lenPin, he] using hlong
      exact ⟨fun _ => hp, fun _ => hr⟩
  unfold uvSectionS8JointMemberNativeOmissionLongWords
  simp only [Nat.add_one_ne_zero, ↓reduceDIte]
  change (if 2 ≤ n+2 then
      ∑ h : UVNativeFieldHistory d.T ((k+1)-1),
        if selected h ∧ longRefl h then row h else 0 else 0) = _
  have hdegree : 2 ≤ n+2 := by omega
  simp only [hdegree, if_pos, Nat.add_one_sub_one]
  unfold uvSectionNativeOmissionLongRow
  apply Finset.sum_congr rfl
  intro h _
  by_cases hs : selected h
  · have heqLength : longRefl h ↔ longPin h := by
      by_cases he : n+2 = physicalT3OuterEmittedDegree h.val
      · exact hLongEq h hs he
      · simp only [longRefl, longPin, uvSectionNativeOmissionLength, if_neg he]
    have hs' : uvSectionNativeOmissionSelectedRow U V h := by
      simpa [selected, U, V] using hs
    simp only [selected, U, V, hs', true_and]
    change (if longRefl h then row h else 0) = (if longPin h then row h else 0)
    rw [if_congr heqLength] <;> simp
  · simp [U, V, selected, hs]

/- The selector contracts occur as inputs to the all-orders absolute-profile producer.  The proof
restricts that nonnegative profile to omitted long histories before native alternation. -/
theorem uvSectionS8JointMemberNativeOmissionLongInput_of_absoluteProfile
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {P : VacuumPacketOneMember W support s b}
    {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    (jd : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (d : UVSectionS8PhysicalDatum (F.D.slice β) P β)
    (hDatum : d = jd.toPhysicalDatum)
    (hCaps : UVSectionLongNativeChartCaps jd)
    {Nsite : ℕ} (ηsite Msite siteRate Bsite : ℝ)
    (hSite : UVSectionLongNativeSiteBudget jd ηsite Msite siteRate Bsite)
    (hSeed : UVSectionLongNativeSeedFloor Nsite Nseed)
    (κ ρ Hs a : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hScaleOne : s.val / 2 ≤ 1) (hHs : 0 < Hs)
    (hTShape : rgTorusShapeNorm d.T ≤ Hs) (ha : 0 ≤ a)
    (hκa : κ * Real.sqrt (48 * Hs ^ 2) ≤ a / 2)
    (hRlong : (d.T.scale : ℝ) / (24 * Hs) ≤ vacuumTreeSystole d.T / 4)
    (hτ : ∀ w x, ‖d.G.flavorTwist
      (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))) w x‖ = 1)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hProfile : d = jd.toPhysicalDatum → UVSectionLongNativeChartCaps jd →
      UVSectionLongNativeSiteBudget jd ηsite Msite siteRate Bsite →
      UVSectionLongNativeSeedFloor Nsite Nseed →
      ∀ᶠ t : Window in 𝓕, ∀ n (i : Fin (n+2)),
        (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
            d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2 *
              ENNReal.ofReal (Real.exp (a * Real.sqrt
                ((s.val / 2) * (uvSectionNativeOmissionLength
                  (F.D.slice β) d.hT 0 i j.2).getD 0)))) ≤ ENNReal.ofReal (B n))
    (C rate δ : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hSeries : (∑' n : ℕ, ENNReal.ofReal
      (ρ ^ (n+2) * (s.val / 2) ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
        Real.exp (-((a / 2) * Real.sqrt
          ((s.val / 2) * (vacuumTreeSystole d.T / 4)))) *
        (((n+2 : ℕ) : ℝ) * B n))) ≤
      ENNReal.ofReal (C * δ * Real.exp
        (-rate * Real.sqrt ((d.T.scale : ℝ) * (s.val / 2))))) :
    PhysicalT3UVSectionS8Mass (torusFirstStepModePeriodLattice d.T) κ ρ (s.val / 2)
      d.T.scale C rate δ (fun t order j => uvFieldPinAlternating d.G
        (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
        (uvSectionS8JointMemberNativeOmissionLongWords d t order) j) := by
  classical
  let chartScale : ℝ := s.val / 2
  let decay : ℝ := Real.exp (-((a / 2) * Real.sqrt
    (chartScale * (vacuumTreeSystole d.T / 4))))
  have hScale : 0 < chartScale := div_pos s.property (by norm_num)
  refine physicalT3_uvSectionS8Mass_of_nestedAllOrderChartSum κ ρ chartScale d.T.scale C rate δ
    hρ hScale hC hδ
    (fun t order j => uvFieldPinAlternating d.G
      (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
      (uvSectionS8JointMemberNativeOmissionLongWords d t order) j) ?_
  filter_upwards [hProfile hDatum hCaps hSite hSeed,
    uvSectionS8WindowPatch_eventually_contains_ball (T := d.T)] with t hProfile hpatch
  let U := uvNativeFieldEndpointWindow d.T t.1
  let V := uvSectionEndpoints (F.D.slice β) d.T 0 (uvSectionS8WindowPatch t)
  let reserve (n k : ℕ) (i : Fin (n+2)) : ℝ≥0∞ :=
    ∑' h : UVNativeFieldHistory d.T k,
      if uvSectionNativeOmissionSelectedRow U V h ∧
          (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i h).any
            (fun L => decide (vacuumTreeSystole d.T / 4 ≤ L)) = true then
        uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
          d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (chartScale * (uvSectionNativeOmissionLength
              (F.D.slice β) d.hT 0 i h).getD 0)))
      else 0
  have hFiber (n : ℕ) (i : Fin (n+2)) : (∑' k, reserve n k i) ≤
      ENNReal.ofReal (B n) := by
    have hsum : (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        if uvSectionNativeOmissionSelectedRow U V j.2 ∧
            (uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i j.2).any
              (fun L => decide (vacuumTreeSystole d.T / 4 ≤ L)) = true then
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
            d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2 *
          ENNReal.ofReal (Real.exp (a * Real.sqrt
            (chartScale * (uvSectionNativeOmissionLength
              (F.D.slice β) d.hT 0 i j.2).getD 0)))
        else 0) = ∑' k, reserve n k i := by
      rw [ENNReal.tsum_sigma']
    rw [← hsum]
    calc
      _ ≤ ∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
          uvSectionNativeHistoryAbsolutePinnedMass (F.D.slice β) β d.ξ d.hT d.G
            d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2 *
              ENNReal.ofReal (Real.exp (a * Real.sqrt
                (chartScale * (uvSectionNativeOmissionLength
                  (F.D.slice β) d.hT 0 i j.2).getD 0))) := by
        apply ENNReal.tsum_le_tsum
        intro j
        split_ifs <;> simp
      _ ≤ ENNReal.ofReal (B n) := hProfile n i
  let budgets (n : ℕ) := uvSectionNativeOmission_longBudgetFiber
    (fun k i => reserve n k i) (B n) (hB n) (hFiber n)
  let fiberBudget (n k : ℕ) : ℝ := (Classical.choose (budgets n)) k
  have hFiberNonneg (n k : ℕ) : 0 ≤ fiberBudget n k :=
    (Classical.choose_spec (budgets n)).1 k
  have hFiberReserve (n k : ℕ) (i : Fin (n+2)) : reserve n k i ≤
      ENNReal.ofReal (fiberBudget n k) :=
    (Classical.choose_spec (budgets n)).2.1 k i
  have hFiberSum (n : ℕ) : (∑' k, ENNReal.ofReal (fiberBudget n k)) ≤
      ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) :=
    (Classical.choose_spec (budgets n)).2.2
  let D := physicalNativeShellChart (movingNativeChart (P.O d.i d.y))
  let row (k n : ℕ) (i : Fin (n+2))
      (z : Fin (n+2) → JetLeg × Q[d.T]) :=
    uvSectionNativeOmissionLongRow (F.D.slice β) β d.ξ d.hT d.G d.frame
      (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius
      0 k n U V i z
  have hrowPin (k n : ℕ) (α : Fin (n+2) → JetLeg)
      (q : Fin (n+1) → Q[d.T]) :
      uvFieldPinAlternating d.G D
        (uvSectionS8JointMemberNativeOmissionLongWords d t (k+1)) ⟨n, α, q⟩ =
        (∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
          row k n (σ.symm 0)
            ((fun j => (α j, (Fin.cons 0 q : Fin (n+2) → Q[d.T]) j)) ∘ σ)) /
          ∏ j : Fin (n+1), finiteVolumeBBFLegGauge
            (torusFirstStepModePeriodLattice d.T) (d.G.flavorTwist D)
            (α j.succ).1 (q j) := by
    rw [uvFieldPinAlternating_eq_signedSum_div_gauge]
    apply congrArg (fun z : ℂ => z /
      ∏ j : Fin (n+1), finiteVolumeBBFLegGauge
        (torusFirstStepModePeriodLattice d.T) (d.G.flavorTwist D)
        (α j.succ).1 (q j))
    apply Finset.sum_congr rfl
    intro σ _
    exact congrArg (fun z : ℂ => (σ.sign : ℂ) * z)
      (uvSectionJointMemberLongWords_eq_longRow d t hpatch k n (σ.symm 0)
        (fun j => (α (σ j), (Fin.cons 0 q : Fin (n+2) → Q[d.T]) (σ j)))
        )
  have hchart (k : ℕ) :
      (∑' n : ℕ, ENNReal.ofReal
        (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
          finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice d.T) κ ρ chartScale
              ⟨n, α, q⟩ *
            ‖uvFieldPinAlternating d.G D
              (uvSectionS8JointMemberNativeOmissionLongWords d t (k+1)) ⟨n, α, q⟩‖)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
          decay * fiberBudget n k) := by
    let Wrow := fun n i z => row k n i z
    let bud := fun n => decay * fiberBudget n k
    have hBudgets (n : ℕ) (i : Fin (n+2)) :
        (∑ z : Fin (n+2) → JetLeg × Q[d.T], if (z i).2 = 0 then
          uvChartWordWeight (torusFirstStepModePeriodLattice d.T) κ chartScale z *
            ‖Wrow n i z‖ else 0) ≤ bud n := by
      let Len (h : UVNativeFieldHistory d.T k) :=
        uvSectionNativeOmissionLength (F.D.slice β) d.hT 0 i h
      have hLenNonneg (h : UVNativeFieldHistory d.T k) : 0 ≤ (Len h).getD 0 := by
        by_cases hd : n+2 = physicalT3OuterEmittedDegree h.val
        · unfold Len uvSectionNativeOmissionLength
          simp only [if_pos hd]
          cases hl : uvSectionFieldLength (F.D.slice β) d.hT 0
              (Equiv.swap i 0) h with
          | none => simp [hl]
          | some L =>
              have hL := uvSectionFieldLength_ge_one (F.D.slice β) d.hT 0
                (Equiv.swap i 0) h hl
              simp [hl]
              linarith
        · change 0 ≤ (if n+2 = physicalT3OuterEmittedDegree h.val then
            uvSectionFieldLength (F.D.slice β) d.hT 0 (Equiv.swap i 0) h else none).getD 0
          rw [if_neg hd]
          exact le_rfl
      have hRow := uvSectionNativeOmission_longPinnedBudget_of_absoluteReserve
        (F.D.slice β) β d.ξ d.hT d.G d.frame (P.O d.i d.y) d.nativeIx
        (P.cut d.i) d.receivingRadius κ chartScale Hs a hκ hScale
        hScaleOne hHs hTShape ha hκa hRlong 0 (k := k) (n := n) U V i (fiberBudget n k)
        (hFiberNonneg n k) hLenNonneg (hFiberReserve n k i)
      simpa [Wrow, bud, row, decay] using hRow
    have hMass :=
      uvSectionExceptional_chartMass_tsum_le_of_pinnedBudgets d.G D hτ κ ρ chartScale
        hρ (by positivity) (fun n i z => row k n i z)
        (fun n => decay * fiberBudget n k) hBudgets
    have hRewrite : ∀ n α q,
        uvFieldPinAlternating d.G D
            (uvSectionS8JointMemberNativeOmissionLongWords d t (k+1)) ⟨n, α, q⟩ =
          (∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
            Wrow n (σ.symm 0)
              ((fun j => (α j, (Fin.cons 0 q : Fin (n+2) → Q[d.T]) j)) ∘ σ)) /
            ∏ j : Fin (n+1), finiteVolumeBBFLegGauge
              (torusFirstStepModePeriodLattice d.T) (d.G.flavorTwist D)
              (α j.succ).1 (q j) := by
      intro n α q
      exact hrowPin k n α q
    simpa only [Wrow, bud, hRewrite, mul_assoc] using hMass
  let orderTerm := fun order : ℕ =>
      ∑' n : ℕ, ENNReal.ofReal
        (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
          finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice d.T) κ ρ chartScale
              ⟨n, α, q⟩ *
            ‖uvFieldPinAlternating d.G D
              (uvSectionS8JointMemberNativeOmissionLongWords d t order) ⟨n, α, q⟩‖)
  have horderZero : orderTerm 0 = 0 := by
    have hword : uvSectionS8JointMemberNativeOmissionLongWords d t 0 =
        (fun (_degree : ℕ) (_α : Fin _degree → JetLeg) (_q : Fin _degree → Q[d.T]) => 0) := by
      funext degree α q
      simp [uvSectionS8JointMemberNativeOmissionLongWords]
    have hzero (n : ℕ) (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Q[d.T]) :
        uvFieldPinAlternating d.G D (fun _ _ _ => 0) ⟨n, α, q⟩ = 0 := by
      simp [uvFieldPinAlternating, physicalT3UVPinSiteCoefficient,
        physicalT3UVFieldAlternatingImageFibre]
    change (∑' n : ℕ, ENNReal.ofReal
      (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
        finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice d.T) κ ρ chartScale
            ⟨n, α, q⟩ *
          ‖uvFieldPinAlternating d.G D
            (uvSectionS8JointMemberNativeOmissionLongWords d t 0) ⟨n, α, q⟩‖)) = 0
    rw [hword]
    simp only [hzero, norm_zero, mul_zero, Finset.sum_const_zero,
      ENNReal.ofReal_zero, tsum_zero]
  let positiveOrderEquiv : ℕ ≃ {m : ℕ // m ≠ 0} :=
    { toFun := fun k => ⟨k + 1, by omega⟩
      invFun := fun m => m.val - 1
      left_inv := by intro k; simp
      right_inv := by
        intro m
        apply Subtype.ext
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr m.property) }
  have horderShift : (∑' order : ℕ, orderTerm order) =
      ∑' k : ℕ, orderTerm (k+1) := by
    calc
      _ = orderTerm 0 + ∑' order : ℕ, if order = 0 then 0 else orderTerm order := by
        rw [ENNReal.tsum_eq_add_tsum_ite 0]
        apply congrArg (fun x : ℝ≥0∞ => orderTerm 0 + x)
        apply tsum_congr
        intro order
        by_cases h : order = 0 <;> simp [h, eq_comm]
      _ = ∑' order : ℕ, if order = 0 then 0 else orderTerm order := by simp [horderZero]
      _ = ∑' order : {m : ℕ // m ≠ 0}, orderTerm order.val := by
        calc
          _ = ∑' order : ℕ, Set.indicator {m : ℕ | m ≠ 0} orderTerm order := by
            apply tsum_congr
            intro order
            by_cases h : order = 0 <;> simp [Set.indicator, h]
          _ = _ := (tsum_subtype {m : ℕ | m ≠ 0} orderTerm).symm
      _ = ∑' k : ℕ, orderTerm (k+1) := by
        symm
        simpa [positiveOrderEquiv] using
          positiveOrderEquiv.tsum_eq (fun m : {m : ℕ // m ≠ 0} => orderTerm m.val)
  have hNested : (∑' order : ℕ, ∑' n : ℕ,
      ENNReal.ofReal
        (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
          finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice d.T) κ ρ chartScale
              ⟨n, α, q⟩ *
            ‖uvFieldPinAlternating d.G D
              (uvSectionS8JointMemberNativeOmissionLongWords d t order) ⟨n, α, q⟩‖)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
          decay * (((n+2 : ℕ) : ℝ) * B n)) := by
    rw [horderShift]
    change (∑' k : ℕ, ∑' n : ℕ,
        ENNReal.ofReal
          (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
            finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice d.T) κ ρ chartScale
                ⟨n, α, q⟩ *
              ‖uvFieldPinAlternating d.G D
                (uvSectionS8JointMemberNativeOmissionLongWords d t (k+1)) ⟨n, α, q⟩‖)) ≤ _
    calc
      _ ≤ ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal
          (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay * fiberBudget n k) := by
            apply ENNReal.tsum_le_tsum
            intro k
            exact hchart k
      _ = ∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal
          (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay * fiberBudget n k) :=
            ENNReal.tsum_comm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal
          (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay *
            (((n+2 : ℕ) : ℝ) * B n)) := by
            apply ENNReal.tsum_le_tsum
            intro n
            have hcoef : 0 ≤ ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay := by
              positivity
            have hmul : (∑' k : ℕ, ENNReal.ofReal
                (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay *
                  fiberBudget n k)) =
                ENNReal.ofReal (ρ ^ (n+2) * chartScale ^
                  (((n+2 : ℕ) : ℝ) / 2 - 2) * decay) *
                  (∑' k, ENNReal.ofReal (fiberBudget n k)) := by
              calc
                _ = ∑' k : ℕ, ENNReal.ofReal
                    (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay) *
                    ENNReal.ofReal (fiberBudget n k) := by
                      apply tsum_congr
                      intro k
                      rw [← ENNReal.ofReal_mul hcoef]
                _ = _ := ENNReal.tsum_mul_left
            rw [hmul]
            have hreal : ENNReal.ofReal
                (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay) *
                ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) =
                ENNReal.ofReal (ρ ^ (n+2) * chartScale ^
                  (((n+2 : ℕ) : ℝ) / 2 - 2) * decay * (((n+2 : ℕ) : ℝ) * B n)) := by
              rw [← ENNReal.ofReal_mul hcoef]
            rw [← hreal]
            calc
              _ = (∑' k : ℕ, ENNReal.ofReal (fiberBudget n k)) *
                  ENNReal.ofReal (ρ ^ (n+2) * chartScale ^
                    (((n+2 : ℕ) : ℝ) / 2 - 2) * decay) := mul_comm _ _
              _ ≤ ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) *
                  ENNReal.ofReal (ρ ^ (n+2) * chartScale ^
                    (((n+2 : ℕ) : ℝ) / 2 - 2) * decay) :=
                    mul_le_mul_left (hFiberSum n) _
              _ = _ := mul_comm _ _
  exact hNested.trans (by simpa [chartScale, decay, mul_assoc] using hSeries)

end TiltedIsing.Impl.RG.Packet3

