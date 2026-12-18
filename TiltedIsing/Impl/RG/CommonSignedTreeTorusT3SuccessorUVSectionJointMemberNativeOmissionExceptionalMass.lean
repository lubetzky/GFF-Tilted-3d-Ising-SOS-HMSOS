-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionJointMemberNativeOmissionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeExceptionalBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionAllOrderChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalLength
import Mathlib.Tactic

/-! # Aggregate exceptional omission mass on the selected joint member -/

public section

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem uvSectionNativeOmission_exceptionalBudgetFiber_of_allOrdersProfile
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (η : ℝ) (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hProfile : ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i j.2) ≤
        ENNReal.ofReal (B n)) :
    ∀ n, ∃ budget : ℕ → ℝ,
      (∀ k, 0 ≤ budget k) ∧
      (∀ k (i : Fin (n+2)), (∑' h : UVNativeFieldHistory T k,
        (∏ l : Fin (k+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (h.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h) ≤
        ENNReal.ofReal (budget k)) ∧
      (∑' k, ENNReal.ofReal (budget k)) ≤
        ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) := by
  classical
  intro n
  let reserve (k : ℕ) (i : Fin (n+2)) : ℝ≥0∞ :=
    ∑' h : UVNativeFieldHistory T k,
      (∏ l : Fin (k+1), ENNReal.ofReal
        (Real.exp (η * vacuumTorusInputSize (h.val.1 l)))) *
        uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i h
  have hFiber (i : Fin (n+2)) : (∑' k, reserve k i) ≤ ENNReal.ofReal (B n) := by
    have hsum :
        (∑' j : Σ k : ℕ, UVNativeFieldHistory T k,
          (∏ l : Fin (j.1+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
            uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i j.2) =
          ∑' k, reserve k i := by
      rw [ENNReal.tsum_sigma']
    rw [← hsum]
    exact hProfile n i
  let budget (k : ℕ) : ℝ := (∑ i : Fin (n+2), reserve k i).toReal
  have hTotal (k : ℕ) :
      (∑ i : Fin (n+2), reserve k i) ≤ ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) := by
    calc
      _ ≤ ∑ i : Fin (n+2), ENNReal.ofReal (B n) :=
        Finset.sum_le_sum fun i _ => (ENNReal.le_tsum k).trans (hFiber i)
      _ = ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB n)]
        simp [Finset.sum_const, nsmul_eq_mul]
  have hbudgetNonneg (k : ℕ) : 0 ≤ budget k := ENNReal.toReal_nonneg
  have hbudgetFinite (k : ℕ) : ∑ i : Fin (n+2), reserve k i ≠ ⊤ := by
    exact (lt_of_le_of_lt (hTotal k) ENNReal.ofReal_lt_top).ne
  have hReserve (k : ℕ) (i : Fin (n+2)) : reserve k i ≤ ENNReal.ofReal (budget k) := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => reserve k i) (fun j _ => by simp) (Finset.mem_univ i)
    rw [← ENNReal.ofReal_toReal (hbudgetFinite k)] at hle
    exact hle
  have hsumBudget : (∑' k, ENNReal.ofReal (budget k)) ≤
      ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) := by
    calc
      _ = ∑' k, ∑ i : Fin (n+2), reserve k i := by
        apply tsum_congr
        intro k
        rw [ENNReal.ofReal_toReal (hbudgetFinite k)]
      _ = ∑ i : Fin (n+2), ∑' k, reserve k i := by
        calc
          _ = ∑' k, ∑' i : Fin (n+2), reserve k i := by simp
          _ = ∑' i : Fin (n+2), ∑' k, reserve k i := ENNReal.tsum_comm
          _ = _ := by simp
      _ ≤ ∑ i : Fin (n+2), ENNReal.ofReal (B n) :=
        Finset.sum_le_sum fun i _ => hFiber i
      _ = ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hB n)]
        simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨budget, hbudgetNonneg, hReserve, hsumBudget⟩

private theorem uvSectionJointMemberExceptionalWords_eq_exceptionalRow
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s₀ : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s₀ b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k n : ℕ)
    (i : Fin (n+2)) (z : Fin (n+2) → JetLeg × Q[d.T]) :
    uvSectionS8JointMemberNativeOmissionExceptionalWords d t (k+1) (n+2)
        (fun j => (z j).1) (fun j => (z j).2) =
      uvSectionNativeOmissionExceptionalRow F β d.ξ d.hT d.G d.frame
        (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius 0 k n
        (uvNativeFieldEndpointWindow d.T t.1)
        (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) i z := by
  classical
  let U := uvNativeFieldEndpointWindow d.T t.1
  let V := uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let row (h : UVNativeFieldHistory d.T k) :=
    uvNativeFieldHistoryRow F β d.ξ d.hT d.G d.frame (P.O d.i d.y)
      d.nativeIx (P.cut d.i) d.receivingRadius h (fun j => (z j).1) (fun j => (z j).2)
  have hnone (h : UVNativeFieldHistory d.T k) :
      uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin (n+2))) h = none ↔
        uvSectionFieldLength F d.hT 0 (Equiv.swap i 0) h = none := by
    exact (uvSectionFieldLength_eq_none_iff_exists_largeOwner F d.hT 0
      (Equiv.refl (Fin (n+2))) h).trans
      (uvSectionFieldLength_eq_none_iff_exists_largeOwner F d.hT 0
        (Equiv.swap i 0) h).symm
  unfold uvSectionS8JointMemberNativeOmissionExceptionalWords
  simp only [Nat.add_one_ne_zero, dite_false, ↓reduceDIte]
  change (if 2 ≤ n+2 then
      ∑ h : UVNativeFieldHistory d.T ((k+1)-1),
        if uvSectionNativeOmissionSelectedRow U V h ∧
            (if n+2 = physicalT3OuterEmittedDegree h.val then
              uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin (n+2))) h else none) = none
          then row h else 0 else 0) = _
  have hdegree : 2 ≤ n+2 := by omega
  simp only [hdegree, if_pos, Nat.add_one_sub_one]
  unfold uvSectionNativeOmissionExceptionalRow
  apply Finset.sum_congr rfl
  intro h _
  by_cases hd : n+2 = physicalT3OuterEmittedDegree h.val
  · simp [U, V, row, uvSectionNativeOmissionLength, uvSectionNativeOmissionHistoryRow,
      hd, hnone h]
  · have hleft : (if n+2 = physicalT3OuterEmittedDegree h.val then
        uvSectionFieldLength F d.hT 0 (Equiv.refl (Fin (n+2))) h else none) = none := by
      rw [if_neg hd]
    have hright : uvSectionNativeOmissionLength F d.hT 0 i h = none := by
      change (if n+2 = physicalT3OuterEmittedDegree h.val then
        uvSectionFieldLength F d.hT 0 (Equiv.swap i 0) h else none) = none
      rw [if_neg hd]
    rw [hleft, hright]
    rfl

/-- The unrestricted all-order size profile controls the S-8 mass of the actual exceptional
omission words, after restricting to the large-owner class and before native alternation. -/
theorem uvSectionS8JointMemberNativeOmissionExceptionalInput_of_absoluteProfile
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s₀ : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s₀ b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β)
    (κ ρ Hs η a : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hScaleOne : s₀.val / 2 ≤ 1)
    (hHs : 0 < Hs) (hShape : F.shapeConstant ≤ Hs)
    (hTShape : rgTorusShapeNorm d.T ≤ Hs) (hη : 0 < η) (ha : 0 ≤ a)
    (hκa : κ * Real.sqrt (48 * Hs ^ 2) ≤ a / 2)
    {sMax : ℝ} (hsMax : s₀.val / 2 ≤ sMax)
    (hscale : (a / 2) ^ 2 * sMax * Hs /
      (4 * ((η / 2) * F.cstar) ^ 2) ≤ (d.T.scale : ℝ))
    (hτ : ∀ w x, ‖d.G.flavorTwist
      (physicalNativeShellChart (movingNativeChart (P.O d.i d.y))) w x‖ = 1)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
    (hProfile : ∀ᶠ t : Window in 𝓕, ∀ n (i : Fin (n+2)),
      (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
        (∏ l : Fin (j.1+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT d.G d.frame
            (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2) ≤
        ENNReal.ofReal (B n))
    (C rate Cd cd : ℝ) (hC : 0 ≤ C)
    (hDelta : 0 ≤ coefficientRgMovingScale Cd cd β)
    (hSeries : (∑' n : ℕ, ENNReal.ofReal
      (ρ ^ (n+2) * (s₀.val / 2) ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
        Real.exp (-(η / 2) * (F.cstar * (d.T.scale : ℝ))) *
        (((n+2 : ℕ) : ℝ) * B n))) ≤
      ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β *
        Real.exp (-rate * Real.sqrt ((d.T.scale : ℝ) * (s₀.val / 2))))) :
    PhysicalT3UVSectionS8Mass Γ[d.T] κ ρ (s₀.val / 2) d.T.scale C rate
      (coefficientRgMovingScale Cd cd β)
      (fun t order j => uvFieldPinAlternating d.G
        (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
        (uvSectionS8JointMemberNativeOmissionExceptionalWords d t order) j) := by
  classical
  let chartScale : ℝ := s₀.val / 2
  have hScale : 0 < chartScale := div_pos s₀.property (by norm_num)
  refine physicalT3_uvSectionS8Mass_of_nestedAllOrderChartSum κ ρ chartScale d.T.scale C rate
    (coefficientRgMovingScale Cd cd β) hρ hScale hC hDelta
    (fun t order j => uvFieldPinAlternating d.G
      (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
      (uvSectionS8JointMemberNativeOmissionExceptionalWords d t order) j) ?_
  filter_upwards [hProfile] with t hProfile
  have hScaleEq : chartScale = s₀.val / 2 := rfl
  have hScaleOne' : chartScale ≤ 1 := hScaleOne
  let G := d.G
  let D := physicalNativeShellChart (movingNativeChart (P.O d.i d.y))
  let U := uvNativeFieldEndpointWindow d.T t.1
  let V := uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)
  let profile := fun n (i : Fin (n+2)) =>
    (∑' j : Σ k : ℕ, UVNativeFieldHistory d.T k,
      (∏ l : Fin (j.1+1), ENNReal.ofReal
        (Real.exp (η * vacuumTorusInputSize (j.2.val.1 l)))) *
        uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT G d.frame
          (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i j.2)
  let decay := Real.exp (-(η / 2) * (F.cstar * (d.T.scale : ℝ)))
  let profileBudgets := uvSectionNativeOmission_exceptionalBudgetFiber_of_allOrdersProfile
    F β d.ξ d.hT G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius
      η B hB hProfile
  let fiberBudget (n k : ℕ) : ℝ := (Classical.choose (profileBudgets n)) k
  have hFiberNonneg (n k : ℕ) : 0 ≤ fiberBudget n k :=
    (Classical.choose_spec (profileBudgets n)).1 k
  have hFiberReserve (n k : ℕ) (i : Fin (n+2)) :
      (∑' h : UVNativeFieldHistory d.T k,
        (∏ l : Fin (k+1), ENNReal.ofReal
          (Real.exp (η * vacuumTorusInputSize (h.val.1 l)))) *
          uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT G d.frame
            (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h) ≤
        ENNReal.ofReal (fiberBudget n k) :=
    (Classical.choose_spec (profileBudgets n)).2.1 k i
  have hFiberSum (n : ℕ) :
      (∑' k, ENNReal.ofReal (fiberBudget n k)) ≤
        ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) :=
    (Classical.choose_spec (profileBudgets n)).2.2
  let row (k n : ℕ) (i : Fin (n+2))
      (z : Fin (n+2) → JetLeg × Q[d.T]) :=
    uvSectionNativeOmissionExceptionalRow F β d.ξ d.hT G d.frame (P.O d.i d.y)
      d.nativeIx (P.cut d.i) d.receivingRadius 0 k n U V i z
  have hrowPin (k n : ℕ) (α : Fin (n+2) → JetLeg)
      (q : Fin (n+1) → Q[d.T]) :
      uvFieldPinAlternating G D
        (uvSectionS8JointMemberNativeOmissionExceptionalWords d t (k+1)) ⟨n, α, q⟩ =
        (∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
          row k n (σ.symm 0)
            ((fun j => (α j, (Fin.cons 0 q : Fin (n+2) → Q[d.T]) j)) ∘ σ)) /
          ∏ j : Fin (n+1), finiteVolumeBBFLegGauge Γ[d.T] (G.flavorTwist D)
            (α j.succ).1 (q j) := by
    rw [uvFieldPinAlternating_eq_signedSum_div_gauge]
    apply congrArg (fun z : ℂ => z /
      ∏ j : Fin (n+1), finiteVolumeBBFLegGauge Γ[d.T] (G.flavorTwist D)
        (α j.succ).1 (q j))
    apply Finset.sum_congr rfl
    intro σ _
    exact congrArg (fun z : ℂ => (σ.sign : ℂ) * z)
      (uvSectionJointMemberExceptionalWords_eq_exceptionalRow d t k n
        (σ.symm 0) (fun j => (α (σ j), (Fin.cons 0 q : Fin (n+2) → Q[d.T]) (σ j))))
  have hchart (k : ℕ) :
      (∑' n : ℕ, ENNReal.ofReal (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
        finiteVolumeJetChartWeight Γ[d.T] κ ρ chartScale ⟨n, α, q⟩ *
          ‖uvFieldPinAlternating G D
            (uvSectionS8JointMemberNativeOmissionExceptionalWords d t (k+1)) ⟨n, α, q⟩‖)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
          decay * fiberBudget n k) := by
    let Wrow := fun n i z => row k n i z
    let bud := fun n => decay * fiberBudget n k
    have hBudNonneg (n : ℕ) : 0 ≤ bud n :=
      mul_nonneg (Real.exp_nonneg _) (hFiberNonneg n k)
    have hBudgets (n : ℕ) (i : Fin (n+2)) :
        (∑ z : Fin (n+2) → JetLeg × Q[d.T], if (z i).2 = 0 then
          uvChartWordWeight Γ[d.T] κ chartScale z * ‖Wrow n i z‖ else 0) ≤ bud n := by
      let mass' : UVNativeFieldHistory d.T k → ℝ≥0∞ := fun h =>
        uvSectionNativeHistoryAbsolutePinnedMass F β d.ξ d.hT G d.frame
          (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius i h
      have hReserve : (∑' h : UVNativeFieldHistory d.T k,
          (∏ l : Fin (k+1), ENNReal.ofReal
            (Real.exp (η * vacuumTorusInputSize (h.val.1 l)))) * mass' h) ≤
          ENNReal.ofReal (fiberBudget n k) := by
        exact hFiberReserve n k i
      have hRow := uvSectionNativeOmission_exceptionalPinnedBudget_of_absoluteReserve
        F β d.ξ d.hT G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i) d.receivingRadius
        κ chartScale Hs η a hκ hScale hScaleOne'
        hHs hShape hTShape hη ha hκa hsMax hscale 0 U V i (fiberBudget n k)
        (hFiberNonneg n k) mass' (by intro h; rfl) hReserve
      simpa [Wrow, bud, row, mass', decay] using hRow
    have hChart := uvSectionExceptional_chartMass_tsum_le_of_pinnedBudgets
      G D hτ κ ρ chartScale hρ (by positivity) Wrow bud hBudgets
    have hRewrite : ∀ n α q,
        uvFieldPinAlternating G D
            (uvSectionS8JointMemberNativeOmissionExceptionalWords d t (k+1))
            ⟨n, α, q⟩ =
          (∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
            Wrow n (σ.symm 0)
              ((fun j => (α j, (Fin.cons 0 q : Fin (n+2) → Q[d.T]) j)) ∘ σ)) /
            ∏ j : Fin (n+1), finiteVolumeBBFLegGauge Γ[d.T] (G.flavorTwist D)
              (α j.succ).1 (q j) := by
      intro n α q
      exact hrowPin k n α q
    simpa only [Wrow, bud, hRewrite, mul_assoc] using hChart
  let orderTerm := fun order : ℕ =>
      ∑' n : ℕ, ENNReal.ofReal (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
        finiteVolumeJetChartWeight Γ[d.T] κ ρ chartScale ⟨n, α, q⟩ *
          ‖uvFieldPinAlternating G D
            (uvSectionS8JointMemberNativeOmissionExceptionalWords d t order)
            ⟨n, α, q⟩‖)
  have horderZero : orderTerm 0 = 0 := by
    have hword : uvSectionS8JointMemberNativeOmissionExceptionalWords d t 0 =
        (fun (_degree : ℕ) (_α : Fin _degree → JetLeg) (_q : Fin _degree → Q[d.T]) => 0) := by
      funext degree α q
      simp [uvSectionS8JointMemberNativeOmissionExceptionalWords]
    have hzero (n : ℕ) (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Q[d.T]) :
        uvFieldPinAlternating G D (fun _ _ _ => 0) ⟨n, α, q⟩ = 0 := by
      simp [uvFieldPinAlternating, physicalT3UVPinSiteCoefficient,
        physicalT3UVFieldAlternatingImageFibre]
    change (∑' n : ℕ, ENNReal.ofReal
      (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
        finiteVolumeJetChartWeight Γ[d.T] κ ρ chartScale ⟨n, α, q⟩ *
          ‖uvFieldPinAlternating G D
            (uvSectionS8JointMemberNativeOmissionExceptionalWords d t 0) ⟨n, α, q⟩‖)) = 0
    rw [hword]
    simp only [hzero, norm_zero, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero, tsum_zero]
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
  have hNested :
      (∑' order : ℕ, ∑' n : ℕ,
        ENNReal.ofReal (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
          finiteVolumeJetChartWeight Γ[d.T] κ ρ chartScale ⟨n, α, q⟩ *
            ‖uvFieldPinAlternating G D
              (uvSectionS8JointMemberNativeOmissionExceptionalWords d t order)
              ⟨n, α, q⟩‖)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
          decay * (((n+2 : ℕ) : ℝ) * B n)) := by
    rw [horderShift]
    change (∑' k : ℕ, ∑' n : ℕ,
        ENNReal.ofReal (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[d.T],
          finiteVolumeJetChartWeight Γ[d.T] κ ρ chartScale ⟨n, α, q⟩ *
            ‖uvFieldPinAlternating G D
              (uvSectionS8JointMemberNativeOmissionExceptionalWords d t (k+1))
              ⟨n, α, q⟩‖)) ≤ _
    calc
      _ ≤ ∑' k : ℕ, ∑' n : ℕ,
          ENNReal.ofReal (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
            decay * fiberBudget n k) := by
              apply ENNReal.tsum_le_tsum
              intro k
              exact hchart k
      _ = ∑' n : ℕ, ∑' k : ℕ,
          ENNReal.ofReal (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
            decay * fiberBudget n k) := ENNReal.tsum_comm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal
          (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay *
            (((n+2 : ℕ) : ℝ) * B n)) := by
              apply ENNReal.tsum_le_tsum
              intro n
              have hcoef : 0 ≤ ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay := by
                positivity
              have hsum := hFiberSum n
              have hmul : (∑' k : ℕ,
                  ENNReal.ofReal (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
                    decay * fiberBudget n k)) =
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
              have hreal :
                  ENNReal.ofReal (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
                    decay) * ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) =
                  ENNReal.ofReal (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) *
                    decay * (((n+2 : ℕ) : ℝ) * B n)) := by
                rw [← ENNReal.ofReal_mul hcoef]
              rw [← hreal]
              calc
                _ = (∑' k : ℕ, ENNReal.ofReal (fiberBudget n k)) *
                    ENNReal.ofReal (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay) :=
                      mul_comm _ _
                _ ≤ ENNReal.ofReal (((n+2 : ℕ) : ℝ) * B n) *
                    ENNReal.ofReal (ρ ^ (n+2) * chartScale ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * decay) :=
                      mul_le_mul_left hsum _
                _ = _ := mul_comm _ _
  exact hNested.trans (by simpa [chartScale, decay, mul_assoc] using hSeries)

end TiltedIsing.Impl.RG.Packet3

