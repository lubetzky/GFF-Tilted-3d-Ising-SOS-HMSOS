-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBParentChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild

import all TiltedIsing.Impl.RG.RouteBTail
import all TiltedIsing.Impl.RG.RouteBAllocatedTests
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
import Mathlib.Tactic

/-! # The joined cover in the tested restart norm

The joined cover follows the actual retained field and source positions
of the Item 5 children. The stronger spanning-tree mass supplies the
entry bound at the observation shell.
-/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Fully tested even positive-field mass with the spatial cover used by
the Item 5 parent and child factors. Each test stays on its absolute
source edge throughout the sum. -/
@[expose] noncomputable def packet9TestedPositiveCoverMass {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) : ENNReal :=
  ∑' q : ℕ, ∑' e : Fin m → CoefficientRgEdge,
    ∑' l : Fin (2 * (q + 1)) → JetLeg, ∑' x : Fin (2 * (q + 1)) → Pt,
    ENNReal.ofReal (‖U (List.ofFn e) (2 * (q + 1)) l x‖ *
      (b ^ (2 * (q + 1)) / (2 * (q + 1)).factorial) *
      s ^ (((2 * (q + 1) : ℕ) : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
      ∏ i, ‖A i (e i)‖)

/-- The observation-shell mass in the stronger minimum-tree norm also
bounds the mass in the cover used for the subsequent Wick steps. -/
theorem packet9TestedPositiveCoverMass_le {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    packet9TestedPositiveCoverMass U A κ b s ≤ packet9TestedPositiveFieldMass U A κ b s := by
  unfold packet9TestedPositiveCoverMass packet9TestedPositiveFieldMass
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
  apply ENNReal.ofReal_le_ofReal
  have hcover := wickSpatialLength_sites_le_endpointLength (by omega) s hs
    (Fin.append x (anchor ∘ e))
  gcongr

/-- The normalized carry is contractive in the same cover norm that
is used for a merger. The cover decreases when the scale is halved. -/
theorem packet9TestedPositiveCoverMass_normalizedCarry_le {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ)
    {κ b s ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (hEll : 0 < ell) (hEll' : ell ≤ 1 / 192)
    {z : ℂ} (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell))) :
    packet9TestedPositiveCoverMass (fun e => sourceRGRawNormalize (1 + z) (U e)) A κ b (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) * packet9TestedPositiveCoverMass U A κ b s := by
  unfold packet9TestedPositiveCoverMass
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity), sourceRGRawNormalize, norm_mul]
  apply ENNReal.ofReal_le_ofReal
  let n := 2 * (q + 1)
  let X := Fin.append x (anchor ∘ e)
  let p := ‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) * ∏ i, ‖A i (e i)‖
  let w t := Real.exp (κ * wickSpatialLength (wickSpatialSites t X))
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hn : 2 ≤ n := by dsimp [n]; omega
  have he : Even n := ⟨q + 1, by dsimp [n]; omega⟩
  have hscale : ‖(1 + z)⁻¹ ^ (n / 2)‖ * (s / 2) ^ ((n : ℝ) / 2) *
      (s / 2) ^ jetWordOrder l ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      packet9TestedPositiveFieldMass_carryWeight hn he l X (κ := 0) le_rfl hs hEll hEll' hz
  have hw : w (s / 2) ≤ w s := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs X) hκ)
  calc
    _ = p * ((‖(1 + z)⁻¹ ^ (n / 2)‖ * (s / 2) ^ ((n : ℝ) / 2) *
        (s / 2) ^ jetWordOrder l) * w (s / 2)) := by
      dsimp [p, X, n, w]
      ring
    _ ≤ p * (((2 : ℝ) ^ (-(3 / 4 : ℝ)) * s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l) * w s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hscale hw (Real.exp_nonneg _) (by positivity)) hp
    _ = _ := by dsimp [p, X, n, w]; ring

/-- The tested mass at one complete field label, retaining the weights
of the fully tested joined cover norm. -/
@[expose] noncomputable def packet9TestedCoverLabelMass {m n : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ)
    (l : Fin n → JetLeg) : ENNReal :=
  ∑' e : Fin m → CoefficientRgEdge, ∑' x : Fin n → Pt,
    ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
      ∏ j, ‖A j (e j)‖)

/-- In the canonical colour count, degree index `n` denotes `n + 2`
fields. Take the even sectors used in the tested positive-field norm. -/
theorem packet9_tsum_testedCoverLabelMass {m : ℕ}
    (U : SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ) :
    (∑' n : ℕ, ∑ l : Fin (n + 2) → JetLeg,
      if Even n then packet9TestedCoverLabelMass U A κ b s l else 0) =
      packet9TestedPositiveCoverMass U A κ b s := by
  let f (n : ℕ) := ∑ l : Fin (n + 2) → JetLeg,
    if Even n then packet9TestedCoverLabelMass U A κ b s l else 0
  have hf (q : ℕ) : (∑ l : Fin (2 * q + 2) → JetLeg,
      packet9TestedCoverLabelMass U A κ b s l) = f (2 * q) := by
    have he : Even (2 * q) := ⟨q, two_mul q⟩
    simp [f, he]
  unfold packet9TestedPositiveCoverMass
  change (∑' n, f n) = _
  rw [show (∑' n, f n) = ∑' q : ℕ, f (2 * q) from ?_]
  · apply tsum_congr
    intro q
    rw [← hf]
    simp only [Nat.mul_succ, packet9TestedCoverLabelMass]
    rw [← tsum_fintype (L := .unconditional _)]
    exact ENNReal.tsum_comm
  · apply tsum_eq_tsum_of_ne_zero_bij (fun q : Function.support (fun q : ℕ => f (2 * q)) => 2 * q.val)
    · intro a b h
      apply Subtype.ext
      change 2 * a.val = 2 * b.val at h
      omega
    · intro n hn
      have hEven : Even n := by
        by_contra! he
        exact hn (by simp [f, he])
      obtain ⟨q, hq⟩ := hEven
      have hnq : 2 * q = n := by omega
      exact ⟨⟨q, by simpa only [Function.mem_support, hnq] using hn⟩, hnq⟩
    · intro q
      rfl

/-- For the actual pivot and relative request of a Wick child, a
complete colour mask can be imposed before summing the restored
positions. The profile tests and the mask are both transported by the
same reindexing. -/
theorem packet9_allocatedChild_testedCoverLabelMass
    {r N m o n : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (i : Fin r) (ho : (item5AllocationSlots owner i).length = o)
    (hn : (a.words i).length = n)
    (U : SourceWord → Raw) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (κ b s : ℝ) (mask : (Fin n → JetLeg) → Prop) :
    let slots := (finCongr ho.symm).trans (item5AllocationSlotsEquiv owner i)
    let deg := finCongr hn.symm
    (∑' (x : Pt) (z : Item5ChildAllocation (L := JetLeg) a pivot owner i),
      let E := fun j => item5TranslateSource x (z.2 (slots j))
      let l := fun j => (z.1.val (deg j)).1
      let p := fun j => (z.1.val (deg j)).2 + x
      if mask l then
        ENNReal.ofReal (‖U (List.ofFn E) n l p‖ * (b ^ n / n.factorial) *
          s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p (anchor ∘ E)))) *
          ∏ j, ‖A (slots j).val (E j)‖)
      else 0) =
      ∑ l, if mask l then packet9TestedCoverLabelMass U (fun j => A (slots j).val) κ b s l else 0 := by
  intro slots deg
  let f (l : Fin n → JetLeg) (e : Fin o → CoefficientRgEdge) (p : Fin n → Pt) :=
    if mask l then ENNReal.ofReal (‖U (List.ofFn e) n l p‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p (anchor ∘ e)))) *
      ∏ j, ‖A (slots j).val (e j)‖) else 0
  let E := absoluteChildEquiv a pivot owner i ho hn
  calc
    _ = ∑' (e : Fin o → CoefficientRgEdge) (l : Fin n → JetLeg) (p : Fin n → Pt), f l e p := by
      simp only [← ENNReal.tsum_prod]
      exact E.tsum_eq (fun v => f v.2.1 v.1 v.2.2)
    _ = ∑' (l : Fin n → JetLeg) (e : Fin o → CoefficientRgEdge) (p : Fin n → Pt), f l e p :=
      ENNReal.tsum_comm
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : mask l <;> simp [f, h, packet9TestedCoverLabelMass]

/-- The absolute coefficient of a finite predecessor cutoff, in the raw
source carrier used by the tested cover norm. -/
@[expose] noncomputable def packet9RemainderCutoffKernel
    (D : KernelChart) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (B : Item5RemainderSlot → Item5AddressFamily) : SourceWord → Raw :=
  fun e n l x =>
    (((B ⟨e, n, l, x⟩).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)).toReal : ℂ)

/-- Every individual cutoff coefficient is finite. Its complex read
recovers the absolute mass exactly after taking the extended norm. -/
theorem packet9RemainderCutoffKernel_enorm
    (D : KernelChart) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (B : Item5RemainderSlot → Item5AddressFamily) (S : Item5RemainderSlot) :
    ‖packet9RemainderCutoffKernel D F τ keep B S.word S.degree S.legs S.positions‖ₑ =
      (B S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  let M := (B S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
  have hM : M ≠ ⊤ := by
    unfold M Item5AddressFamily.cutoffMass
    apply ENNReal.sum_ne_top.mpr
    intro i _
    apply ENNReal.mul_ne_top enorm_ne_top
    unfold Item5AddressFamily.allSegmentsWeight
    split <;> simp
  change ‖(M.toReal : ℂ)‖ₑ = M
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hM]

/-- The engineering weight on an actual child request separates into
its tested positive-field weight and its source-order scale price. -/
theorem packet9_childRequestWeight_mul_cutoffMass
    (D : KernelChart) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (B : Item5RemainderSlot → Item5AddressFamily) (S : Item5RemainderSlot)
    {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    let U := packet9RemainderCutoffKernel D F τ keep B
    Item5VacuumRootedLabel.childRequestWeight S b s *
      (B S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) =
      ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2)) *
        ENNReal.ofReal (‖U S.word S.degree S.legs S.positions‖ *
          (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs) := by
  intro U
  unfold Item5VacuumRootedLabel.childRequestWeight
  rw [← packet9RemainderCutoffKernel_enorm D F τ keep B S, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  have hdim : -engineeringDimension S.degree S.word.length =
      ((S.degree : ℝ) / 2) + ((S.word.length : ℝ) - 2) := by
    unfold engineeringDimension
    ring
  rw [hdim, Real.rpow_add hs]
  ring

/-- The marked child of an inherited scalar history uses the real
absolute cutoff coefficient of its own restored request. The mask,
ratio, and source-order scale power are separate factors of the
tested coefficient. -/
theorem packet9_vacuumInheritedChild_eq_testedCoverCoefficient
    {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hH : Y.history j = X.history j) (hΓ : Y.source j = X.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x k
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s S.endpointPositions)))
    let U := packet9RemainderCutoffKernel D F τ keep (X.addressRemainderChange Y j)
    Item5VacuumRootedLabel.childRequestWeight S b s *
      Item5VacuumRootedLabel.childMass X Y j d u v F κ τ k keep =
      if c k = .regular ∧ d.mask k S.legs then
        (ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2)) *
          ENNReal.ofReal (‖U S.word S.degree S.legs S.positions‖ *
            (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs)) *
          W * ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
      else 0 := by
  intro v S s H W U
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hchild : Item5VacuumRootedLabel.childMass X Y j d u v F κ τ k keep =
      W * (if c k = .regular ∧ d.mask k S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          (X.addressRemainderChange Y j S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
        else 0) :=
    Item5VacuumRootedLabel.childMass_inheritedSelected_eq_of_current
      X Y j d owner h c k z x hH hΓ u F κ τ keep
  rw [hchild]
  by_cases hsel : c k = .regular ∧ d.mask k S.legs
  · simp only [ite_eq_left hsel]
    let M := (X.addressRemainderChange Y j S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
    let Z := ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
    change Item5VacuumRootedLabel.childRequestWeight S b s * (W * (Z * M)) = _
    rw [show Item5VacuumRootedLabel.childRequestWeight S b s * (W * (Z * M)) =
      (Item5VacuumRootedLabel.childRequestWeight S b s * M) * W * Z by ac_rfl]
    rw [packet9_childRequestWeight_mul_cutoffMass D F τ keep _ S hb hs]
  · simp only [ite_eq_right hsel, mul_zero]

end TiltedIsing.Impl.RG.Weak51
end
