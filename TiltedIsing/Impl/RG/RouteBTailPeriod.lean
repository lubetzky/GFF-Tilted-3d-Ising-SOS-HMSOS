-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRestartSide
public import TiltedIsing.Impl.RG.RouteBWeightedScalarCutoff

import TiltedIsing.Impl.RG.RouteBVacuumLineBirthSum
import TiltedIsing.Impl.RG.RouteBVacuumCofactorParent
import TiltedIsing.Impl.RG.RouteBTestedCarryUnits
import TiltedIsing.Impl.RG.RouteBMergerScale
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceScaleGap
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass
import Mathlib.Tactic

/-! # The fourth period bound from a source-subword recurrence -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The signed reads on the common chart at the profiles of the fourth
period bound. Both series use the same source rescaling and ordered slots. -/
structure Packet9RouteBTailReadout {m : ℕ} (D : AdaptedInfraredCutoffData)
    (u : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (Jp : Fin (m + 1) → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (X : ℕ → ℂ) where
  chart : KernelChart
  sampler_eq : chart.sampler = jetF54SamplingKernel D
  shell_eq : chart.shell = D.shell
  physical : Item5PrescribedExpansion chart
  reference : Item5PrescribedExpansion chart
  lam : ℝ
  lam_pos : 0 < lam
  marks : ∀ j, reference.MarkedHasSum physical (m + 1) j
  read : ∀ j,
    let F := fun (Z : Item5PrescribedExpansion chart) (e : Fin (m + 1) → CoefficientRgEdge) =>
      ((m + 1).factorial : ℂ) * (((lam ^ (m + 1))⁻¹ : ℝ) : ℂ) *
        Z.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)
    HasSum (F physical) (X j) ∧ HasSum (F reference) (packet9PlaneShell D u Jp j)
  limits : Packet9PlaneShellLimits D u Jp

/-- The incoming tested mass at shell `j`. The unmarked cases select
the reference or a hybrid prefix. The marked case sums the chronological
addresses of the same positive-field remainder at the common cutoff. -/
@[expose] noncomputable def packet9RouteBTailIncomingMass {G : KernelChart} {q : ℕ}
    (Y P : Item5PrescribedExpansion G) (A : Fin (q + 1) → CoefficientRgEdge → ℂ)
    (F : Item5Cutoff) (κ b τ : ℝ) (j : ℕ) (switch : Option ℕ) : ENNReal :=
  let reference := P.toPrimitive
  let physical := Y.toPrimitive
  let U : Item5RemainderSlot → Item5AddressFamily :=
    match switch with
    | some 0 => reference.addressRemainder j
    | some (p + 1) => (reference.replaceBefore physical (min p j)).addressRemainder j
    | none =>
      match j with
      | 0 => reference.addressRemainderChange (reference.replaceBefore physical 0) 0
      | t + 1 => fun v => match v.word with
        | [] => .single 0
        | e :: es => Item5Observation.addressChronological reference physical t
          (.remainder (e, es) v.degree v.legs v.positions)
  packet9TestedPositiveCoverMass
    (packet9RemainderCutoffKernel G F τ (fun _ => True) U) A κ b (infraredScale G.shell j)

/-- The marked incoming budget is the sum of the tested cutoff masses
at each actual chronological switch. The test, scale and segment charge
are identical across the summands. -/
theorem packet9RouteBTailIncomingMass_marked_eq_sum
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    {κ b τ : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    let old := P.toPrimitive
    let new := Y.toPrimitive
    let R : Option (Fin (j + 1)) → ℕ → Item5RemainderSlot → Item5AddressFamily
      | none => old.addressRemainderChange (old.replaceBefore new 0)
      | some t => (old.replaceBefore new t.val).addressRemainderChange
          (old.replaceBefore new (t.val + 1))
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none =
      ∑ t, packet9TestedPositiveCoverMass
        (packet9RemainderCutoffKernel G F τ (fun _ => True) (R t (j + 1)))
        A κ b (infraredScale G.shell (j + 1)) := by
  classical
  intro old new R
  let s := infraredScale G.shell (j + 1)
  let W := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
  let U (v : Item5RemainderSlot) := match v.word with
    | [] => Item5AddressFamily.single 0
    | e :: es => Item5Observation.addressChronological old new j
        (.remainder (e, es) v.degree v.legs v.positions)
  change packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) U)
    A κ b s = _
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  unfold packet9TestedPositiveCoverMass
  simp_rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun n => tsum_congr fun e => tsum_congr fun l => tsum_congr fun x => ?_
  let v : Item5RemainderSlot := ⟨List.ofFn e, 2 * (n + 1), l, x⟩
  let p := (b ^ v.degree / v.degree.factorial) * s ^ ((v.degree : ℝ) / 2) *
    s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
    ∏ i, ‖A i (e i)‖
  have hp : 0 ≤ p := by unfold p; positivity
  have hrow (B : Item5RemainderSlot → Item5AddressFamily) :
      ENNReal.ofReal (‖packet9RemainderCutoffKernel G F τ (fun _ => True) B v.word v.degree l x‖ * p) =
        (B v).cutoffMass F W * ENNReal.ofReal p := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    exact congrArg (· * ENNReal.ofReal p) (packet9RemainderCutoffKernel_enorm G F τ (fun _ => True) B v)
  have heq : (U v).cutoffMass F W = ∑ t, (R t (j + 1) v).cutoffMass F W := by
    have he : v.word = e 0 :: List.ofFn (e ∘ Fin.succ) := by
      dsimp only [v]
      rw [List.ofFn_succ, Function.comp_def]
    unfold U
    rw [he]
    unfold Item5Observation.addressChronological
    rw [Item5AddressFamily.cutoffMass_bind]
    exact Finset.sum_congr rfl fun t _ => by
      cases t <;> simp only [Item5Observation.address, R, v, List.ofFn_succ, Function.comp_def]
  calc
    _ = ENNReal.ofReal (‖packet9RemainderCutoffKernel G F τ (fun _ => True) U v.word v.degree l x‖ * p) := by
      simp only [v, p, mul_assoc]
    _ = ∑ t, ENNReal.ofReal (‖packet9RemainderCutoffKernel G F τ (fun _ => True)
        (R t (j + 1)) v.word v.degree l x‖ * p) := by
      simp only [hrow, heq, Finset.sum_mul]
    _ = _ := by simp only [v, p, s, mul_assoc]

/-- The direct inherited carry contracts after summing all switches
present in the marked incoming cover. Each switch keeps its own
normalization and the same tested cutoff. -/
theorem packet9RouteB_chronologicalCarry_le
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    {κ b τ ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hell : 0 < ell) (hell' : ell ≤ 1 / 192) :
    let X := P.toPrimitive
    let Y' := Y.toPrimitive
    let left : Option (Fin (j + 1)) → Item5PrimitivePrefix G
      | none => X
      | some t => X.replaceBefore Y' t.val
    let right : Option (Fin (j + 1)) → Item5PrimitivePrefix G
      | none => X.replaceBefore Y' 0
      | some t => X.replaceBefore Y' (t.val + 1)
    let z t := ((right t).history (j + 1)).2
    (∀ t, ‖z t‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell))) →
    (∑ t, packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel G F τ (fun _ => True) (fun v => v.trimFamily G (j + 1)
        (item5NormalizedCarry ((left t).addressRemainderChange (right t) (j + 1)) (z t))))
      A κ b (infraredScale G.shell (j + 2))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) *
        packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none := by
  classical
  intro X Y' left right z hz
  rw [packet9RouteBTailIncomingMass_marked_eq_sum Y P A F hb.le j, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hleft : SourceLaw (left t).initial := by cases t <;> assumption
  have hright : SourceLaw (right t).initial := by cases t <;> exact hY
  have h := packet9_testedTrimCarryCover_le (left t) (right t) hleft hright j F τ
    (fun _ => True) A true hκ hb hell hell' (hz t)
  cases t <;> exact h

/-- The restart price for the mass on a subword of order `q + 1`.
The marked incoming mass spends the stronger Item 5 comparison gain. -/
@[expose] noncomputable def packet9RouteBSubwordWeight
    (D : InfraredShellData) (θ : ℝ) (J q : ℕ) (switch : Option ℕ) : ℝ :=
  (infraredScale D J) ^ (-(2 * θ * (q : ℝ))) *
    if switch.isNone then (2 : ℝ) ^ (-(1 / 32 : ℝ) * J) else 1

private theorem initialScaleBudget_le (D : InfraredShellData) (J : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    1 ≤ infraredScale D J ^ (-p) * D.dStar.val ^ p := by
  have hd : 0 < D.dStar.val := D.dStar.property
  have hs : 0 < infraredScale D J := div_pos hd (by positivity)
  have hsd : infraredScale D J ≤ D.dStar.val := div_le_self hd.le (one_le_pow₀ (by norm_num))
  calc
    1 = D.dStar.val ^ (-p) * D.dStar.val ^ p := by
      rw [← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hs hsd (neg_nonpos.mpr hp)) (Real.rpow_nonneg hd.le _)

/-- Insert the absolute marked Item 5 restart bound into the subword
budget. Its engineering price at the restart costs at most a fixed
power of the chart's initial scale. -/
theorem packet9RouteB_markedSubwordSeed_le
    {G : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion G)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (j : ℕ) {κ b τ θ C : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (hseed : let U := Item5Observation.kernel (fun o =>
        ((Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j o).cutoffMass
          F (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True))).toReal) 1
      packet9TestedPositiveCoverMass U A κ b (infraredScale G.shell (j + 1)) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ)))) :
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ (j + 1) q none *
        (C * G.shell.dStar.val ^ (2 * θ * (q : ℝ)))) := by
  let U := Item5Observation.kernel (fun o =>
    ((Item5Observation.addressChronological P.toPrimitive Y.toPrimitive j o).cutoffMass
      F (Item5AddressFamily.allSegmentsWeight G τ (fun _ => True))).toReal) 1
  have hmass : packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none =
      packet9TestedPositiveCoverMass U A κ b (infraredScale G.shell (j + 1)) := by
    unfold packet9RouteBTailIncomingMass packet9TestedPositiveCoverMass
    refine tsum_congr fun n => tsum_congr fun e => tsum_congr fun l => tsum_congr fun x => ?_
    rw [List.ofFn_succ]
    rfl
  rw [hmass]
  refine hseed.trans (ENNReal.ofReal_le_ofReal ?_)
  let p := 2 * θ * (q : ℝ)
  let d := G.shell.dStar.val
  let s := infraredScale G.shell (j + 1)
  have hprice : 1 ≤ s ^ (-p) * d ^ p := initialScaleBudget_le G.shell _ (by unfold p; positivity)
  unfold packet9RouteBSubwordWeight
  simp only [Option.isNone_none, ↓reduceIte]
  calc
    _ = (C * (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ))) * 1 := (mul_one _).symm
    _ ≤ (C * (2 : ℝ) ^ (-(1 / 32 : ℝ) * (j + 1 : ℕ))) * (s ^ (-p) * d ^ p) :=
      mul_le_mul_of_nonneg_left hprice (by positivity)
    _ = _ := by unfold s d p; ring

/-- The unmarked seed bound on the reference and every prefix used by
the chronological marked family. A cursor after the restart only uses
the already integrated prefix in the incoming mass. -/
theorem packet9RouteB_unmarkedSubwordSeed_le_of_commonPredecessors
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    {m q : ℕ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q E ET S ST)
    (P Y : Item5PrescribedExpansion G) (J : ℕ) (F : Item5Cutoff)
    {δ Q B θ : ℝ} {activity : ℕ → ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 J)
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 J)
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 Q activity J)
    (a : Fin m → EdgeSourceProfiles) (slots : Fin (q + 1) ↪ Fin m) (k : ℕ+)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hS : 0 ≤ S) (hθ : 0 ≤ θ)
    (hMass : (∑' e, ‖packet9LatticeProfiles a k (slots 0) e‖) ≤ B * ((k : ℕ) : ℝ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / ((k : ℕ) : ℝ)) :
    let s := infraredScale G.shell J
    1 ≤ ((k : ℕ) : ℝ) * s → ((k : ℕ) : ℝ) * s < 2 → ∀ p : ℕ,
    packet9RouteBTailIncomingMass Y P (packet9LatticeProfiles (a ∘ slots) k) F κ b τ J (some p) ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J q (some p) *
        (2 * B ^ (q + 1) * S * G.shell.dStar.val ^ (2 * θ * (q : ℝ)))) := by
  intro s hobs hobs' p
  have hcursor birth hbirth := packet9_restartSide_of_commonPredecessors hCommon P Y J F
    hδ hδε hP hY hD birth hbirth a slots k hb hB hMass hPoint hobs hobs'
  have hseed : packet9RouteBTailIncomingMass Y P (packet9LatticeProfiles (a ∘ slots) k)
      F κ b τ J (some p) ≤ ENNReal.ofReal (2 * B ^ (q + 1) * S) := by
    cases p with
    | zero => exact hcursor none (by simp) P.toPrimitive (Or.inl rfl)
    | succ p =>
      cases ht : min p J with
      | zero =>
        simpa only [packet9RouteBTailIncomingMass, ht] using
          hcursor none (by simp) (P.toPrimitive.replaceBefore Y.toPrimitive 0) (Or.inr rfl)
      | succ t =>
        have hbound : t ≤ J := by have := min_le_right p J; omega
        simpa only [packet9RouteBTailIncomingMass, ht] using
          hcursor (some t) hbound (P.toPrimitive.replaceBefore Y.toPrimitive (t + 1)) (Or.inr rfl)
  refine hseed.trans (ENNReal.ofReal_le_ofReal ?_)
  let C := 2 * B ^ (q + 1) * S
  let e := 2 * θ * (q : ℝ)
  have he : 0 ≤ e := by unfold e; positivity
  unfold packet9RouteBSubwordWeight
  simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
  change C ≤ _
  calc
    C = C * 1 := (mul_one _).symm
    _ ≤ C * (s ^ (-e) * G.shell.dStar.val ^ e) :=
      mul_le_mul_of_nonneg_left (initialScaleBudget_le G.shell J he) (by unfold C; positivity)
    _ = _ := by unfold C s e; ring

/-- The allocation used by Item 5 restricts the profile list along a
strictly increasing map of occurrence slots, also for repeated edges. -/
theorem packet9_item5AllocationSlots_strictMono {n r : ℕ} (owner : Fin n → Fin r) (i : Fin r) :
    StrictMono (fun l => (item5AllocationSlotsEquiv owner i l).val) := by
  have hfin : (List.finRange n).Pairwise (· < ·) := by
    rw [← List.ofFn_id, List.pairwise_ofFn]
    exact fun _ _ h => h
  have hslots : (item5AllocationSlots owner i).Pairwise (fun a b => a.val < b.val) := by
    unfold item5AllocationSlots
    refine (List.Pairwise.filterMap _ ?_) hfin
    intro a b hab a' ha b' hb
    by_cases hₐ : owner a = i <;> by_cases hᵦ : owner b = i <;> simp [hₐ, hᵦ] at ha hb
    subst a'
    subst b'
    exact hab
  intro a b hab
  exact List.pairwise_iff_get.mp hslots a b hab

/-- The product of the child subword weights absorbs the extra pinned
parent-line powers at a merger. A child mark contributes the restart
gain once, independent of the number of other sourced children. -/
theorem packet9_merger_testedSubwordWeights_le {r m : ℕ}
    (D : InfraredShellData) (J l : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (mark : Option (Fin (r + 1))) (hmark : ∀ i, mark = some i → i ∈ Set.range owner)
    {θ : ℝ} (hθ : 2 * θ ≤ 1 / 4) :
    let active := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ))) *
      (∏ i ∈ active, packet9RouteBSubwordWeight D θ J ((item5AllocationSlots owner i).length - 1)
        (if mark = some i then none else some 0) * decay (1 / 4) ^ l) ≤
      packet9RouteBSubwordWeight D θ J m (if mark.isSome then none else some 0) * decay (1 / 4) ^ l := by
  classical
  intro active p
  let s := infraredScale D J
  let gain := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  let f i := s ^ (-(2 * θ * (((item5AllocationSlots owner i).length : ℝ) - 1))) * decay (1 / 4) ^ l
  let g i := if mark = some i then gain else 1
  let H := if mark.isSome then gain else 1
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hprod : (∏ i ∈ active, g i) = H := by
    cases mark with
    | none => simp [g, H]
    | some i =>
      have hi : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmark i rfl⟩
      simpa only [g, H, Option.some.injEq, Option.isSome_some, Bool.true_eq, ite_true] using
        Finset.prod_ite_eq_of_mem active i (fun _ => gain) hi
  have hchildren :
      (∏ i ∈ active, packet9RouteBSubwordWeight D θ J ((item5AllocationSlots owner i).length - 1)
        (if mark = some i then none else some 0) * decay (1 / 4) ^ l) =
        (∏ i ∈ active, f i) * H := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
    have hn : 1 ≤ (item5AllocationSlots owner i).length :=
      List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩)
    have he : (((item5AllocationSlots owner i).length - 1 : ℕ) : ℝ) =
        ((item5AllocationSlots owner i).length : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    by_cases hm : mark = some i <;>
      simp only [packet9RouteBSubwordWeight, f, g, s, gain, he, hm, ite_true, ite_false,
        Option.isNone_none, Option.isNone_some, Bool.false_eq_true, mul_one] <;> ring
  have hscale : infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ))) * (∏ i ∈ active, f i) =
      s ^ (-(2 * θ * (m : ℝ))) * decay (1 / 4) ^ l *
        (2 : ℝ) ^ (-((1 / 4 : ℝ) - 2 * θ) * (p : ℝ) * (l : ℝ)) := by
    rw [infraredScale_add_eq]
    simpa only [f, decay_pow] using packet9_merger_sourceScale_eq owner hs θ (1 / 4) l
  have hdepth : (2 : ℝ) ^ (-((1 / 4 : ℝ) - 2 * θ) * (p : ℝ) * (l : ℝ)) ≤ 1 := by
    calc
      _ ≤ (2 : ℝ) ^ (0 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hθ)) (by positivity)) (by positivity)
      _ = 1 := Real.rpow_zero _
  have hH : 0 ≤ H := by unfold H gain; split <;> positivity
  rw [hchildren, ← mul_assoc, hscale]
  calc
    _ ≤ (s ^ (-(2 * θ * (m : ℝ))) * decay (1 / 4) ^ l * 1) * H := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdepth
        (mul_nonneg (Real.rpow_nonneg hs.le _) (pow_nonneg (decay_pos _).le _))) hH
    _ = _ := by
      cases mark <;> simp [packet9RouteBSubwordWeight, s, H, gain, mul_right_comm]

/-- The finite-cutoff recurrence at fixed profiles and restart (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). Strict subwords are available at the incoming
shell. The full-order term uses its own mass at that shell. The scalar
exit consumes the incoming budgets, including the complete word.
The spatial rates can depend on order so a merger can spend some
of the reserve on strict subwords. -/
structure Packet9RouteBSubwordRecurrence {G : KernelChart} {m : ℕ}
    (Y P : Item5PrescribedExpansion G) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (J : ℕ) (b θ α lam C : ℝ) (κ τ cap : ℕ → ℝ) : Prop where
  seed : ∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) F switch,
    packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κ q) b (τ q) J switch ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J q switch * cap q)
  step : ∀ l q (slots : Fin (q + 1) ↪o Fin (m + 1)) F switch,
    (∀ p < q, ∀ (sub : Fin (p + 1) ↪o Fin (q + 1)) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots ∘ sub) F (κ p) b (τ p) (J + l) t ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J p t * cap p * decay (1 / 4) ^ l)) →
    (∀ t : ℕ, packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κ q) b (τ q) (J + l) (some t) ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J q (some t) * cap q * decay (1 / 4) ^ l)) →
    packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κ q) b (τ q) (J + (l + 1)) switch ≤
      ENNReal.ofReal α * packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κ q) b (τ q) (J + l) switch +
        ENNReal.ofReal ((decay (1 / 4) - α) *
          (packet9RouteBSubwordWeight G.shell θ J q switch * cap q * decay (1 / 4) ^ l))
  exit : ∀ l F,
    (∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) switch,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κ q) b (τ q) (J + l) switch ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J q switch * cap q * decay (1 / 4) ^ l)) →
    let z := ((m + 1).factorial : ℂ) * (((lam ^ (m + 1))⁻¹ : ℝ) : ℂ)
    let R := fun (e : Fin (m + 1) → CoefficientRgEdge) =>
      Item5Observation.addressChronological P.toPrimitive Y.toPrimitive (J + l)
        (.scalar (e 0, List.ofFn (e ∘ Fin.succ)))
    (∑' e, ‖z * ∏ i, A i (e i)‖ₑ * ∑ v ∈ (R e).select F, ‖(R e).coefficient v‖ₑ) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l)

/-- Iterate at fixed cutoff, simultaneously on the ordered subwords.
Each strict-subword input is taken at the preceding shell. -/
theorem packet9RouteBSubwordRecurrence_incoming_le {G : KernelChart} {m : ℕ}
    {Y P : Item5PrescribedExpansion G} {A : Fin (m + 1) → CoefficientRgEdge → ℂ}
    {J : ℕ} {b θ α lam C : ℝ} {κ τ cap : ℕ → ℝ}
    (h : Packet9RouteBSubwordRecurrence Y P A J b θ α lam C κ τ cap)
    (hα : 0 ≤ α) (hα' : α ≤ decay (1 / 4)) (hcap : ∀ q, 0 ≤ cap q) :
    ∀ l q (slots : Fin (q + 1) ↪o Fin (m + 1)) F switch,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κ q) b (τ q) (J + l) switch ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J q switch * cap q * decay (1 / 4) ^ l) := by
  intro l
  induction l with
  | zero => simpa using h.seed
  | succ l ih =>
    intro q slots F switch
    let w := packet9RouteBSubwordWeight G.shell θ J q switch * cap q * decay (1 / 4) ^ l
    have hw : 0 ≤ w := by
      have hs : 0 ≤ infraredScale G.shell J :=
        (div_pos G.shell.dStar.property (by positivity)).le
      unfold w packet9RouteBSubwordWeight
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs _)
        (by split <;> positivity)) (hcap q)) (pow_nonneg (decay_pos _).le _)
    refine (h.step l q slots F switch (fun p _ sub t => ih p (sub.trans slots) F t)
      (fun t => ih q slots F (some t))).trans ?_
    calc
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal w +
          ENNReal.ofReal ((decay (1 / 4) - α) * w) := by
        gcongr
        exact ih q slots F switch
      _ = _ := by
        rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_add (mul_nonneg hα hw)
          (mul_nonneg (sub_nonneg.mpr hα') hw)]
        congr 1
        rw [pow_succ]
        unfold w
        ring

/-- The fourth conjunct of `packet9TestedMajorant_of_periodBounds`,
conditional on the uniform tested subword recurrence for the calibrated
Route B runs. The scalar exit and the period limit use the same profiles. -/
theorem packet9RouteBTailPeriod_of_subwordRecurrence
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (hrec : ∀ m : ℕ, 3 ≤ m + 1 → ∀ ε R S,
      ∃ (k₀ : ℕ+) (C b θ α : ℝ) (κ τ cap : ℕ → ℝ),
        0 ≤ C ∧ 0 ≤ α ∧ α < decay (1 / 4) ∧ (∀ q, 0 ≤ cap q) ∧
        ∀ a : Fin (m + 1) → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
        ∀ k : ℕ+, k₀ ≤ k →
        let K := ((k : ℕ) : ℝ)
        let A := packet9LatticeProfiles a k
        let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
        let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
        ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
        ∃ run : Packet9RouteBTailReadout D u A Jp X,
          Packet9RouteBSubwordRecurrence run.physical run.reference A J b θ α run.lam C κ τ cap) :
    ∀ n : ℕ, 3 ≤ n → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
      ∀ a : Fin n → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₀ ≤ k →
      let K := ((k:ℕ):ℝ)
      let A := packet9LatticeProfiles a k
      let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
      let E := fun j L => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A -
        packet9ShellScalarAt D u Jp j L
      ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
      ∀ l : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖E (J+l) L‖ ≤
        C * (2:ℝ)^(-(1/128:ℝ)*J) * (2:ℝ)^(-(l:ℝ)/4) + η := by
  intro n hn ε R S
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k₀, C, b, θ, α, κ, τ, cap, hC, hα, hα', hcap, h⟩ := hrec m hn ε R S
  refine ⟨k₀, C, hC, ?_⟩
  intro a ha k hk K A Jp E J hJ hJ'
  obtain ⟨run, hrun⟩ := h a ha k hk J hJ hJ'
  apply packet9RouteB_tailPeriod_of_cutoffVacuumMass (B := B) (c := c)
    run.physical run.reference J m a k (lam := run.lam) hC run.marks run.read run.limits
  intro l F
  have he := hrun.exit l F (fun q slots t =>
    packet9RouteBSubwordRecurrence_incoming_le hrun hα hα'.le hcap l q slots F t)
  simpa only [decay_pow, show -(1 / 4 : ℝ) * (l : ℝ) = -(l : ℝ) / 4 by ring] using he

end TiltedIsing.Impl.RG.Weak51
end
