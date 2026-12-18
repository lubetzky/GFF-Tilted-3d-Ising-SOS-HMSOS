-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryOriginalPlacement
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPointForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnarySplit
import Mathlib.Tactic

/-! # The signed unary series reassembled over source placements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem unaryFastStencil_eq_zero_of_degree_le {l d k : ℕ}
    (D : InfraredShellData) (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (q : Probe l (2 * (d + 1))) (F : Fin (2 * (k + 1)) → PlaneField)
    (t : Position) (hk : k ≤ d) : printedPreparedUnaryFastStencil D j z q F t = 0 := by
  unfold printedPreparedUnaryFastStencil
  apply Finset.sum_eq_zero
  intro e _
  let A : PlaneWickDatum 1 d := ⟨fun _ => k, e, fun _ => (0, 0)⟩
  have h := barePrinted_slotLength A
  change (planeSlots (fun _ : Fin 1 => k)).length = _ at h
  rw [unarySlots_length] at h
  have h0 : (planeInternalSlots A).length = 0 := by omega
  have he : (planeInternalSlots A).isEmpty := by rw [List.isEmpty_iff_length_eq_zero]; exact h0
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [preparedParentChargeFastWeight_eq_pfaffian A j z hz]
  simp only [he, ite_true, zero_mul]

/-- Summing the directed inherited unary fibres over the finitely many
positive fast valences recovers the printed fast torus pairing. The
joint point and anchor series is absolutely summable by the fixed-valence
majorant, and the no-fast terms occur only in the separate carry. -/
theorem printedPreparedUnaryPointFibre_eq_fastWords_onProbe
    (D : InfraredShellData) (a : ℝ) {j l : ℕ} (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1)
    (τ : ShellTree j) (d : ℕ) (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let w := (s (Fin.last (j + 1))).1
    let z := (s (Fin.last (j + 1))).2
    let h := preparedParentCellFiniteHistory s
    (∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
      (pairNormalization m / (m.factorial : ℂ)^2) *
        printedPreparedUnaryPointFibre D a (s ∘ Fin.castSucc) w z h τ m d q) =
      ∑ γ : Fin N → Fin 4, ∑' p : τ.Positions j,
        torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryFastWords a s τ p).symbol d γ) := by
  classical
  intro N w z h
  let past := s ∘ Fin.castSucc
  let U := PrintedPreparedBranchPoint a j past w z (.inr τ)
  let T := ↥(Finset.Ioc 0 (τ.valenceCap j))
  let P (k : T) := PrintedPreparedChildSector a j past w z (.inr τ) (2 * (k.val + d) + 1) × Position
  let R (p : U × Position) := p.1.2.coefficient *
    printedPreparedUnaryFastStencil D (j + 1) (z : ℂ) q
      (fun i => printedFieldTranslate p.2 (planeFieldAt (branchPointLeg p.1 i))) 0
  let f (k : T) (p : P k) := R (p.1.val, p.2)
  let val (k : T) := (pairNormalization k.val / (k.val.factorial : ℂ)^2) *
    printedPreparedUnaryPointFibre D a past w z h τ k.val d q
  have hval (k : T) : HasSum (f k) (val k) := by
    have H := printedPreparedUnaryPointFibre_hasSum_signedPointForest_onProbe D a past
      (fun i => hZ i.castSucc) (fun i => hD i.castSucc) w z h hz τ
      (Finset.mem_Ioc.mp k.property).1 d hjl q
    refine H.congr_fun ?_
    intro p
    have hd : branchPointDegree p.1.val = k.val + d := by
      have hh := p.1.property
      omega
    dsimp only [f, R]
    let u := p.1.val
    let t := p.2
    have hp (k' : ℕ) (he : branchPointDegree u = k') :
        printedPreparedUnaryFastStencil D (j + 1) (z : ℂ) q
          (fun i => printedFieldTranslate t (planeFieldAt (branchPointLeg u
            (Fin.cast (congrArg (fun n => 2 * (n + 1)) he).symm i)))) 0 =
        printedPreparedUnaryFastStencil D (j + 1) (z : ℂ) q
          (fun i => printedFieldTranslate t (planeFieldAt (branchPointLeg u i))) 0 := by
      cases he
      rfl
    exact congrArg (p.1.val.2.coefficient * ·) (hp _ hd).symm
  let S : Set (U × Position) := {p | d < branchPointDegree p.1}
  let forward (u : Σ k : T, P k) : S := ⟨(u.2.1.val, u.2.2), by
    have hk := (Finset.mem_Ioc.mp u.1.property).1
    have h := u.2.1.property
    change d < branchPointDegree u.2.1.val
    omega⟩
  let backward (u : S) : Σ k : T, P k := by
    let k := branchPointDegree u.val.1 - d
    have hcap : branchPointDegree u.val.1 < τ.valenceCap j :=
      branchPoint_lt_valenceCap u.val.1
    have h : d < branchPointDegree u.val.1 := u.property
    have hk : k ∈ Finset.Ioc 0 (τ.valenceCap j) := by
      apply Finset.mem_Ioc.mpr
      dsimp only [k]
      omega
    refine ⟨⟨k, hk⟩, ⟨⟨u.val.1, ?_⟩, u.val.2⟩⟩
    change 2 * (branchPointDegree u.val.1 + 1) = 2 * (k + d) + 1 + 1
    dsimp only [k]
    omega
  let E : (Σ k : T, P k) ≃ S :=
    ⟨forward, backward, by
      rintro ⟨⟨k, hk⟩, ⟨p, hp⟩, t⟩
      change 2 * (branchPointDegree p + 1) = 2 * (k + d) + 1 + 1 at hp
      obtain rfl : k = branchPointDegree p - d := by omega
      rfl, by
      intro p
      rfl⟩
  have hsS : Function.support R ⊆ S := by
    intro p hp
    by_contra hd
    change ¬ d < branchPointDegree p.1 at hd
    have hzero := unaryFastStencil_eq_zero_of_degree_le D (j + 1) (z : ℂ) hz q
      (fun i => printedFieldTranslate p.2 (planeFieldAt (branchPointLeg p.1 i))) 0 (Nat.le_of_not_gt hd)
    apply hp
    simp only [R, hzero, mul_zero]
  have hs : Summable (fun u : Σ k, P k => f u.1 u.2) := by
    apply Summable.of_norm
    exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun k => (hval k).summable.norm, Summable.of_finite⟩
  have hS : HasSum R (∑ k : T, val k) := by
    apply (hasSum_subtype_iff_of_support_subset hsS).mp
    apply E.hasSum_iff.mp
    have heq : (∑' u : Σ k, P k, f u.1 u.2) = ∑ k : T, val k := by
      rw [hs.tsum_sigma, tsum_fintype]
      exact Finset.sum_congr rfl fun k _ => (hval k).tsum_eq
    exact heq ▸ hs.hasSum
  let W (p : τ.Positions j) := preparedInheritedUnaryWords a s τ p
  let V := Σ p : τ.Positions j, TreeWordPointIndex (W p)
  let r (v : V × Position) := R v
  have hr : Summable r := hS.summable
  have hInner (p : τ.Positions j) :
      HasSum (fun t : Position => ∑ u : TreeWordPointIndex (W p), r (⟨p, u⟩, t))
        (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryFastWords a s τ p).symbol d γ)) :=
    printedPreparedInheritedUnary_fast_hasSum_pointRows_onProbe D a s hz τ p d (by omega) q
  let he : (Σ p : τ.Positions j, TreeWordPointIndex (W p) × Position) ≃ V × Position :=
    ⟨fun p => (⟨p.1, p.2.1⟩, p.2.2), fun p => ⟨p.1.1, p.1.2, p.2⟩,
      by
        rintro ⟨p, u, t⟩
        rfl, by
        rintro ⟨⟨p, u⟩, t⟩
        rfl⟩
  have he_apply (v : Σ p : τ.Positions j, TreeWordPointIndex (W p) × Position) :
      he v = (⟨v.1, v.2.1⟩, v.2.2) := rfl
  have hsum : (∑ k : T, val k) = ∑' p : τ.Positions j, ∑ γ : Fin N → Fin 4,
      torusPairing (preparedParentChargeProbe q γ) ((preparedInheritedUnaryFastWords a s τ p).symbol d γ) := by
    rw [← hS.tsum_eq]
    change (∑' v : V × Position, r v) = _
    rw [← he.tsum_eq r]
    change (∑' u, (r ∘ he) u) = _
    rw [(hr.comp_injective he.injective).tsum_sigma]
    apply tsum_congr
    intro p
    let row (v : TreeWordPointIndex (W p) × Position) := (r ∘ he) ⟨p, v⟩
    let e := Equiv.prodComm Position (TreeWordPointIndex (W p))
    have hrow : Summable row := (hr.comp_injective he.injective).sigma_factor p
    have hswap := hrow.comp_injective e.injective
    calc
      _ = ∑' v, (row ∘ e) v := (e.tsum_eq row).symm
      _ = ∑' t : Position, ∑' u : TreeWordPointIndex (W p), (row ∘ e) (t, u) :=
        hswap.tsum_prod
      _ = _ := by
        simp only [row, e, Function.comp_apply, Equiv.prodComm_apply, Prod.swap, he_apply, tsum_fintype]
        exact (hInner p).tsum_eq
  rw [← Finset.sum_coe_sort, hsum]
  let count : Countable (τ.Positions j) := τ.countable_positions j
  exact Summable.tsum_finsetSum (fun γ _ => (treeWords_hasSum_torusPairing_of_symbolMass
    (preparedInheritedUnaryFastWords a s τ) (preparedParentChargeProbe q γ)
      (preparedInheritedUnary_symbolMass_summable a s hZ hD τ d).2).summable)

/-- Summing the directed inherited unary fibres over the finitely many
positive fast valences recovers the printed fast torus pairing. The
joint point and anchor series is absolutely summable by the fixed-valence
majorant, and the no-fast terms occur only in the separate carry. -/
theorem printedPreparedUnaryPointFibre_eq_fastWords
    (D : InfraredShellData) (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1)
    (τ : ShellTree j) (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let w := (s (Fin.last (j + 1))).1
    let z := (s (Fin.last (j + 1))).2
    let h := preparedParentCellFiniteHistory s
    (∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
      (pairNormalization m / (m.factorial : ℂ)^2) *
        printedPreparedUnaryPointFibre D a (s ∘ Fin.castSucc) w z h τ m d q) =
      ∑ γ : Fin N → Fin 4, ∑' p : τ.Positions j,
        torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryFastWords a s τ p).symbol d γ) := by
  exact printedPreparedUnaryPointFibre_eq_fastWords_onProbe D a s hZ hD hz τ d (by omega) q

/-- The actual contracted inherited unary tag has the complete printed
placement value with its ordered packet factor. The incoming chart class
and original prepared child are the same ones used by the carry. -/
theorem printedPreparedOutputUnary_hasSum_printed_of_preparedClass {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (τ : ShellTree j) (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j)
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1)
    (hC : PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (.inr τ))
    (ρ scale : ℝ) (hρ : 0 < ρ) (hscale : 0 < scale) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) 0 scale c₁ cΓ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hMass : (∑' i : {i : R.Ix // child i = τ}, (R.term i.val).normAt 0 ρ scale) < ⊤)
    (hCL : (JetKernel.tsum (fun i : {i : R.Ix // child i = τ} => R.term i.val)).LowEquivalent
      (chartCellSamplingRadius D (j + 1))
      (printedPreparedSampledChildKernel D a j (s ∘ Fin.castSucc)
        (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (.inr τ)))
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1)))
    (hCarry : HasSum (fun i : {i : R.Ix // child i = τ} =>
      (R.term i.val).lowForm (2 * d) (preparedParentCellProbe D q.atPreviousPositive))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q.atPreviousPositive γ)
          ((preparedInheritedUnaryWords a s τ p).symbol d γ))) :
    let N := 2 * (d + 1)
    let w := (s (Fin.last (j + 1))).1
    let h := preparedParentCellFiniteHistory s
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let fresh := preparedParentPrintedQuarticKernel D (j + 1) w
    let O := (R.insert fresh).contract g
    HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)} =>
      (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor N *
        preparedParentSampledForestFibre D a j s d q (.inr (.inl τ))) := by
  intro N w h g fresh O
  have H := printedPreparedOutputUnary_hasSum_points_of_preparedClass D a s τ R child
    (fun i => hZ i.castSucc) (fun i => hD i.castSucc) hz hC ρ scale hρ hscale S hreserve hMass hCL d q hCarry
  have hsum := printedPreparedUnaryPointFibre_eq_fastWords D a s hZ hD hz τ d q
  have hSplit := preparedInheritedUnary_sampledForestFibre_eq_add D a s hZ hD hz τ d q
  rw [hSplit, mul_add, ← hsum]
  simpa only [Finset.mul_sum, mul_assoc] using H

end TiltedIsing.Impl.Reference.GMT17Printed
