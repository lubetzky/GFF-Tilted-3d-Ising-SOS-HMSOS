-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnarySampled
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryClass
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnarySplit
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPointTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryPointTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowForm
import Mathlib.Tactic

/-! # Restrict a directed unary test to its sampled charge sectors -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

open scoped ENNReal

/-- In a directed unary packet test the sampled child has zero jet order
at each occurrence, and each retained charge is fixed by the packet.
All fast charges and all chart positions are still summed. -/
theorem printedPreparedSampledUnary_tsum_fastColors {m n j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j) (w z : ℝ) (τ : ShellTree j)
    (g : JetKernelOneStepPairingData chartCellFermi) (q : Probe l (n + 2)) :
    let N := n + 2
    let M := m + m + N
    let K := printedPreparedSampledChildKernel D a j s w z (.inr τ)
    let φ := preparedParentCellProbe D q
    let E (v : Fin M → JetLeg × Position) :=
      (fun i : Fin N => v (Fin.natAdd (m + m) i), fun i : Fin (m + m) => v (Fin.castAdd N i))
    let R (u : (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position)) :=
      printedPreparedUnaryDirectedRow g K u.1 u.2 *
        ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2
    Summable R →
    (∑' u, R u) =
      ∑ b : Fin (m + m) → Fin 4, ∑' x : Fin M → Position,
        R (E (fun i => ((Fin.append b q.color i, JetMultiIndex.zero), x i))) := by
  intro N M K φ E R hR
  let A : (Fin M → JetLeg × Position) ≃
      (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position) :=
    (Fin.appendEquiv (m + m) N).symm.trans (Equiv.prodComm _ _)
  let B : ((Fin M → JetLeg) × (Fin M → Position)) ≃ (Fin M → JetLeg × Position) :=
    ⟨fun p i => (p.1 i, p.2 i), fun v => (fun i => (v i).1, fun i => (v i).2), fun _ => rfl, fun _ => rfl⟩
  have hA (u) : A u = E u := rfl
  let C := B.trans A
  let W (p : (Fin M → JetLeg) × (Fin M → Position)) := R (C p)
  let L (b : Fin (m + m) → Fin 4) (i : Fin M) := (Fin.append b q.color i, JetMultiIndex.zero)
  have hL : Function.Injective L := by
    intro b c h
    funext i
    have he := congrArg Prod.fst (congrFun h (Fin.castAdd N i))
    change Fin.append b q.color (Fin.castAdd N i) = Fin.append c q.color (Fin.castAdd N i) at he
    exact (Fin.append_left b q.color i).symm.trans (he.trans (Fin.append_left c q.color i))
  have hR' (v : Fin M → JetLeg × Position) :
      R (A v) = if PrintedPreparedBareOrdered v then
        K.value M (fun i => (v i).1) (fun i => (v i).2) *
          (jetKernelOneStepCovariance g.value (fun i => v (Fin.castAdd N i))).det *
          ∏ i : Fin N, φ.jetValue i (v (Fin.natAdd (m + m) i)).1 (v (Fin.natAdd (m + m) i)).2
      else 0 := by
    have hcat : Fin.append (A v).2 (A v).1 = v := (Fin.appendEquiv (m + m) N).apply_symm_apply v
    have hr (i : Fin N) : (A v).1 i = v (Fin.natAdd (m + m) i) := rfl
    unfold R printedPreparedUnaryDirectedRow printedPreparedUnaryFixedSiteRow
    simp only [hcat, hr]
    split <;> first | rfl | simp only [zero_mul]
  have hZero (labels : Fin M → JetLeg) (hl : labels ∉ Set.range L) (x : Fin M → Position) :
      W (labels, x) = 0 := by
    have hw := hR' (B (labels,x))
    change R (A (B (labels,x))) = _ at hw
    change R (A (B (labels,x))) = 0
    rw [hw]
    by_cases hj : ∀ i, (labels i).2 = JetMultiIndex.zero
    · let r (i : Fin N) := Fin.natAdd (m + m) i
      have hbad : ∃ i : Fin N, q.color i ≠ (labels (r i)).1 := by
        by_contra! h
        apply hl
        refine ⟨fun i => (labels (Fin.castAdd N i)).1, ?_⟩
        funext i
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i
        · exact Prod.ext (Fin.append_left (fun i => (labels (Fin.castAdd N i)).1) q.color k) (hj _).symm
        · exact Prod.ext ((Fin.append_right (fun i => (labels (Fin.castAdd N i)).1) q.color k).trans (h k))
            (hj _).symm
      obtain ⟨i, hi⟩ := hbad
      have hzero : φ.jetValue i (labels (r i)) (x (r i)) = 0 := by
        have hp := bareOrdered_packet_wrongColor D q i _ (x (r i)) hi
        rw [show labels (r i) = (_, JetMultiIndex.zero) from Prod.ext rfl (hj _)]
        exact hp
      have hprod : (∏ i, φ.jetValue i (labels (r i)) (x (r i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      split
      · change _ * (∏ i, φ.jetValue i (labels (r i)) (x (r i))) = 0
        rw [hprod, mul_zero]
      · rfl
    · have hK : K.value M labels x = 0 :=
        sampledChild_value_zero_of_jet D a j s w z (.inr τ) (m + m + n) labels hj x
      split
      · change K.value M labels x * _ * _ = 0
        rw [hK, zero_mul, zero_mul]
      · rfl
  have hW : Summable W := hR.comp_injective C.injective
  rw [← C.tsum_eq R]
  change (∑' p, W p) = _
  rw [hW.tsum_prod' hW.prod_factor, tsum_fintype]
  let S (labels : Fin M → JetLeg) := ∑' x : Fin M → Position, W (labels, x)
  change (∑ labels, S labels) = ∑ b : Fin (m + m) → Fin 4, S (L b)
  calc
    _ = ∑ labels ∈ Finset.univ.image L, S labels := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro labels _ hmiss
      have hn : labels ∉ Set.range L := fun ⟨b, hb⟩ => hmiss (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
      simp only [S, hZero labels hn, tsum_zero]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => hL h)

private theorem unaryValue_cast
    (K : JetKernel chartCellFermi) {M N : ℕ} (h : M = N)
    (a : Fin N → JetLeg) (x : Fin N → Position) :
    K.value M (a ∘ Fin.cast h) (x ∘ Fin.cast h) = K.value N a x := by
  subst N
  rfl

/-- On one fast valence the sampled unary chart row is the signed series
over original prepared points. The retained charges are fixed by the
packet, and the remaining charge sum runs over the two directed blocks.
The independent old placements and their common physical anchor are
summed before the exterior permutation is restored. -/
theorem printedPreparedSampledUnary_tsum_directed_eq_points_of_fullCoefficient {m d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1) (τ : ShellTree j)
    (hC : PrintedPreparedSampledChildFullCoefficient D a j s w z (.inr τ))
    (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let K := printedPreparedSampledChildKernel D a j s w z (.inr τ)
    let φ := preparedParentCellProbe D q
    let R (u : (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position)) :=
      printedPreparedUnaryDirectedRow g K u.1 u.2 *
        ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2
    let k := m + d
    let M := 2 * (k + 1)
    let e := Fin.cast (show m + m + N = M by omega)
    let α (β : Fin (m + m) → Fin 4) (i : Fin M) :=
      Fin.append β q.color (Fin.cast (show M = m + m + N by omega) i)
    let black (i : Fin m) := e (Fin.castAdd N (Fin.castAdd m i))
    let white (i : Fin m) := e (Fin.castAdd N (Fin.natAdd m i))
    let retained (i : Fin N) := e (Fin.natAdd (m + m) i)
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * k + 1) × Position
    Summable R →
      (∑' u, R u) = ∑ β : Fin (m + m) → Fin 4,
        if (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
            (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) then
          ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) * ∑' p : P, ∑' x : Fin M → Position,
            printedPreparedUnarySampledPositionTest D h (α β) black white retained q x *
              printedPreparedUnpinnedPointRow D (j + 1)
                (fun i => branchPointLeg p.1.val (Fin.cast p.1.property.symm i))
                (α β ∘ π) p.1.val.2.coefficient p.2 (x ∘ π)
        else 0 := by
  intro N g K φ R k M e α black white retained P hR
  have hn : m + m + N = M := by dsimp only [N, M, k]; omega
  let E (v : Fin (m + m + N) → JetLeg × Position) :=
    (fun i : Fin N => v (Fin.natAdd (m + m) i), fun i : Fin (m + m) => v (Fin.castAdd N i))
  let Epos : (Fin M → Position) ≃ (Fin (m + m + N) → Position) :=
    Equiv.arrowCongr' (finCongr hn.symm) (Equiv.refl _)
  let row (β : Fin (m + m) → Fin 4) (x : Fin M → Position) :=
    printedPreparedUnarySampledPositionTest D h (α β) black white retained q x *
      K.value M (fun i => (α β i, JetMultiIndex.zero)) x
  have H := printedPreparedSampledUnary_tsum_fastColors (n := 2 * d) D a s w z τ g q hR
  change (∑' u, R u) = ∑ β, ∑' x : Fin (m + m + N) → Position,
    R (E (fun i => ((Fin.append β q.color i, JetMultiIndex.zero), x i))) at H
  rw [H]
  apply Finset.sum_congr rfl
  intro β _
  rw [← Epos.tsum_eq (fun x => R (E (fun i => ((Fin.append β q.color i, JetMultiIndex.zero), x i))))]
  let Pβ := (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
    (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1)
  change (∑' x : Fin M → Position,
    R (E (fun i => ((Fin.append β q.color i, JetMultiIndex.zero), Epos x i)))) =
      if Pβ then _ else 0
  have hPosition (x : Fin M → Position) : Epos x = x ∘ e := rfl
  have hα (i : Fin (m + m + N)) : α β (e i) = Fin.append β q.color i := by
    simp only [α, e, Fin.cast_cast, Fin.cast_eq_self]
  have hrow (x : Fin M → Position) :
      R (E (fun i => ((Fin.append β q.color i, JetMultiIndex.zero), Epos x i))) =
        if Pβ then row β x else 0 := by
    let v (i : Fin (m + m + N)) := ((Fin.append β q.color i, JetMultiIndex.zero), Epos x i)
    let u := E v
    have hcat : Fin.append u.2 u.1 = v := (Fin.appendEquiv (m + m) N).apply_symm_apply v
    have hlabel (i : Fin (m + m)) : (v (Fin.castAdd N i)).1.1 = β i :=
      Fin.append_left β q.color i
    have hmask : PrintedPreparedBareOrdered v ↔ Pβ := by
      unfold Pβ PrintedPreparedBareOrdered
      simp only [hlabel]
      constructor
      · exact fun hh => ⟨hh.1, fun i => by have hi := hh.2 i; omega⟩
      · exact fun hh => ⟨hh.1, fun i => by have hi := hh.2 i; omega⟩
    have hc : K.value (m + m + N) (fun i => (v i).1) (fun i => (v i).2) =
        K.value M (fun i => (α β i, JetMultiIndex.zero)) x := by
      have ht := unaryValue_cast K hn (fun i => (α β i, JetMultiIndex.zero)) x
      change K.value (m + m + N) (fun i => (α β (e i), JetMultiIndex.zero)) (x ∘ e) = _ at ht
      change K.value (m + m + N) (fun i => (Fin.append β q.color i, JetMultiIndex.zero)) (Epos x) = _
      rwa [hPosition, ← show (fun i => (α β (e i), JetMultiIndex.zero)) =
        (fun i => (Fin.append β q.color i, JetMultiIndex.zero)) from funext fun i =>
          congrArg (fun a => (a, JetMultiIndex.zero)) (hα i)]
    have htest : (jetKernelOneStepCovariance g.value u.2).det *
        ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2 =
        printedPreparedUnarySampledPositionTest D h (α β) black white retained q x := by
      simp only [printedPreparedUnarySampledPositionTest,
        u, E, v, black, white, retained, hα, hPosition, Function.comp_apply]
      rfl
    change R u = _
    unfold R printedPreparedUnaryDirectedRow printedPreparedUnaryFixedSiteRow
    rw [hcat]
    change ((if PrintedPreparedBareOrdered v then
      K.value (m + m + N) (fun i => (v i).1) (fun i => (v i).2) *
        (jetKernelOneStepCovariance g.value u.2).det else 0) * _) = _
    rw [hc]
    by_cases hp : Pβ
    · rw [ite_eq_left hp, ite_eq_left (hmask.mpr hp), mul_assoc, htest]
      exact mul_comm _ _
    · simp only [ite_eq_right hp, ite_eq_right (fun h' => hp (hmask.mp h')), zero_mul]
  simp_rw [hrow]
  by_cases hp : Pβ
  · simp only [ite_eq_left hp]
    apply printedPreparedSampledUnary_fixedCharge_tsum_of_fullCoefficient
      D a s hZ hD w z h hz τ hC (α β) black white retained _ _ hjl q
    · intro i
      change (α β (e (Fin.castAdd N (Fin.castAdd m i)))).val % 2 = 0
      rw [hα, Fin.append_left β q.color (Fin.castAdd m i)]
      exact hp.1 i
    · intro i
      change (α β (e (Fin.castAdd N (Fin.natAdd m i)))).val % 2 = 1
      rw [hα, Fin.append_left β q.color (Fin.natAdd m i)]
      exact hp.2 i
  · simp only [ite_eq_right hp, tsum_zero]

/-- The signed series over original points of a sampled inherited unary
child, at the given number of fast pairs. The external and fast
factorials belong to the subsequent valence sum. -/
@[expose] noncomputable def printedPreparedUnaryPointFibre {j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (w z : ℝ) (h : Hist (j + 1)) (τ : ShellTree j) (m d : ℕ)
    (q : Probe l (2 * (d + 1))) : ℂ :=
  let N := 2 * (d + 1)
  let k := m + d
  let M := 2 * (k + 1)
  let e := Fin.cast (show m + m + N = M by omega)
  let α (β : Fin (m + m) → Fin 4) (i : Fin M) :=
    Fin.append β q.color (Fin.cast (show M = m + m + N by omega) i)
  let black (i : Fin m) := e (Fin.castAdd N (Fin.castAdd m i))
  let white (i : Fin m) := e (Fin.castAdd N (Fin.natAdd m i))
  let retained (i : Fin N) := e (Fin.natAdd (m + m) i)
  let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * k + 1) × Position
  ∑ β : Fin (m + m) → Fin 4,
    if (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
        (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) then
      ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) * ∑' p : P, ∑' x : Fin M → Position,
        printedPreparedUnarySampledPositionTest D h (α β) black white retained q x *
          printedPreparedUnpinnedPointRow D (j + 1)
            (fun i => branchPointLeg p.1.val (Fin.cast p.1.property.symm i))
            (α β ∘ π) p.1.val.2.coefficient p.2 (x ∘ π)
    else 0

/-- The sampled inherited unary chart series is the sum of its signed
original point fibres with the external packet and fast ordering factors.
The fixed-valence D4 estimate permits the sums over points to be moved
inside each directed determinant test. -/
theorem printedPreparedSampledInheritedUnary_hasSum_points_of_fullCoefficient
    (D : InfraredShellData) (a : ℝ) {j : ℕ} (s : ShellHistory (j + 1))
    (τ : ShellTree j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s (Fin.castSucc i)).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s (Fin.castSucc i)).2)
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1)
    (hC : PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (.inr τ))
    (ρ scale : ℝ) (hρ : 0 < ρ) (hscale : 0 < scale) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) 0 scale c₁ cΓ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let w := (s (Fin.last (j + 1))).1
    let z := (s (Fin.last (j + 1))).2
    let h := preparedParentCellFiniteHistory s
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let K := printedPreparedSampledChildKernel D a j (s ∘ Fin.castSucc) w z (.inr τ)
    HasSum (fun i : JetKernelOneStepCanonicalSelfIndex =>
      (JetKernel.oneStepCanonicalSelf g i K).lowForm (2 * d) (preparedParentCellProbe D q))
      (∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
        printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) *
          printedPreparedUnaryPointFibre D a (s ∘ Fin.castSucc) w z h τ m d q) := by
  intro N w z h g K
  let φ := preparedParentCellProbe D q
  let R (m : ℕ) (u : (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position)) :=
    printedPreparedUnaryDirectedRow g K u.1 u.2 * ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2
  have hChart := printedPreparedSampledInheritedUnary_hasSum_directed D a s τ w hZ hD
    ρ scale hρ hscale S hreserve d q
  change HasSum _ (∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
    printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) * ∑' u, R m u) at hChart
  have hφ := preparedParentCellProbe_summableFirst D (by omega) q
  let Q : JetKernelTreeNormParameters := ⟨0, ρ, scale, hρ, hscale⟩
  have hK : K.FiniteAt Q.κ Q.ρ Q.s := printedPreparedSampledChildKernel_finiteAt_zero D a j _
    hZ hD w z (.inr τ) ρ scale
  have hsum : (∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
      printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) * ∑' u, R m u) =
      ∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
        printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) *
          printedPreparedUnaryPointFibre D a (s ∘ Fin.castSucc) w z h τ m d q := by
    apply Finset.sum_congr rfl
    intro m hm
    have hR : Summable (R m) := (printedPreparedUnaryValences_lowForm_eq_directed
      (n := 2 * d) (Finset.mem_Ioc.mp hm).1 (show Even (2 * d + 2) from ⟨d + 1, by omega⟩)
      g Q S hreserve K hK φ hφ).1
    have hpoint := printedPreparedSampledUnary_tsum_directed_eq_points_of_fullCoefficient (m := m)
      D a (s ∘ Fin.castSucc) hZ hD w z h hz τ hC (by omega) q hR
    change (∑' u, R m u) = printedPreparedUnaryPointFibre D a (s ∘ Fin.castSucc) w z h τ m d q at hpoint
    rw [hpoint]
  exact hsum ▸ hChart

/-- The complete contracted unary chart fibre consists of the actual
inherited carry and the signed original point fibres. The incoming class
substitution and the carry test are supplied on the same predecessor. -/
theorem printedPreparedOutputUnary_hasSum_points_of_preparedClass {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (τ : ShellTree j) (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s (Fin.castSucc i)).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s (Fin.castSucc i)).2)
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
    let z := (s (Fin.last (j + 1))).2
    let h := preparedParentCellFiniteHistory s
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let fresh := preparedParentPrintedQuarticKernel D (j + 1) w
    let O := (R.insert fresh).contract g
    HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)} =>
      (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      ((printedPreparedFibreFactor N * ∑ γ : Fin N → Fin 4,
        ∑' p : τ.Positions j, torusPairing (preparedParentChargeProbe q γ)
          ((preparedInheritedUnaryWords a s τ p).symbol d γ)) +
        ∑ m ∈ Finset.Ioc 0 (τ.valenceCap j),
          printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) *
            printedPreparedUnaryPointFibre D a (s ∘ Fin.castSucc) w z h τ m d q) := by
  intro N w z h g fresh O
  let φ := preparedParentCellProbe D q
  let Q : JetKernelTreeNormParameters := ⟨0, ρ, scale, hρ, hscale⟩
  let L := printedPreparedSampledChildKernel D a j (s ∘ Fin.castSucc) w z (.inr τ)
  let C := JetKernel.tsum (fun i : {i : R.Ix // child i = τ} => R.term i.val)
  have hL : L.FiniteAt Q.κ Q.ρ Q.s :=
    printedPreparedSampledChildKernel_finiteAt_zero D a j _ hZ hD w z (.inr τ) ρ scale
  have hφ := preparedParentCellProbe_summableFirst D (by omega) q
  have hChart := printedPreparedOutputUnary_hasSum_of_preparedClass D s hz R Q S le_rfl
    hreserve child τ hMass L hL hCL d q
  have hc := (printedPreparedOutputTree_inheritedCarry_hasSum_of_childFibre D a j s R child τ d q
    hCarry).tsum_eq
  change (∑' i : {i : R.Ix // child i = τ}, (R.term i.val).lowForm (2 * d) φ) = _ at hc
  rw [← JetKernel.lowForm_tsum_of_norms _ le_rfl hρ hscale hMass (2 * d) φ hφ] at hc
  have hlow := (hCL.mono (receivingSamplingRadius_succ_le D (j + 1) (Nat.succ_pos j))) (2 * d) φ hφ
  change C.lowForm (2 * d) φ = L.lowForm (2 * d) φ at hlow
  rw [hlow] at hc
  have hf := (printedPreparedSampledInheritedUnary_hasSum_points_of_fullCoefficient D a s τ
    hZ hD hz hC ρ scale hρ hscale S hreserve d q).tsum_eq
  change HasSum _ (L.lowForm (2 * d) φ + ∑' k : JetKernelOneStepCanonicalSelfIndex,
    (JetKernel.oneStepCanonicalSelf g k L).lowForm (2 * d) φ) at hChart
  rwa [hc, hf] at hChart

/-- On a fixed unary valence the two directed fast blocks of the original
point fibre can be evaluated at their original translated legs. This
leaves only the finite charge and order sums and the original point
placements. -/
theorem printedPreparedUnaryPointFibre_eq_directedPoints_onProbe {j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (τ : ShellTree j) (m d : ℕ) (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let k := m + d
    let M := 2 * (k + 1)
    let e := Fin.cast (show m + m + N = M by omega)
    let α (β : Fin (m + m) → Fin 4) (i : Fin M) :=
      Fin.append β q.color (Fin.cast (show M = m + m + N by omega) i)
    let black (i : Fin m) := e (Fin.castAdd N (Fin.castAdd m i))
    let white (i : Fin m) := e (Fin.castAdd N (Fin.natAdd m i))
    let retained (i : Fin N) := e (Fin.natAdd (m + m) i)
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * k + 1) × Position
    let F (p : P) (π : Equiv.Perm (Fin M)) (i : Fin M) :=
      printedFieldTranslate p.2 (planeFieldAt (branchPointLeg p.1.val
        (Fin.cast p.1.property.symm (π.symm i))))
    let L (p : P) (π : Equiv.Perm (Fin M)) (β : Fin (m + m) → Fin 4) :=
      Matrix.of fun i l : Fin m =>
        preparedParentSampledFastEntry D h (α β (black i)) (α β (white l))
          (F p π (black i)) (F p π (white l))
    printedPreparedUnaryPointFibre D a s w z h τ m d q =
      ∑ β : Fin (m + m) → Fin 4,
        if (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
            (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) then
          ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) * ∑' p : P, p.1.val.2.coefficient *
            ((L p π β).det *
              ∏ i, preparedParentRestoredCellFieldTest D q 0 i
                (preparedParentChargeComponent (α β (retained i)) (F p π (retained i))))
        else 0 := by
  intro N k M e α black white retained P F L
  unfold printedPreparedUnaryPointFibre
  apply Finset.sum_congr rfl
  intro β _
  have hα (i : Fin (m + m + N)) : α β (e i) = Fin.append β q.color i := by
    simp only [α, e, Fin.cast_cast, Fin.cast_eq_self]
  by_cases hQ : (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
      (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1)
  · simp only [ite_eq_left hQ]
    apply Finset.sum_congr rfl
    intro π _
    apply congrArg ((π.sign : ℂ) * ·)
    apply tsum_congr
    intro p
    have hb (i : Fin m) : (α β (black i)).val % 2 = 0 := by
      change (α β (e (Fin.castAdd N (Fin.castAdd m i)))).val % 2 = 0
      rw [hα, Fin.append_left β q.color]
      exact hQ.1 i
    have hw (i : Fin m) : (α β (white i)).val % 2 = 1 := by
      change (α β (e (Fin.castAdd N (Fin.natAdd m i)))).val % 2 = 1
      rw [hα, Fin.append_left β q.color]
      exact hQ.2 i
    have hn : m + m + (2 * d + 1 + 1) = (2 * k + 1) + 1 := by dsimp only [k]; omega
    exact (printedPreparedUnarySampledPositionTest_hasSum_unpinnedPoint_of_degree_onProbe D h hz hjl q hn
      (fun i => branchPointLeg p.1.val (Fin.cast p.1.property.symm i)) (α β) π
      p.1.val.2.coefficient p.2 hb hw).tsum_eq
  · simp only [ite_eq_right hQ]

/-- On a fixed unary valence the two directed fast blocks of the original
point fibre can be evaluated at their original translated legs. This
leaves only the finite charge and order sums and the original point
placements. -/
theorem printedPreparedUnaryPointFibre_eq_directedPoints {j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (τ : ShellTree j) (m d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let k := m + d
    let M := 2 * (k + 1)
    let e := Fin.cast (show m + m + N = M by omega)
    let α (β : Fin (m + m) → Fin 4) (i : Fin M) :=
      Fin.append β q.color (Fin.cast (show M = m + m + N by omega) i)
    let black (i : Fin m) := e (Fin.castAdd N (Fin.castAdd m i))
    let white (i : Fin m) := e (Fin.castAdd N (Fin.natAdd m i))
    let retained (i : Fin N) := e (Fin.natAdd (m + m) i)
    let P := PrintedPreparedChildSector a j s w z (.inr τ) (2 * k + 1) × Position
    let F (p : P) (π : Equiv.Perm (Fin M)) (i : Fin M) :=
      printedFieldTranslate p.2 (planeFieldAt (branchPointLeg p.1.val
        (Fin.cast p.1.property.symm (π.symm i))))
    let L (p : P) (π : Equiv.Perm (Fin M)) (β : Fin (m + m) → Fin 4) :=
      Matrix.of fun i l : Fin m =>
        preparedParentSampledFastEntry D h (α β (black i)) (α β (white l))
          (F p π (black i)) (F p π (white l))
    printedPreparedUnaryPointFibre D a s w z h τ m d q =
      ∑ β : Fin (m + m) → Fin 4,
        if (∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0) ∧
            (∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) then
          ∑ π : Equiv.Perm (Fin M), (π.sign : ℂ) * ∑' p : P, p.1.val.2.coefficient *
            ((L p π β).det *
              ∏ i, preparedParentRestoredCellFieldTest D q 0 i
                (preparedParentChargeComponent (α β (retained i)) (F p π (retained i))))
        else 0 := by
  exact printedPreparedUnaryPointFibre_eq_directedPoints_onProbe D a s w z h hz τ m d (by omega) q

end TiltedIsing.Impl.Reference.GMT17Printed
