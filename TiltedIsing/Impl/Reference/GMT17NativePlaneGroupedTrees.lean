-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
public import TiltedIsing.External.Defs.GMT17NativePlaneGroupedMonomial
import Mathlib.Tactic

/-! # Finite terms of the renormalized plane tree expansion

Each tree term carries a finite list of products of field probes. The
list belongs to a single spatial and combinatorial datum. Expanding an
inherited probe to apply the next localization keeps the finite expansion
inside that datum. A branch contracts its child lists, with one factor
of 1/s!, and retains its output until alternating coefficient extraction.

These are finite recursive operations for (6.58)–(6.65) with discrete
differences. The connected partition Pfaffian sums the finite tree choices
in (6.59) at a fixed node. The quadratic remainder uses the full (6.10),
including mixed colors. Comparing the omission of the mixed-color local
terms with the raw coefficient recursion requires Claim 1 on slow support.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The finite signed terms belonging to a single renormalized datum.
This list, including its multiplicities, is kept inside the contraction. -/
abbrev PlaneGroupedPacket (m : ℕ) := List (PlaneGroupedMonomial m)

/-- Degree-dependent rescaling as in (6.46). -/
noncomputable def PlaneGroupedPacket.rescale {m : ℕ}
    (P : PlaneGroupedPacket m) (z : ℂ) : PlaneGroupedPacket m :=
  P.map fun M => { M with weight := (1 + z)⁻¹ ^ (m + 1) * M.weight }

/-- Extract the alternating coefficient after contracting the probes. -/
noncomputable def PlaneGroupedPacket.coefficient {m : ℕ}
    (P : PlaneGroupedPacket m) (w : Fin (2 * (m + 1)) → Leg) : ℂ :=
  (P.map fun M => M.weight * planeFieldWordCoefficient M.field w).sum

/-- Antisymmetry of the representative selected from a finite group. -/
theorem PlaneGroupedPacket.coefficient_alternating {m : ℕ}
    (P : PlaneGroupedPacket m) (w : Fin (2 * (m + 1)) → Leg)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    P.coefficient (w ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * P.coefficient w := by
  induction P with
  | nil => simp [PlaneGroupedPacket.coefficient]
  | cons M P ih =>
    simp only [PlaneGroupedPacket.coefficient, List.map_cons, List.sum_cons,
      planeFieldWordCoefficient_alternating] at ih ⊢
    rw [ih]
    ring

/-- The finite word for a coefficient of a stripped kernel. -/
noncomputable def planeGroupedKernelWord (K : PlaneKernel) {m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) : PlaneGroupedMonomial m :=
  ⟨K m w * ∏ i, fermiPhase (w i).2 (w i).1, fun i => planeFieldAt (w i)⟩

/-- Apply (6.10) to a quadratic word or (6.55) to a quartic word.
The two-leg stencil is one remainder field. The three quartic
terms each have one difference field. -/
noncomputable def planeGroupedRemainderAt :
    (m : ℕ) → ℂ → (Fin (2 * (m + 1)) → Leg) → PlaneGroupedPacket m
  | 0, c, w =>
    [⟨c, ![planeFieldAt (w 0), planeFieldQuadraticRemainder (w 0).1 (w 1).1 (w 1).2]⟩]
  | 1, c, w => List.ofFn fun k : Fin 3 => ⟨c, planeQuarticRemainderWord w k⟩
  | m + 2, c, w => [⟨c, fun i => planeFieldAt (w i)⟩]

/-- The quadratic group is the original two-leg word minus the local
jet of (6.10), under the same alternating coefficient extraction. -/
theorem planeGroupedRemainderAt_quadratic_coefficient (c : ℂ) (w v : Fin 2 → Leg) :
    (planeGroupedRemainderAt 0 c w).coefficient v =
      c * (planeFieldWordCoefficient (m := 0) (fun i => planeFieldAt (w i)) v -
        planeFieldWordCoefficient (m := 0)
          ![planeFieldAt (w 0), planeFieldJet (w 0).1 (w 1).1 (w 1).2] v) := by
  let F : Fin 2 → PlaneField := fun i => planeFieldAt (w i)
  let B := planeFieldJet (w 0).1 (w 1).1 (w 1).2
  have hup (A : PlaneField) : Function.update F 1 A = ![planeFieldAt (w 0), A] := by
    funext i
    fin_cases i <;> simp [F]
  have hF : Function.update F 1 (planeFieldAt (w 1)) = F := Function.update_eq_self 1 F
  have he := planeFieldWordCoefficient_update_sub (m := 0) F 1 (planeFieldAt (w 1)) B v
  rw [hup (_ - _), hup B, hF] at he
  simpa [planeGroupedRemainderAt, PlaneGroupedPacket.coefficient, planeFieldQuadraticRemainder, B, F] using
    congrArg (c * ·) he

/-- The agreement of the actual quartic packet with the massless
telescoping formula in (6.55). -/
theorem planeGroupedRemainderAt_quartic_coefficient (c : ℂ) (w v : Fin 4 → Leg) :
    (planeGroupedRemainderAt 1 c w).coefficient v =
      c * (planeFieldWordCoefficient (m := 1) (fun i => planeFieldAt (w i)) v -
        planeFieldWordCoefficient (m := 1) (fun i => planeFieldAt ((w 0).1, (w i).2)) v) := by
  simp only [planeGroupedRemainderAt, PlaneGroupedPacket.coefficient, List.map_ofFn,
    Function.comp_apply, List.sum_ofFn, ← Finset.mul_sum]
  rw [planeQuarticRemainderWord_sum_coefficient]

/-- Lift the linear remainder to a finite packet of probes. The
support expansion is finite and its entire output is still a single
packet when used in a parent contraction. -/
noncomputable def PlaneGroupedPacket.remainder :
    {m : ℕ} → PlaneGroupedPacket m → PlaneGroupedPacket m
  | 0, P => by
    classical
    exact P.flatMap fun M =>
      (Fintype.piFinset fun i => (M.field i).support).toList.flatMap fun w =>
        planeGroupedRemainderAt 0 (M.weight * ∏ i, M.field i (w i)) w
  | 1, P => by
    classical
    exact P.flatMap fun M =>
      (Fintype.piFinset fun i => (M.field i).support).toList.flatMap fun w =>
        planeGroupedRemainderAt 1 (M.weight * ∏ i, M.field i (w i)) w
  | _ + 2, P => P

/-- A fixed connected contraction shape at the root of a packet.
Surviving occurrences are listed in their input order. Their remaining
permutations are accounted for by the final alternating extraction. -/
structure PlaneGroupedBranchDatum (I : ℕ → Type) (s m : ℕ) where
  degree : Fin s → ℕ
  child : ∀ i, I (degree i)
  external : Fin (2 * (m + 1)) ↪ PlaneSlot degree
  ordered : StrictMono fun i => (planeSlots degree).idxOf (external i)

def PlaneGroupedBranchDatum.slotDatum {I : ℕ → Type} {s m : ℕ}
    (D : PlaneGroupedBranchDatum I s m) : PlaneWickDatum s m :=
  ⟨D.degree, D.external, fun _ => (0, 0)⟩

/-- One root contraction of given child packets. The finite choices of
fields within each child packet are inside the root coefficient sum.
The factorial counts insertions. The no-fast carry is handled separately. -/
noncomputable def PlaneGroupedBranchDatum.contract {I : ℕ → Type} {s m : ℕ}
    (D : PlaneGroupedBranchDatum I (s + 1) m) (C : Leg → Leg → ℂ)
    (child : ∀ i, PlaneGroupedPacket (D.degree i)) : PlaneGroupedPacket m := by
  classical
  let slots := D.slotDatum
  let fast := planeInternalSlots slots
  exact if fast.isEmpty then [] else
    (Finset.univ : Finset (∀ i, Fin (child i).length)).toList.map fun k =>
      let M := fun i => (child i).get (k i)
      let F := fun b : PlaneSlot D.degree => (M b.1).field b.2
      ⟨((s + 1).factorial : ℂ)⁻¹ * planeExternalSign slots *
        planeGroupedConnectedPfaffian C Sigma.fst fast F * ∏ i, (M i).weight,
        F ∘ D.external⟩

/-- The finite datum carried by a prepared scale. At scale zero it is
a bare word. Subsequent scales use either a local quartic endpoint, a
carried packet, or a packet from a contraction at the preceding scale. -/
def PlaneGroupedInputDatum : ℕ → ℕ → Type
  | 0, m => Fin (2 * (m + 1)) → Leg
  | j + 1, m =>
    (Position × PLift (m = 1)) ⊕
      (PlaneGroupedInputDatum j m ⊕ (Σ s : ℕ, PlaneGroupedBranchDatum (PlaneGroupedInputDatum j) (s + 1) m))

noncomputable def planeGroupedLocalEndpoint (K : PlaneKernel)
    (x : Position) {m : ℕ} (hm : m = 1) : PlaneGroupedPacket m := by
  subst m
  exact [⟨planeNormalizedQuartic K, fun i => planeFieldAt (x, i)⟩]

/-- The recursive evaluation of one prepared datum in (6.58), for a
given kernel history. The reinserted local quartic is already
normalized. The nonlocal children are rescaled after their remainder
operation. -/
noncomputable def planeGroupedInputPacket (K : ℕ → PlaneKernel) :
    (j : ℕ) → (m : ℕ) → PlaneGroupedInputDatum j m → PlaneGroupedPacket m
  | 0, _, w => [planeGroupedKernelWord (planePrepared (K 0)) w]
  | j + 1, _, Sum.inl endpoint =>
    planeGroupedLocalEndpoint (K (j + 1)) endpoint.1 endpoint.2.down
  | j + 1, m, Sum.inr (Sum.inl carry) =>
    ((planeGroupedInputPacket K j m carry).remainder).rescale (planeRatio (K (j + 1)))
  | j + 1, _, Sum.inr (Sum.inr ⟨_, D⟩) =>
    ((D.contract (planeCovariance j (planeRatio (K j))) fun i =>
      planeGroupedInputPacket K j (D.degree i) (D.child i)).remainder).rescale
      (planeRatio (K (j + 1)))

/-- Coefficient of a renormalized group in the root insertion expansion.
The root has s+1 prepared children. -/
noncomputable def planeGroupedRootTerm (K : ℕ → PlaneKernel) (j : ℕ) {s m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) (D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum j) (s + 1) m) :
    ℂ :=
  (D.contract (planeCovariance j (planeRatio (K j))) fun i =>
    planeGroupedInputPacket K j (D.degree i) (D.child i)).coefficient w

theorem planeGroupedRootTerm_alternating (K : ℕ → PlaneKernel) (j : ℕ) {s m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum j) (s + 1) m) :
    planeGroupedRootTerm K j (w ∘ σ) D =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeGroupedRootTerm K j w D :=
  PlaneGroupedPacket.coefficient_alternating _ w σ

/-- A prepared tree packet depends on the history only through its own
scale, including the local endpoint and field ratio at that scale. -/
theorem planeGroupedInputPacket_congr_prefix {K H : ℕ → PlaneKernel} (j : ℕ)
    (h : ∀ k ≤ j, K k = H k) (m : ℕ) (D : PlaneGroupedInputDatum j m) :
    planeGroupedInputPacket K j m D = planeGroupedInputPacket H j m D := by
  induction j generalizing m with
  | zero => rw [planeGroupedInputPacket, planeGroupedInputPacket, h 0 le_rfl]
  | succ j ih =>
    have hc := h (j + 1) le_rfl
    have hp : ∀ k ≤ j, K k = H k := fun k hk => h k (hk.trans (Nat.le_succ j))
    rcases D with D | (D | ⟨s, D⟩)
    · rw [planeGroupedInputPacket, planeGroupedInputPacket, hc]
    · rw [planeGroupedInputPacket, planeGroupedInputPacket, hc, ih hp]
    · rw [planeGroupedInputPacket, planeGroupedInputPacket, hc, hp j le_rfl]
      simp only [ih hp]

theorem planeGroupedRootTerm_congr_prefix {K H : ℕ → PlaneKernel} (j : ℕ)
    (h : ∀ k ≤ j, K k = H k) {s m : ℕ} (w : Fin (2 * (m + 1)) → Leg)
    (D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum j) (s + 1) m) :
    planeGroupedRootTerm K j w D = planeGroupedRootTerm H j w D := by
  simp only [planeGroupedRootTerm, h j le_rfl, planeGroupedInputPacket_congr_prefix j h]

private def PlaneGroupedPacket.HasZeroWeights {m : ℕ} (P : PlaneGroupedPacket m) : Prop :=
  ∀ M ∈ P, M.weight = 0

private theorem PlaneGroupedPacket.HasZeroWeights.coefficient_eq_zero {m : ℕ}
    {P : PlaneGroupedPacket m} (h : P.HasZeroWeights) (w : Fin (2 * (m + 1)) → Leg) :
    P.coefficient w = 0 := by
  induction P with
  | nil => rfl
  | cons M P ih =>
    have hM := h M (List.mem_cons_self)
    have hP : PlaneGroupedPacket.HasZeroWeights P := fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
    change M.weight * planeFieldWordCoefficient M.field w + PlaneGroupedPacket.coefficient P w = 0
    rw [hM, zero_mul, zero_add, ih hP]

private theorem PlaneGroupedPacket.HasZeroWeights.rescale {m : ℕ}
    {P : PlaneGroupedPacket m} (h : P.HasZeroWeights) (z : ℂ) :
    (P.rescale z).HasZeroWeights := by
  intro M hM
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hM
  simp [h Q hQ]

private theorem planeGroupedRemainderAt_zero {m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) : (planeGroupedRemainderAt m 0 w).HasZeroWeights := by
  intro M hM
  rcases m with _ | _ | m
  · simp only [planeGroupedRemainderAt, List.mem_singleton] at hM
    subst M
    rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    rfl
  · simp only [planeGroupedRemainderAt, List.mem_singleton] at hM
    subst M
    rfl

private theorem PlaneGroupedPacket.HasZeroWeights.remainder {m : ℕ}
    {P : PlaneGroupedPacket m} (h : P.HasZeroWeights) : P.remainder.HasZeroWeights := by
  rcases m with _ | _ | m
  · intro M hM
    obtain ⟨Q, hQ, hM⟩ := List.mem_flatMap.mp hM
    obtain ⟨w, _, hM⟩ := List.mem_flatMap.mp hM
    rw [h Q hQ, zero_mul] at hM
    exact planeGroupedRemainderAt_zero w M hM
  · intro M hM
    obtain ⟨Q, hQ, hM⟩ := List.mem_flatMap.mp hM
    obtain ⟨w, _, hM⟩ := List.mem_flatMap.mp hM
    rw [h Q hQ, zero_mul] at hM
    exact planeGroupedRemainderAt_zero w M hM
  · exact h

private theorem PlaneGroupedBranchDatum.contract_hasZeroWeights {I : ℕ → Type} {s m : ℕ}
    (D : PlaneGroupedBranchDatum I (s + 1) m) (C : Leg → Leg → ℂ)
    (child : ∀ i, PlaneGroupedPacket (D.degree i)) (h : (child 0).HasZeroWeights) :
    (D.contract C child).HasZeroWeights := by
  intro M hM
  unfold PlaneGroupedBranchDatum.contract at hM
  dsimp only at hM
  split at hM
  · simp at hM
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hM
  have hzero : ∏ i, ((child i).get (k i)).weight = 0 := by
    apply Finset.prod_eq_zero (i := 0) (Finset.mem_univ 0)
    exact h _ (List.get_mem _ _)
  simp only [hzero, mul_zero]

private theorem planeGroupedInputPacket_hasZeroWeights (j m : ℕ) (D : PlaneGroupedInputDatum j m) :
    (planeGroupedInputPacket (fun _ => 0) j m D).HasZeroWeights := by
  induction j generalizing m with
  | zero =>
    intro M hM
    simp only [planeGroupedInputPacket, List.mem_singleton] at hM
    subst M
    change planePrepared (0 : PlaneKernel) m D * (∏ i, fermiPhase (D i).2 (D i).1) = 0
    rw [planePrepared_zero]
    exact zero_mul _
  | succ j ih =>
    rcases D with ⟨x, ⟨rfl⟩⟩ | (carry | ⟨s, D⟩)
    · intro M hM
      have hM' : M = ⟨planeNormalizedQuartic 0, fun i => planeFieldAt (x, i)⟩ :=
        List.mem_singleton.mp hM
      rw [hM']
      simp [planeNormalizedQuartic]
    · exact (ih _ carry).remainder.rescale _
    · exact (D.contract_hasZeroWeights _ _ (ih _ (D.child 0))).remainder.rescale _

@[simp] theorem planeGroupedRootTerm_zero (j : ℕ) {s m : ℕ}
    (w : Fin (2 * (m + 1)) → Leg) (D : PlaneGroupedBranchDatum (PlaneGroupedInputDatum j) (s + 1) m) :
    planeGroupedRootTerm (fun _ => 0) j w D = 0 :=
  (D.contract_hasZeroWeights _ _ (planeGroupedInputPacket_hasZeroWeights j _ (D.child 0))).coefficient_eq_zero w

end TiltedIsing.Impl.Reference.GMT17Native
