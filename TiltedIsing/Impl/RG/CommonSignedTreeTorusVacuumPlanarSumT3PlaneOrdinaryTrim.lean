-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneShell
public import TiltedIsing.Impl.RG.JetKernelTrimming

/-! # The ordinary Taylor trim on finite plane coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The independent cutoffs on the spatial sums in the
three terms of the quartic telescope T4. -/
structure PhysicalT3PlaneOrdinaryCutoff where
  quadratic : Finset Pt
  quartic : Finset (RGAnchoredPositionTuple 3)

/-- A native linear operation on a raw coefficient, retaining the
original input position and derivative of each slot. -/
structure PhysicalT3PlaneLinearTerm where
  degree : ℕ
  legs : Fin degree → JetLeg
  sites : Fin degree → Pt
  factor : ℂ

/-- Evaluate one linear term on its actual lower coefficient. -/
@[expose] noncomputable def PhysicalT3PlaneLinearTerm.eval
    (t : PhysicalT3PlaneLinearTerm) (K : Raw) : ℂ :=
  t.factor * K t.degree t.legs t.sites

/-- A linear term acts on every lower history individually. -/
@[expose] noncomputable def PhysicalT3PlaneLinearTerm.rows
    (t : PhysicalT3PlaneLinearTerm) (R : PhysicalT3PlaneCoefficientRows) (w : SourceWord) :
    PhysicalT3PlaneRows :=
  (R w t.degree t.legs t.sites).scale t.factor

/-- The same finite linear operation after summing its lower histories. -/
theorem PhysicalT3PlaneLinearTerm.rows_total_of_childTotals
    (t : PhysicalT3PlaneLinearTerm) (R : PhysicalT3PlaneCoefficientRows)
    (w : SourceWord) (K : Raw) (h : ∀ n a x, (R w n a x).total = K n a x) :
    (t.rows R w).total = t.eval K := by simp only [rows, eval, PhysicalT3PlaneRows.total_scale, h]

variable [JetSamplingKernel]

private abbrev QuadraticIndex (F : PhysicalT3PlaneOrdinaryCutoff) :=
  (Fin 2 → JetMultiIndex) × JetMultiIndex × F.quadratic

private abbrev QuarticIndex (F : PhysicalT3PlaneOrdinaryCutoff) :=
  Fin 3 × Fin 2 × F.quartic

private noncomputable def quadraticTerm (D : InfraredShellData) (k : ℕ)
    (a : Fin 2 → JetLeg) (y : Pt) {F : PhysicalT3PlaneOrdinaryCutoff}
    (i : QuadraticIndex F) : PhysicalT3PlaneLinearTerm :=
  let (b, m, z) := i
  ⟨2, fun j => ((a j).1, b j), ![0, z.val],
    if (∑ j, (b j).order) < 2 ∧ m.order = 2 - ∑ j, (b j).order ∧
        (a 0).2 = b 0 ∧ (a 1).2.val = (b 1).val + m.val then
      jetTaylorMonomial z.val m * (m.order.factorial : ℂ) * jetTaylorSampling D k m.order z.val y
    else 0⟩

private noncomputable def quarticTerm (D : InfraredShellData) (k : ℕ)
    (a : Fin 4 → JetLeg) (y : Fin 4 → Pt) {F : PhysicalT3PlaneOrdinaryCutoff}
    (i : QuarticIndex F) : PhysicalT3PlaneLinearTerm :=
  let (j, e, z) := i
  ⟨4, fun l => ((a l).1, JetMultiIndex.zero), z.val.val,
    if (∀ l : Fin 4, (a l).2 = if l = j.succ then JetMultiIndex.unit e else JetMultiIndex.zero)
      ∧ jetQuarticTelescopeSupport j y z.val then
      jetTaylorMonomial (z.val.val j.succ) (JetMultiIndex.unit e) *
        jetTaylorSampling D k 1 (z.val.val j.succ) (y j.succ)
    else 0⟩

/-- Truncate the two relative Taylor formulae, then restore absolute
positions using the same Fermi character as the physical kernel. -/
noncomputable def physicalT3PlaneOrdinaryTrimRelative
    (F : PhysicalT3PlaneOrdinaryCutoff) (S : InfraredShellData) (k : ℕ) (K : Raw) :
    (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ
  | 1, a, x => if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
      ∑ i : QuadraticIndex F, (quadraticTerm S k a (x.val 1) i).eval K
    else 0
  | 3, a, x => if jetIrrelevantWord a ∧ jetWordOrder a = 1 then
      ∑ i : QuarticIndex F, (quarticTerm S k a x.val i).eval K
    else 0
  | _, _, _ => 0

/-- The ordinary trim at the physical Taylor chart. It keeps the
unchanged irrelevant term and independently evaluates the sampled
quadratic and quartic contributions. -/
@[expose] noncomputable def physicalT3PlaneOrdinaryTrim
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneOrdinaryCutoff) (K : Raw) : Raw :=
  fun n a x => (if jetIrrelevantWord a then K n a x else 0) +
    (JetKernel.ofRelative D.p
      (@physicalT3PlaneOrdinaryTrimRelative D.sampler F D.shell k K)).value n a x

private noncomputable def relativeRows
    (F : PhysicalT3PlaneOrdinaryCutoff) (S : InfraredShellData) (k : ℕ)
    (R : PhysicalT3PlaneCoefficientRows) :
    (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → PhysicalT3PlaneRows
  | 1, a, x => if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
      PhysicalT3PlaneRows.bind fun i : QuadraticIndex F => (quadraticTerm S k a (x.val 1) i).rows R []
    else PhysicalT3PlaneRows.empty
  | 3, a, x => if jetIrrelevantWord a ∧ jetWordOrder a = 1 then
      PhysicalT3PlaneRows.bind fun i : QuarticIndex F => (quarticTerm S k a x.val i).rows R []
    else PhysicalT3PlaneRows.empty
  | _, _, _ => PhysicalT3PlaneRows.empty

private theorem relativeRows_total (F : PhysicalT3PlaneOrdinaryCutoff)
    (S : InfraredShellData) (k : ℕ) (R : PhysicalT3PlaneCoefficientRows)
    (K : Raw) (h : ∀ n a x, (R [] n a x).total = K n a x)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    (relativeRows F S k R n a x).total = physicalT3PlaneOrdinaryTrimRelative F S k K n a x := by
  rcases n with _ | _ | _ | _ | n
  all_goals
    simp only [relativeRows, physicalT3PlaneOrdinaryTrimRelative, PhysicalT3PlaneRows.total_empty]
  all_goals
    split <;> simp only [PhysicalT3PlaneRows.total_bind, PhysicalT3PlaneRows.total_empty,
      PhysicalT3PlaneLinearTerm.rows_total_of_childTotals _ _ _ _ h]

private noncomputable def restoredRows
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneOrdinaryCutoff) (R : PhysicalT3PlaneCoefficientRows) :
    (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → PhysicalT3PlaneRows
  | 0, _, _ => PhysicalT3PlaneRows.empty
  | n+1, a, x =>
      if 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels (fun i => (a i).1) then
        (@relativeRows D.sampler F D.shell k R n a ⟨fun i => x i - x 0, by ext <;> simp⟩).scale
          (renormalizedLatticeCharacter (jetWordMomentum D.p a) (x 0))
      else PhysicalT3PlaneRows.empty

private theorem restoredRows_total
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneOrdinaryCutoff)
    (R : PhysicalT3PlaneCoefficientRows) (K : Raw) (h : ∀ n a x, (R [] n a x).total = K n a x)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (restoredRows D k F R n a x).total =
      jetRestoreRelative D.p (@physicalT3PlaneOrdinaryTrimRelative D.sampler F D.shell k K) n a x := by
  cases n with
  | zero => exact PhysicalT3PlaneRows.total_empty
  | succ n =>
    simp only [restoredRows, jetRestoreRelative]
    split
    · let y : RGAnchoredPositionTuple n := ⟨fun i => x i - x 0, by ext <;> simp⟩
      let c := renormalizedLatticeCharacter (jetWordMomentum D.p a) (x 0)
      rw [PhysicalT3PlaneRows.total_scale]
      have hRel := @relativeRows_total D.sampler F D.shell k R K h n a y
      exact (congrArg (c * ·) hRel).trans (mul_comm _ _)
    · exact PhysicalT3PlaneRows.total_empty

/-- Keep every relative sample and output permutation of the ordinary
Taylor projection as part of the lower history. -/
noncomputable def physicalT3PlaneOrdinaryTrimRows
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneOrdinaryCutoff)
    (R : PhysicalT3PlaneCoefficientRows) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    PhysicalT3PlaneRows :=
  let carry := if jetIrrelevantWord a then R [] n a x else PhysicalT3PlaneRows.empty
  let sampled := PhysicalT3PlaneRows.bind fun π : Equiv.Perm (Fin n) =>
    (restoredRows D k F R n (a ∘ π) (x ∘ π)).scale (Equiv.Perm.sign π : ℂ)
  carry.add (sampled.scale (n.factorial : ℂ)⁻¹)

/-- The ordinary trim distributes through the finite child fibre at every
ordered field word. -/
theorem physicalT3PlaneOrdinaryTrimRows_total_of_childTotals
    (D : KernelChart) (k : ℕ) (F : PhysicalT3PlaneOrdinaryCutoff)
    (R : PhysicalT3PlaneCoefficientRows) (K : Raw)
    (h : ∀ n a x, (R [] n a x).total = K n a x)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (physicalT3PlaneOrdinaryTrimRows D k F R n a x).total =
      physicalT3PlaneOrdinaryTrim D k F K n a x := by
  simp only [physicalT3PlaneOrdinaryTrimRows, physicalT3PlaneOrdinaryTrim,
    PhysicalT3PlaneRows.total_add, PhysicalT3PlaneRows.total_scale,
    PhysicalT3PlaneRows.total_bind, restoredRows_total _ _ _ _ _ h,
    JetKernel.ofRelative, JetKernel.ofOrdered, jetAntisymmetrize]
  congr 1
  split <;> simp only [h, PhysicalT3PlaneRows.total_empty]

end TiltedIsing.Impl.RG.Packet3
