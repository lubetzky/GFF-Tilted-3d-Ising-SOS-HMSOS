-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledSelection
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledField
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledForest
import TiltedIsing.Impl.RG.DiracParityWickGraphs
import Mathlib.Tactic

/-! # Independent sampled indices in the signed fast rows of a prepared branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem connectedMoment_hasSum_of_entry_hasSum {V X : Type*}
    [Fintype V] [LinearOrder V] {m : ℕ}
    (b w : Fin m → V) (B W : Fin m → X → ℂ) (L : Fin m → Fin m → X → X → ℂ)
    (M : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i j, HasSum (fun t : X × X => B i t.1 * W j t.2 * L i j t.1 t.2) (M i j)) :
    HasSum (fun t : (Fin m → X) × (Fin m → X) =>
      ((∏ i, B i (t.1 i)) * ∏ j, W j (t.2 j)) *
        gaussianReplicaConnectedMoment b w (Matrix.of fun i j => L i j (t.1 i) (t.2 j)))
      (gaussianReplicaConnectedMoment b w M) := by
  classical
  let e (σ : Equiv.Perm (Fin m)) : ((Fin m → X) × (Fin m → X)) ≃ (Fin m → X × X) :=
    ⟨fun t i => (t.1 (σ i), t.2 i), fun u => (fun i => (u (σ.symm i)).1, fun i => (u i).2),
      by rintro ⟨u, v⟩; simp, by intro u; funext i; simp⟩
  let row (σ : Equiv.Perm (Fin m)) (t : (Fin m → X) × (Fin m → X)) :=
    ((∏ i, B i (t.1 i)) * ∏ j, W j (t.2 j)) *
      gaussianMomentCoefficient (Matrix.of fun i j => L i j (t.1 i) (t.2 j)) σ
  have hrow (σ : Equiv.Perm (Fin m)) :
      HasSum (row σ) (gaussianMomentCoefficient M σ) := by
    let c : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
    let f (i : Fin m) (u : X × X) := B (σ i) u.1 * W i u.2 * L (σ i) i u.1 u.2
    have hf := (hasSum_sampledFactors f (fun i => M (σ i) i) (fun i => h (σ i) i)).mul_left c
    change HasSum _ (gaussianMomentCoefficient M σ) at hf
    refine ((e σ).hasSum_iff.mpr hf).congr_fun fun t => ?_
    have hB : (∏ i, B (σ i) (t.1 (σ i))) = ∏ i, B i (t.1 i) :=
      Fintype.prod_equiv σ _ _ (fun _ => rfl)
    symm
    change c * (∏ i, B (σ i) (t.1 (σ i)) * W i (t.2 i) * L (σ i) i (t.1 (σ i)) (t.2 i)) = row σ t
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hB]
    simp only [row, gaussianMomentCoefficient, Matrix.of_apply, c]
    ring
  rw [diracReplicaConnectedMoment_wick_graph_sum]
  let connected (σ : Equiv.Perm (Fin m)) :=
    (diracWickContractionGraph b w σ).reachableSetoid = ⊤
  have hfiltered (σ : Equiv.Perm (Fin m)) :
      HasSum (fun t => if connected σ then row σ t else 0)
        (if connected σ then gaussianMomentCoefficient M σ else 0) := by
    by_cases hσ : connected σ
    · simpa only [ite_eq_left hσ] using hrow σ
    · simpa only [ite_eq_right hσ] using
        (hasSum_zero : HasSum (fun _ : (Fin m → X) × (Fin m → X) => (0 : ℂ)) 0)
  refine (hasSum_sum (s := Finset.univ) (fun σ _ => hfiltered σ)).congr_fun fun t => ?_
  rw [diracReplicaConnectedMoment_wick_graph_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  symm
  change (if connected σ then row σ t else 0) =
    ((∏ i, B i (t.1 i)) * ∏ j, W j (t.2 j)) *
      (if connected σ then gaussianMomentCoefficient
        (Matrix.of fun i j => L i j (t.1 i) (t.2 j)) σ else 0)
  split_ifs <;> simp only [row, mul_zero]

/-- Resolve independent sampled black and white positions at a fixed
prepared word. The integrand keeps the full signed connected moment;
the entry series supply summability for this fixed finite valence. -/
theorem preparedParentSampledReplica_hasSum {V : Type*} [Fintype V] [LinearOrder V]
    {j m : ℕ} (D : InfraredShellData) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (b w : Fin m → V) (α β : Fin m → Fin 4) (F G : Fin m → PlaneField)
    (hα : ∀ i, (α i).val % 2 = 0) (hβ : ∀ i, (β i).val % 2 = 1) :
    let g := ((chartCellCandidate D).pair h).value
    let X := Fin 2 → ℤ
    let L (i j : Fin m) (x y : X) :=
      g ((α i, JetMultiIndex.zero), (x 0, x 1)) ((β j, JetMultiIndex.zero), (y 0, y 1))
    let B (i : Fin m) := preparedParentSampledFastField D j (α i) (F i)
    let W (i : Fin m) := preparedParentSampledFastField D j (β i) (G i)
    HasSum (fun t : (Fin m → X) × (Fin m → X) =>
      ((∏ i, B i (t.1 i)) * ∏ i, W i (t.2 i)) *
        gaussianReplicaConnectedMoment b w (Matrix.of fun i l => L i l (t.1 i) (t.2 l)))
      (gaussianReplicaConnectedMoment b w (Matrix.of fun i l =>
        preparedParentSampledFastEntry D h (α i) (β l) (F i) (G l))) := by
  intro g X L B W
  apply connectedMoment_hasSum_of_entry_hasSum b w B W L
  intro i l
  have hs := preparedParentChargeFastEntry_hasSum D hj h hz (α i) (β l)
    (hα i) (hβ l) (F i) (G l)
  exact hs.summable.hasSum

/-- The original black fast slots, in their inherited order. -/
noncomputable abbrev preparedParentFastBlackSlots {r d : ℕ} (A : PlaneWickDatum (r + 1) d)
    (α : PlaneSlot A.degree → Fin 4) : List (PlaneSlot A.degree) :=
  (planeInternalSlots A).filter (fun i => (α i).val % 2 == 0)

/-- The original white fast slots, in their inherited order. -/
noncomputable abbrev preparedParentFastWhiteSlots {r d : ℕ} (A : PlaneWickDatum (r + 1) d)
    (α : PlaneSlot A.degree → Fin 4) : List (PlaneSlot A.degree) :=
  (planeInternalSlots A).filter (fun i => !((α i).val % 2 == 0))

/-- One signed fast row with all lattice positions displayed for the
original black and white occurrences. -/
@[expose] noncomputable def preparedParentSampledFastRow {j r d : ℕ}
    (D : InfraredShellData) (h : Hist j) (A : PlaneWickDatum (r + 1) d)
    (α : PlaneSlot A.degree → Fin 4) (F : PlaneSlot A.degree → PlaneField)
    (hb : (preparedParentFastWhiteSlots A α).length = (preparedParentFastBlackSlots A α).length)
    (x y : Fin (preparedParentFastBlackSlots A α).length → Fin 2 → ℤ) : ℂ :=
  let b := (preparedParentFastBlackSlots A α).get
  let w (i : Fin (preparedParentFastBlackSlots A α).length) :=
    (preparedParentFastWhiteSlots A α).get (Fin.cast hb.symm i)
  let σ := Classical.choose
    (preparedParentFastOrder_existsUnique A (fun i => (α i).val % 2 == 0)).exists
  let c := planeExternalSign A * ((σ.sign : ℤ) : ℂ) *
    pairNormalization (preparedParentFastBlackSlots A α).length
  let g := ((chartCellCandidate D).pair h).value
  c * (((∏ i, preparedParentSampledFastField D j (α (b i)) (F (b i)) (x i)) *
      ∏ i, preparedParentSampledFastField D j (α (w i)) (F (w i)) (y i)) *
    gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w)
      (Matrix.of fun i l =>
        g ((α (b i), JetMultiIndex.zero), (x i 0, x i 1))
          ((α (w l), JetMultiIndex.zero), (y l 0, y l 1))))

theorem preparedParentSampledFastRow_hasSum {j r d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (A : PlaneWickDatum (r + 1) d) (α : PlaneSlot A.degree → Fin 4)
    (F : PlaneSlot A.degree → PlaneField)
    (hn : (planeInternalSlots A).isEmpty = false)
    (hb : (preparedParentFastWhiteSlots A α).length = (preparedParentFastBlackSlots A α).length) :
    HasSum (fun p : (Fin (preparedParentFastBlackSlots A α).length → Fin 2 → ℤ) ×
        (Fin (preparedParentFastBlackSlots A α).length → Fin 2 → ℤ) =>
      preparedParentSampledFastRow D h A α F hb p.1 p.2)
      (preparedParentChargeFastWeight A j (KernelChart.z h) α F) := by
  classical
  let left := preparedParentFastBlackSlots A α
  let right := preparedParentFastWhiteSlots A α
  let b := left.get
  let w (i : Fin left.length) := right.get (Fin.cast hb.symm i)
  let σ := Classical.choose
    (preparedParentFastOrder_existsUnique A (fun i => (α i).val % 2 == 0)).exists
  let c := planeExternalSign A * ((σ.sign : ℤ) : ℂ) * pairNormalization left.length
  have hblack (i : Fin left.length) : (α (b i)).val % 2 = 0 :=
    beq_iff_eq.mp (List.mem_filter.mp (List.get_mem left i)).2
  have hwhite (i : Fin left.length) : (α (w i)).val % 2 = 1 := by
    have hi := (List.mem_filter.mp (List.get_mem right (Fin.cast hb.symm i))).2
    change (!((α (w i)).val % 2 == 0)) = true at hi
    have hne : (α (w i)).val % 2 ≠ 0 := by
      intro he
      simp [he] at hi
    omega
  rw [preparedParentChargeFastWeight_eq_sampled D hj h hz]
  unfold preparedParentSampledFastWeight
  simp only [hn, Bool.false_eq_true, ite_false, dite_eq_left hb]
  exact (preparedParentSampledReplica_hasSum D hj h hz (Sigma.fst ∘ b) (Sigma.fst ∘ w)
    (α ∘ b) (α ∘ w) (F ∘ b) (F ∘ w) hblack hwhite).mul_left c

private theorem hasSum_fast_mul_retained {X Y : Type*} {n : ℕ}
    (fast : X → ℂ) (slow : Fin n → Y → ℂ) (a : ℂ) (b : Fin n → ℂ)
    (ha : HasSum fast a) (hb : ∀ i, HasSum (slow i) (b i)) :
    HasSum (fun p : X × (Fin n → Y) => fast p.1 * ∏ i, slow i (p.2 i)) (a * ∏ i, b i) := by
  let g (u : Fin n → Y) : ℂ := ∏ i, slow i (u i)
  have hg : HasSum g (∏ i, b i) := hasSum_sampledFactors slow b hb
  have hp : Summable (fun p : X × (Fin n → Y) => fast p.1 * g p.2) :=
    summable_mul_of_summable_norm (f := fast) (g := g) ha.summable.norm hg.summable.norm
  exact HasSum.mul (f := fast) (g := g) ha hg hp

/-- The balanced fast slots and the retained slots of one actual selected
printed word can be sampled jointly. The weight on the fast slots stays
with the complete replica determinant before it enters the parent sum. -/
theorem preparedParentSampledSelection_allSlots_hasSum {j r d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (A : PlaneWickDatum (r + 1) d) (α : PlaneSlot A.degree → Fin 4)
    (F : PlaneSlot A.degree → PlaneField) (q : Probe (j + 1) (2 * (d + 1)))
    (b₀ : Fin 2) (u₀ : Position)
    (hn : (planeInternalSlots A).isEmpty = false)
    (hb : (preparedParentFastWhiteSlots A α).length = (preparedParentFastBlackSlots A α).length) :
    let Y := Fin (preparedParentFastBlackSlots A α).length → Fin 2 → ℤ
    let t := preparedParentCellAnchorEquiv (b₀, u₀)
    HasSum (fun p : (Y × Y) × (Fin (2 * (d + 1)) → Fin 2 → ℤ) =>
      preparedParentSampledFastRow D h A α F hb p.1.1 p.1.2 *
        ∏ i, preparedParentSampledRetainedComponentValue D j q i (α (A.external i))
          (F (A.external i)) b₀ u₀ (p.2 i))
      (preparedParentChargeFastWeight A j (KernelChart.z h) α F *
        ∏ i, preparedParentRestoredCellFieldTest D q t i
          (preparedParentChargeComponent (α (A.external i)) (F (A.external i)))) := by
  intro Y t
  let fast (p : Y × Y) : ℂ := preparedParentSampledFastRow D h A α F hb p.1 p.2
  let slow (i : Fin (2 * (d + 1))) := preparedParentSampledRetainedComponentValue D j q i
    (α (A.external i)) (F (A.external i)) b₀ u₀
  let a := preparedParentChargeFastWeight A j (KernelChart.z h) α F
  let v (i : Fin (2 * (d + 1))) := preparedParentRestoredCellFieldTest D q t i
    (preparedParentChargeComponent (α (A.external i)) (F (A.external i)))
  change HasSum (fun p : (Y × Y) × (Fin (2 * (d + 1)) → Fin 2 → ℤ) =>
    fast p.1 * ∏ i, slow i (p.2 i)) (a * ∏ i, v i)
  apply hasSum_fast_mul_retained fast slow a v
  · exact preparedParentSampledFastRow_hasSum D hj h hz A α F hn hb
  · intro i
    exact preparedParentRetainedComponent_hasSum D j q i (α (A.external i)) (F (A.external i)) b₀ u₀

end TiltedIsing.Impl.Reference.GMT17Printed
